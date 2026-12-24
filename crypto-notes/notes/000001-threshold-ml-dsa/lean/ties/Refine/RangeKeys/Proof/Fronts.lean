import Refine.RangeKeys.Proof.Shown
/-! # The coordinator when parcels go to their receivers directly -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem cut_front_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Opened) (hx : (coOpenedOf x).Ok g) (i : Usize) (reply : Slice U8)
    (i1 : 1 ≤ i.val) (i2 : i.val ≤ g.n) :
    coordinator.Opened.cut_front x grp i reply ⦃ r => nats r.val = (coOpenedOf x).cutFront O g i.val (bytes reply.val) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have hf : (shapeOf x.shape).Fits g := hx.1
  have lk : x.keys.val.length = g.n := by simpa [coOpenedOf] using hx.2.2.2.1
  have ll : x.lives.val.length = 64 * g.n := by simpa [coOpenedOf] using hx.2.2.1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bodyAt_facts U.group.ok hf
  obtain ⟨c1, c2⟩ := b6 _ le_rfl
  generalize hS : Opened.cutFront O g _ _ _ = S
  unfold Opened.cutFront at hS
  dsimp only at hS
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  obtain ⟨a1, e1, h1⟩ := times 64#usize 64 j (by omega)
  obtain ⟨a2, e2, h2⟩ := times 64#usize 64 i (by omega)
  obtain ⟨e, ee, he⟩ := more grp.n (by omega)
  unfold coordinator.Opened.cut_front
  apply spec_bind (lots_spec U.group _ hf)
  intro n hn'
  apply spec_bind (body_at_spec' U.group _ hf n hn'.le)
  intro z hz
  rw [hn'] at hz
  simp only [ej, e1, e2, ee, bind_tc_ok, vget x.keys hj (by omega), vempty, decide_eq_true_eq]
  split
  · exact (spec_ok _).2 (no hS fun c => c.1 ((owned_get _ _).trans (bytes_eq_nil.2 ‹_›)))
  have k0 : (coOpenedOf x).keys[i.val - 1]! ≠ [] := by rw [coOpenedOf, owned_get]; exact fun z => ‹¬ _ = []› (bytes_eq_nil.1 z)
  rw [bytes_length, show (coOpenedOf x).shape = shapeOf x.shape from rfl] at hS
  split
  · exact (spec_ok _).2 (no hS fun c => by have := c.2.1; scalar_tac)
  have hl : reply.val.length = bodyAt g (shapeOf x.shape) ((shapeOf x.shape).lots g) := by scalar_tac
  apply spec_bind (header_len_spec U.group)
  intro a ha
  apply spec_bind (digests_at_spec U.group)
  intro b hb
  apply spec_bind (body_at_spec' U.group _ hf 0#usize (by simp))
  intro c hc
  replace hc : c.val = bodyAt g (shapeOf x.shape) 0 := hc
  apply spec_bind (vrange x.lives a1 a2 64 (by omega) (by omega))
  rintro once ⟨ho, -⟩
  apply spec_bind (srange reply b c (c.val - b.val) (by omega) (by omega))
  rintro s ⟨hs, -⟩
  apply spec_bind (label_digests_spec U.runs s)
  intro d hd
  apply spec_bind (digest_at_spec reply 0#usize d (by scalar_tac))
  intro t2 ht2
  rw [hd, hs, bytes_cut, hb, hc, show cut (bytes reply.val) (0#usize).val 64 = (bytes reply.val).take 64 from rfl] at ht2
  split
  swap
  · exact (spec_ok _).2 (no hS fun c => ‹¬ t2 = true› (ht2.2 c.2.2.1))
  apply spec_bind (srange reply c z (z.val - c.val) (by omega) (by omega))
  rintro s' ⟨hs', -⟩
  apply spec_bind (label_bodies_spec U.runs s')
  intro d' hd'
  apply spec_bind (digest_at_spec reply 64#usize d' (by scalar_tac))
  intro t3 ht3
  rw [hd', hs', bytes_cut, hc, hz] at ht3
  split
  swap
  · exact (spec_ok _).2 (no hS fun c => ‹¬ t3 = true› (ht3.2 c.2.2.2.1))
  apply spec_bind (sto reply a (by omega))
  rintro s4 ⟨hs4, n4⟩
  apply spec_bind (srange reply a b 7219 (by omega) (by omega))
  rintro s5 ⟨hs5, n5⟩
  apply spec_bind (sealed_spec U.runs U.wide x.sid i once s4 s5 (by omega) (by omega) (by omega))
  intro t4 ht4
  rw [ho, hs4, hs5, bytes_cut, bytes_cut, bytes_take, ha, h1, hj] at ht4
  split
  · refine spec_mono (vfill _ z e rfl) fun r hr => ?_
    rw [yes hS ⟨k0, hl, ht2.1 ‹_›, ht3.1 ‹_›, ht4.1 ‹_›⟩, hr, he, hn, ← hz]; simp [nats]
  · exact (spec_ok _).2 (no hS fun c => ‹¬ t4 = true› (ht4.2 c.2.2.2.2))

theorem check_fronts_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Opened) (vs : alloc.vec.Vec (alloc.vec.Vec U8))
    (on : bytes x.group.val = g.mark) (hx : (coOpenedOf x).Ok g) : coordinator.Opened.check_fronts x grp vs ⦃ r =>
      Goes (x, vs) checkingOf (fun y => (checkingOf y).Ok g) r (enough g ((coOpenedOf x).checkFronts O g (owned vs.val))) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bodyAt_facts U.group.ok hx.1
  obtain ⟨e, ee, he⟩ := more grp.n (by omega)
  set p := fun i => (coOpenedOf x).cutFront O g i (owned vs.val)[i - 1]! with hp
  have facts : ∀ i, p i ≠ [] → p i = .replicate (g.n + 1) (bodyAt g (coOpenedOf x).shape ((coOpenedOf x).shape.lots g)) ∧
      (owned vs.val)[i - 1]!.length = bodyAt g (coOpenedOf x).shape ((coOpenedOf x).shape.lots g) := fun i c => by
    simp only [hp, Opened.cutFront] at c ⊢
    split at c
    · rename_i z; exact ⟨if_pos z, z.2.1⟩
    · exact absurd rfl c
  unfold coordinator.Opened.check_fronts coordinator.Opened.check_fronts_loop0 coordinator.Opened.check_fronts_loop1
  rw [on_yes U.group on, bind_tc_ok]
  simp only [ee, bind_tc_ok]
  apply spec_bind (party_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec U8) =>
    s.1.val.map (nats ·.val) = (List.range' 1 k).map p ∧ bytes s.2.val = (List.range' 1 k).map fun i => if p i = [] then 0 else 1)
    (fun s => s.1.val.map (nats ·.val) = (List.range' 1 g.n).map p ∧
      bytes s.2.val = (List.range' 1 g.n).map fun i => if p i = [] then 0 else 1) g.n e _ (by omega) ⟨rfl, rfl⟩ ?_ ?_)
  rotate_left
  · rintro i k it it' ⟨pl, fr⟩ hi hk e' ⟨h1, h2⟩
    obtain ⟨j, ej, hj⟩ := less i hi
    have l1 : pl.val.length = k := by simpa using congrArg List.length h1
    have l2 : fr.val.length = k := by simpa using congrArg List.length h2
    unfold coordinator.Opened.check_fronts_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej]
    apply spec_bind (Pₘ := fun o : alloc.vec.Vec (alloc.vec.Vec Usize) => ∃ y, o.val = pl.val ++ [y] ∧ nats y.val = p (k + 1))
    · split
      · simp only [vget vs hj (by scalar_tac), bind_tc_ok]
        apply spec_bind (cut_front_spec U x hx i _ (by omega) (by omega))
        intro y hy
        exact spec_mono (vpush pl y (by omega)) fun o ho => ⟨y, ho.1, by rw [hy, deref_val, hi, hp]; simp only [owned_get]; rfl⟩
      · refine spec_mono (vpush pl _ (by omega)) fun o ho => ⟨_, ho.1, (not_not.1 fun c => ?_ : p (k + 1) = []).symm⟩
        have := (facts _ c).2
        rw [owned_out (by scalar_tac)] at this
        simp only [bodyAt, cmsAt, List.length_nil] at this; omega
    rintro o ⟨y, ho, hy⟩
    simp only [vget o hj (by rw [ho]; simp; omega), bind_tc_ok, vempty, decide_eq_true_eq, ho, get_last _ _ l1.symm]
    have nil : y.val = [] ↔ p (k + 1) = [] := by rw [← hy]; simp [nats]
    split <;> rename_i c <;> apply spec_bind (vpush fr _ (by omega)) <;> rintro f ⟨hf, -⟩ <;>
      refine (spec_ok _).2 ⟨_, rfl, by rw [upto_succ, ho]; simp [h1, hy], ?_⟩ <;> rw [upto_succ, hf, List.map_append, bytes_append, h2]
    · simp [nil.1 c]
    · simp [mt nil.2 c]; rfl
  · rintro it it' ⟨pl, fr⟩ e' h
    unfold coordinator.Opened.check_fronts_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨pl, fr⟩ ⟨h1, h2⟩
  have lp : pl.val.length = g.n := by simpa using congrArg List.length h1
  have lf : fr.val.length = g.n := by simpa using congrArg List.length h2
  have get : ∀ k < g.n, nats (pl.val[k]!).val = p (k + 1) := fun k hk => by
    have := congrArg (·[k + 1 - 1]!) h1
    simp only [upto_get p (Nat.succ_pos k) hk] at this
    rw [← this]; simp [show k < pl.val.length by omega]
  simp only [uncurry_apply_pair]
  apply spec_bind (passed_spec _)
  intro m hm
  apply spec_bind (quorum_spec U.group)
  intro k hk
  rw [deref_val, h1] at hm
  split
  · exact stops (if_pos (by show List.length _ < _; rw [← hk]; exact hm ▸ (by scalar_tac)))
  have few : ¬ m.val < g.quorum := by scalar_tac
  rw [show enough g _ = .ok _ from if_neg (hm ▸ few)]
  apply spec_bind (body_at_spec' U.group _ hx.1 0#usize (by simp))
  intro c hc
  replace hc : c.val = bodyAt g (coOpenedOf x).shape 0 := hc
  have c1 := b6 0 (Nat.zero_le _)
  apply spec_bind (party_loop _ (fun k (s : alloc.vec.Vec U8) => s.val.length ≤ g.n + 2 ^ 28 * k ∧ bytes s.val = bytes fr.val ++
    (List.range' 1 k).flatMap fun i => if p i = [] then [] else (owned vs.val)[i - 1]!.take c.val)
    (fun s => bytes s.val = bytes fr.val ++ (List.range' 1 g.n).flatMap fun i => if p i = [] then [] else (owned vs.val)[i - 1]!.take c.val)
    g.n e _ (by omega) ⟨by omega, by simp⟩ ?_ ?_)
  · intro r hr
    apply spec_bind (checking_new_spec U.group x vs pl)
    rintro _ ⟨ap, ou, rfl, hap, hou⟩
    refine (spec_ok _).2 ⟨⟨congrArg _ (Eq.symm (Prod.ext (by simp only [checkingOf, h1, hap, hou]; rfl)
      (by dsimp only; rw [hr, h2, hc]; rfl))), hx, ⟨by simp [checkingOf, h1], by simp [checkingOf, hou], by simp [checkingOf, hap],
      fun _ _ _ _ c => absurd (none_apart hap) c⟩, fun i hi => ?_⟩, nofun⟩
    simp only [checkingOf, h1, upto_get _ (mem_upto.1 hi).1 (mem_upto.1 hi).2]
    intro c
    obtain ⟨f1, f2⟩ := facts i c
    have : ∀ l ≤ g.n, (p i)[l]! = bodyAt g (coOpenedOf x).shape ((coOpenedOf x).shape.lots g) := fun l hl => by
      rw [f1, getElem!_pos _ l (by simp; omega)]; simp
    exact ⟨by rw [f1]; simp, this 0 (Nat.zero_le _), by rw [this _ le_rfl]; exact f2,
      fun l hl => .inl (by rw [this _ (mem_upto.1 hl).2, this _ (by have := (mem_upto.1 hl).2; omega)])⟩
  · rintro i k it it' s hi hk e' ⟨h3, h4⟩
    obtain ⟨j, ej, hj⟩ := less i hi
    unfold coordinator.Opened.check_fronts_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, vget pl hj (by omega), vempty, decide_eq_true_eq]
    have nil : (pl.val[k]!).val = [] ↔ p (k + 1) = [] := by rw [← get k hk]; simp [nats]
    split <;> rename_i z
    · exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [upto_succ, List.flatMap_append, h4]; simp [nil.1 z]⟩
    have f2 := (facts _ (mt nil.2 z)).2
    rw [Nat.add_sub_cancel, owned_get, bytes_length] at f2
    have c2 := (b6 _ le_rfl).1
    have kv : k < vs.val.length := by
      by_contra n
      rw [getElem!_neg _ k n] at f2
      have : (default : alloc.vec.Vec U8).val.length = 0 := rfl
      omega
    simp only [vget vs hj kv, bind_tc_ok]
    apply spec_bind (vto _ c (by omega))
    rintro t ⟨ht, lt⟩
    apply spec_bind (vext s t (by omega))
    rintro s' ⟨b1', b2'⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [upto_succ, List.flatMap_append, b1', h4, ht, bytes_take, List.flatMap_singleton, if_neg (mt nil.2 z), Nat.add_sub_cancel, owned_get,
      List.append_assoc]
  · intro it it' s e' h
    unfold coordinator.Opened.check_fronts_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩

theorem leave_out_spec (x : coordinator.Checking) (hx : (checkingOf x).Ok g) (i : Usize) :
    coordinator.Checking.leave_out x i ⦃ y => checkingOf y = (checkingOf x).leaveOut i.val ∧ (checkingOf y).Ok g ⦄ := by
  unfold coordinator.Checking.leave_out Checking.leaveOut
  split
  swap
  · exact (spec_ok _).2 ⟨(if_neg (by scalar_tac)).symm, hx⟩
  have i1 : 1 ≤ i.val := by scalar_tac
  rw [if_pos i1]
  dsimp only
  split
  swap
  · have : x.out.val.length ≤ i.val - 1 := by scalar_tac
    exact (spec_ok _).2 ⟨by simp only [checkingOf, List.set_eq_of_length_le this], hx⟩
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  simp only [ej, bind_tc_ok]
  apply spec_bind (vmut x.out j (by scalar_tac))
  rintro ⟨v, back⟩ ⟨-, hb⟩
  refine (spec_ok _).2 ⟨by simp only [checkingOf, hb, hj], hx.1, ⟨hx.2.1.1, ?_, hx.2.1.2.2⟩, hx.2.2⟩
  have := hx.2.1.2.1
  simpa [checkingOf, hb] using this

theorem ite_spec {α : Type} {c : Prop} [Decidable c] {t e : Result α} {P : α → Prop} (h : c → t ⦃ P ⦄) (h' : ¬ c → e ⦃ P ⦄) :
    (if c then t else e) ⦃ P ⦄ := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem slot_inj {n a b c d : ℕ} (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) (hc : 1 ≤ c ∧ c ≤ n) (hd : 1 ≤ d ∧ d ≤ n)
    (h : n * (a - 1) + (b - 1) = n * (c - 1) + (d - 1)) : a = c ∧ b = d := by
  have e := congrArg (· % n) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (show b - 1 < n by omega), Nat.mod_eq_of_lt (show d - 1 < n by omega)] at e
  have := Nat.eq_of_mul_eq_mul_left (show 0 < n by omega) (show n * (a - 1) = n * (c - 1) by omega)
  omega
theorem supply_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Checking) (on : bytes x.opened.group.val = g.mark)
    (hx : (checkingOf x).Ok g) (i l : Usize) (pc : Slice U8) :
    coordinator.Checking.supply x grp i l pc ⦃ b y =>
      (b, checkingOf y) = (checkingOf x).supply O g i.val l.val (bytes pc.val) ∧ (checkingOf y).Ok g ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have lp : x.places.val.length = g.n := by simpa [checkingOf] using hx.2.1.1
  have lk : x.opened.keys.val.length = g.n := by simpa [checkingOf, coOpenedOf] using hx.1.2.2.2.1
  generalize hS : Checking.supply O g _ _ _ _ = S
  unfold Checking.supply at hS
  dsimp only at hS
  simp only [show (checkingOf x).opened.group = g.mark from on, true_and] at hS
  have off : ∀ {c : Prop} {_ : Decidable c} {t}, (if c then t else (false, checkingOf x)) = S → ¬ c →
      (ok (false, x) : Result (Bool × coordinator.Checking)) ⦃ b y => (b, checkingOf y) = S ∧ (checkingOf y).Ok g ⦄ :=
    fun h n => (spec_ok _).2 ⟨no h n, hx⟩
  unfold coordinator.Checking.supply
  rw [on_yes U.group on, bind_tc_ok]
  apply spec_bind (core.result.Result.is_err_spec _)
  rintro _ rfl
  refine ite_spec (fun c => by simp at c) fun _ => ?_
  refine ite_spec (fun _ => ?_) fun _ => ?_
  · exact off hS fun c => by have := mem_upto.1 c.1; scalar_tac
  refine ite_spec (fun _ => ?_) fun _ => ?_
  · exact off hS fun c => by have := mem_upto.1 c.1; scalar_tac
  refine ite_spec (fun _ => ?_) fun _ => ?_
  · exact off hS fun c => by have := mem_upto.1 c.2.1; scalar_tac
  refine ite_spec (fun _ => ?_) fun _ => ?_
  · exact off hS fun c => by have := mem_upto.1 c.2.1; scalar_tac
  refine ite_spec (fun _ => ?_) fun _ => ?_
  · exact off hS fun c => c.2.2.1 (congrArg _ ‹_›)
  have i1 : 1 ≤ i.val := by scalar_tac
  have i2 : i.val ≤ g.n := by scalar_tac
  have l1 : 1 ≤ l.val := by scalar_tac
  have l2 : l.val ≤ g.n := by scalar_tac
  have il : i.val ≠ l.val := fun e => ‹¬ i = l› (UScalar.eq_of_val_eq e)
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  obtain ⟨m, em, hm⟩ := less l (k := l.val - 1) (by omega)
  obtain ⟨a1, e1, h1⟩ := times 64#usize 64 j (by omega)
  obtain ⟨a2, e2, h2⟩ := times 64#usize 64 i (by omega)
  obtain ⟨a3, e3, h3⟩ := times 64#usize 64 m (by omega)
  simp only [ej, em, e1, e2, e3, bind_tc_ok, vget x.places hj (by omega), vget x.opened.keys hm (by omega), vempty, decide_eq_true_eq]
  rw [places_get hx i1 i2] at hS
  refine ite_spec (fun _ => ?_) fun _ => ?_
  · exact off hS fun c => c.2.2.2.1 (by rename_i z; rw [z]; rfl)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := passed U.group.ok hx i1 i2 ‹_›
  have ek : (checkingOf x).opened.keys[l.val - 1]! = bytes (x.opened.keys.val[l.val - 1]!).val := owned_get ..
  have er : (checkingOf x).replies[i.val - 1]! = bytes (x.replies.val[i.val - 1]!).val := owned_get ..
  refine ite_spec (fun _ => ?_) fun _ => ?_
  · exact off hS fun c => c.2.2.2.2.1 (ek.trans (bytes_eq_nil.2 ‹_›))
  have k0 : (checkingOf x).opened.keys[l.val - 1]! ≠ [] := fun z => ‹¬ _ = []› (bytes_eq_nil.1 (ek.symm.trans z))
  have kl := key_length hx.1 l1 l2 k0
  apply spec_bind (parcel_len_spec U.group _ hx.1.1 i l i2 l2)
  intro n hn'
  refine ite_spec (fun _ => ?_) fun _ => ?_
  · exact off hS fun c => by have := c.2.2.2.2.2.1; rw [bytes_length] at this; have : pc.val.length = n.val := this.trans hn'.symm; scalar_tac
  have pl : pc.val.length = parcelLen g (shapeOf x.opened.shape) i.val l.val := by scalar_tac
  obtain ⟨-, q2, q3, -⟩ := shownLen_le U.group.ok hx.1.1 i.val l.val
  replace q3 : pc.val.length ≤ 2 ^ 26 := pl ▸ q3
  obtain ⟨b1, -, b3, b4, -, b6⟩ := bodyAt_facts U.group.ok (sh := shapeOf x.opened.shape) hx.1.1
  have c1 := (b6 _ le_rfl).1
  have c2 := p5 0 _ (Nat.zero_le _) le_rfl
  have c3 := p5 _ _ l2 le_rfl
  have c4 := p6 _ le_rfl
  apply spec_bind (vrange _ a1 a2 64 (by omega) (by omega))
  rintro s ⟨hs, ls⟩
  apply spec_bind (label_leaf_spec U.runs s pc (by omega))
  intro d hd
  simp only [vget x.replies hj p1, bind_tc_ok]
  apply spec_bind (uadd 128#usize a3 (by scalar_tac))
  intro a4 h4
  apply spec_bind (digest_at_spec _ a4 d (by rw [deref_val]; scalar_tac))
  intro t ht
  rw [hd, hs, bytes_cut, deref_val, h1, hj, show a4.val = 128 + 64 * (l.val - 1) by scalar_tac, ← ek, ← er] at ht
  refine ite_spec (fun _ => ?_) fun _ => ?_
  swap
  · exact off hS fun c => ‹¬ t = true› (ht.2 c.2.2.2.2.2.2)
  have S' := yes hS ⟨mem_upto.2 ⟨i1, i2⟩, mem_upto.2 ⟨l1, l2⟩, il, by simpa [nats] using ‹¬ (x.places.val[i.val - 1]!).val = []›, k0,
    by rw [bytes_length]; exact pl, ht.1 ‹_›⟩
  apply spec_bind (shows_spec U.group.ok x hx i l i1 i2 l1 l2)
  intro b hb
  refine ite_spec (fun _ => ?_) fun _ => ?_
  · exact (spec_ok _).2 ⟨by rw [S', if_pos (hb.1 ‹_›)], hx⟩
  have ns : ¬ (checkingOf x).Shows i.val l.val := fun z => ‹¬ b = true› (hb.2 z)
  apply spec_bind (to_vec_spec pc)
  intro r0 hr0
  obtain ⟨a, b', c, ea, eb, ec, hc, lc⟩ := slot_spec U.group.ok hx grp.n i l j hn hj i1 i2 l1 l2
  simp only [ea, eb, ec, bind_tc_ok]
  apply spec_bind (vmut x.apart c (hc ▸ lc))
  rintro ⟨_, back⟩ ⟨-, hb'⟩
  simp only [uncurry_apply_pair]
  have e' : checkingOf { x with apart := back r0 } = S.2 := by
    rw [S', if_neg ns]
    simp only [checkingOf, owned, hb', map_set!, hc, hr0]
  refine (spec_ok _).2 ⟨Prod.ext (by rw [S']) e', ?_⟩
  rw [e', S', if_neg ns]
  have la : (checkingOf x).slot i.val l.val < (checkingOf x).apart.length := by simpa [checkingOf, owned] using lc
  refine ⟨hx.1, ⟨hx.2.1.1, hx.2.1.2.1, by simpa using hx.2.1.2.2.1, fun y hy z hz => ?_⟩, hx.2.2⟩
  show ((checkingOf x).apart.set _ _)[(checkingOf x).slot y z]! ≠ [] → _ ∧ _ ∧ ((checkingOf x).apart.set _ _)[(checkingOf x).slot y z]!.length = _
  rw [get_set! _ _ _ _ la]
  split
  swap
  · exact hx.2.1.2.2.2 y hy z hz
  obtain ⟨rfl, rfl⟩ : y = i.val ∧ z = l.val := by
    rename_i same
    simp only [Checking.slot, hx.2.1.1] at same
    exact slot_inj (mem_upto.1 hy) (mem_upto.1 hz) ⟨i1, i2⟩ ⟨l1, l2⟩ (by have := (mem_upto.1 hz).1; omega)
  exact fun _ => ⟨il.symm, k0, (bytes_length _).trans pl⟩

/-- A parcel keeps the invariant, also on another group. -/
theorem supply_keeps {x y : coordinator.Checking} {b i l pc} (hx : (checkingOf x).Ok g)
    (e : (b, checkingOf y) = (checkingOf x).supply O g i l pc) (hy : Own g y.opened.group ((checkingOf y).Ok g)) :
    (checkingOf y).Ok g := by
  unfold Checking.supply at e
  dsimp only at e
  split at e
  · rename_i c
    refine hy (Eq.trans (?_ : (checkingOf y).opened.group = (checkingOf x).opened.group) c.1)
    rw [(Prod.mk.inj e).2]
    split <;> rfl
  · exact (Prod.mk.inj e).2 ▸ hx

theorem fronts (O : Oracles) (g : Group) : Fronts O g := fun grp U => by
  refine ⟨fun x vs hx => ?_, fun x i l pc hx => ?_, fun x hx i => ⟨leave_out_spec x hx i, shows_any U.group.ok x hx i⟩⟩
  · by_cases on : bytes x.group.val = g.mark
    · rw [gated_yes on]; exact check_fronts_spec U x vs on (hx on)
    · unfold coordinator.Opened.check_fronts
      rw [gated_no on, on_no U.group on, bind_tc_ok]
      exact stops rfl
  · by_cases on : bytes x.opened.group.val = g.mark
    · exact spec_mono (supply_spec U x on (hx on) i l pc) fun ⟨_, _⟩ h => ⟨h.1, fun _ => h.2⟩
    · unfold coordinator.Checking.supply Checking.supply
      rw [on_no U.group on, bind_tc_ok]
      apply spec_bind (core.result.Result.is_err_spec _)
      rintro _ rfl
      refine ite_spec (fun _ => (spec_ok _).2 ⟨(if_neg fun c => on c.1).symm, hx⟩) fun c => by simp at c

end Refine.RangeKeys
