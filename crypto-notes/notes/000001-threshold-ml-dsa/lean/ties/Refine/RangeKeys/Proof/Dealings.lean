import Refine.RangeKeys.Proof.Check
/-! # Round 4, and rounds 1 to 4 together -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem place_succ (x : Dealt) (req : Bytes) (k : ℕ) : x.place g req (k + 1 + 1) = x.place g req (k + 1) +
    if x.Flags req (k + 1) then shownLen g x.session.shape (k + 1) x.session.links.me else 0 := by
  rw [Dealt.place, Finset.sum_Ico_succ_top (by omega), Dealt.place, Nat.add_assoc]
theorem place_mono (x : Dealt) (req : Bytes) {j k : ℕ} (h : j ≤ k) : x.place g req j ≤ x.place g req k :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)) _

theorem places_spec (h : GroupIs grp g) (hw : Wide) (x : keygen.Dealt) (hx : DealtGood g x) (req : Slice U8) :
    keygen.Dealt.places x grp req ⦃ r => let y := dealtOf x; let b := bytes req.val
      match r with
      | .Ok p => (g.Flagged b ∧ y.place g b (g.n + 1) = b.length) ∧
          nats p.val = g.parties.map fun i => if y.Flags b i then y.place g b i else 0
      | .Err e => e = .Malformed ∧ (¬ g.Flagged b ∨ y.place g b (g.n + 1) ≠ b.length) ⦄ := by
  obtain ⟨⟨⟨hf, -, m1, m2, -⟩, -⟩, -⟩ := hx
  simp only [sessionOf, linksOf] at hf m1 m2
  obtain ⟨-, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have w : 2 ^ 62 ≤ Usize.max := hw
  unfold keygen.Dealt.places keygen.Dealt.places_loop
  apply spec_bind (flagged_spec h req)
  intro b hb
  split
  swap
  · exact (spec_ok _).2 ⟨rfl, Or.inl fun c => ‹¬ _› (hb.2 c)⟩
  have fl := hb.1 ‹_›
  have lr : g.n ≤ req.val.length := by simpa using fl.1
  step as ⟨e, he⟩
  apply spec_bind (party_loop _ (fun k (s : alloc.vec.Vec Usize × Usize) => nats s.1.val = (List.range' 1 k).map (fun i =>
      if (dealtOf x).Flags (bytes req.val) i then (dealtOf x).place g (bytes req.val) i else 0) ∧
      s.2.val = (dealtOf x).place g (bytes req.val) (k + 1) ∧ s.2.val ≤ 128 + 2 ^ 27 * k)
    (fun s => nats s.1.val = g.parties.map (fun i =>
      if (dealtOf x).Flags (bytes req.val) i then (dealtOf x).place g (bytes req.val) i else 0) ∧
      s.2.val = (dealtOf x).place g (bytes req.val) (g.n + 1)) g.n e _ (by omega)
    ⟨by simp [nats], by simp [Dealt.place, hn], by dsimp only; omega⟩ ?_ ?_)
  · rintro ⟨p, a⟩ ⟨h1, h2⟩
    simp only [uncurry_apply_pair]
    dsimp only at h1 h2
    split
    · exact (spec_ok _).2 ⟨fl, by rw [← h2, bytes_length]; scalar_tac, h1⟩
    · exact (spec_ok _).2 ⟨rfl, Or.inr (by rw [← h2, bytes_length]; scalar_tac)⟩
  · rintro i k it it' ⟨p, a⟩ hi hk e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have lp : p.val.length = k := by simpa using congrArg List.length h1
    have skip (c : ¬ (dealtOf x).Flags (bytes req.val) (k + 1)) : (do
        let places1 ← alloc.vec.Vec.push p 0#usize
        ok (cont (it', places1, a)) : Result (ControlFlow (Span × alloc.vec.Vec Usize × Usize) (alloc.vec.Vec Usize × Usize)))
        ⦃ r => ∃ s', r = cont (it', s') ∧ nats s'.1.val = (List.range' 1 (k + 1)).map (fun i =>
          if (dealtOf x).Flags (bytes req.val) i then (dealtOf x).place g (bytes req.val) i else 0) ∧
          s'.2.val = (dealtOf x).place g (bytes req.val) (k + 1 + 1) ∧ s'.2.val ≤ 128 + 2 ^ 27 * (k + 1) ⦄ := by
      apply spec_bind (vpush p _ (by omega))
      rintro p1 ⟨b1, -⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [place_succ, if_neg c]; exact h2, by dsimp only; omega⟩
      rw [b1, upto_succ, List.map_append, nats_append, h1, List.map_singleton, if_neg c]; rfl
    unfold keygen.Dealt.places_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    split
    swap
    · exact skip fun c => c.1 (by show k + 1 = x.session.links.me.val; scalar_tac)
    have c1 : k + 1 ≠ x.session.links.me.val := by scalar_tac
    step as ⟨j, hj⟩
    apply spec_bind (sidx req j (by omega))
    intro y hy
    have ey : (bytes req.val)[k + 1 - 1]! = byte y := by rw [bytes_get, hy, show j.val = k + 1 - 1 by omega]
    split
    swap
    · exact skip fun c => ‹¬ y = _› ((byte_one y).1 (ey.symm.trans c.2))
    have c : (dealtOf x).Flags (bytes req.val) (k + 1) := ⟨c1, ey.trans ((byte_one y).2 ‹_›)⟩
    apply spec_bind (vpush p _ (by omega))
    rintro p1 ⟨b1, -⟩
    apply spec_bind (shown_len_spec h _ hf i _ (by omega) m2)
    intro n hn'
    have := (shownLen_le h.ok hf i.val x.session.links.me.val).2.2.2
    apply spec_bind (uadd a n (by omega))
    intro a2 ha2
    refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [place_succ, if_pos c, ← h2, ha2, hn', hi]; rfl, by dsimp only; omega⟩
    rw [b1, upto_succ, List.map_append, nats_append, h1, List.map_singleton, if_pos c, ← h2]; rfl
  · rintro it it' ⟨p, a⟩ e' h'
    unfold keygen.Dealt.places_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ?_
    exact ⟨_, rfl, h'.1, h'.2.1⟩

/-- The verdicts on the first k dealers. -/
def firstOf (V : ℕ → Verdict) (k i : ℕ) : Verdict := if i ≤ k then V i else .missing
def Spec.Dealt.after (g : Group) (x : Dealt) (V : ℕ → Verdict) : Dealt :=
  { x with session := (x.settle g V).1.session, held := (x.settle g V).1.held }
section
variable {α : Type} [Inhabited α] (V : ℕ → Verdict) (old : List α) (new : Vals → Bytes → Bytes → Bytes → α)
theorem withGood_zero (h : old.length = g.n) : withGood g (firstOf V 0) old new = old :=
  (upto_ext h fun l l1 _ => by rw [firstOf, if_neg (by omega)]).symm
theorem withGood_all : withGood g (firstOf V g.n) old new = withGood g V old new :=
  List.map_congr_left fun i hi => by rw [firstOf, if_pos (mem_upto.1 hi).2]
theorem withGood_good {k v a c h} (hk : k < g.n) (e : V (k + 1) = .good v a c h) :
    (withGood g (firstOf V k) old new).set (k + 1 - 1) (new v a c h) = withGood g (firstOf V (k + 1)) old new := by
  refine upto_ext (by simp [withGood, Group.parties]) fun l l1 l2 => ?_
  rw [set_get! _ _ _ (by simp [withGood, Group.parties, hk]), withGood, Group.parties, upto_get _ l1 l2]
  by_cases c : l = k + 1
  · rw [if_pos (by omega), c, firstOf, if_pos le_rfl, e]
  · rw [if_neg (by omega)]; simp only [firstOf, show l ≤ k + 1 ↔ l ≤ k by omega]
theorem withGood_other {k} (e : ∀ v a c h, V (k + 1) ≠ .good v a c h) :
    withGood g (firstOf V k) old new = withGood g (firstOf V (k + 1)) old new := by
  refine List.map_congr_left fun l _ => ?_
  by_cases c : l = k + 1
  · subst c
    rw [firstOf, firstOf, if_neg (by omega), if_pos le_rfl]
    cases h : V (k + 1) with
    | good v a c h' => exact absurd h (e _ _ _ _)
    | _ => rfl
  · simp only [firstOf, show l ≤ k + 1 ↔ l ≤ k by omega]
end
theorem after_step (x : Dealt) (V : ℕ → Verdict) {k : ℕ} (hk : k < g.n) :
    (x.after g (firstOf V k)).apply (k + 1) (V (k + 1)) = x.after g (firstOf V (k + 1)) := by
  cases e : V (k + 1) with
  | good v a c h => simp only [Dealt.after, Dealt.apply, Dealt.settle, ← withGood_good V _ _ hk e]
  | missing => simp only [Dealt.after, Dealt.apply, Dealt.settle, ← withGood_other V _ _ (k := k) (by simp [e])]
  | complaint => simp only [Dealt.after, Dealt.apply, Dealt.settle, ← withGood_other V _ _ (k := k) (by simp [e])]

theorem shapeOf_inj {a b : shape.Shape} (h : shapeOf a = shapeOf b) : a = b := by
  cases a; cases b
  simp only [shapeOf, Shape.mk.injEq] at h
  rw [UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2.1, UScalar.eq_of_val_eq h.2.2]

theorem check_spec [X : Ext] (U : Under X O grp g) (req : Slice U8) (x : keygen.Dealt)
    (hx : Own g x.session.group (DealtGood g x)) : keygen.Dealt.check x grp req ⦃ r =>
      Moves id checkedOf (CheckedGood g) r ((dealtOf x).check O g (bytes req.val)) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have lq : req.val.length ≤ Usize.max := req.property
  generalize hS : Dealt.check O g _ _ = S
  unfold Dealt.check at hS
  unfold keygen.Dealt.check
  apply spec_bind (session_on_spec U.group x.session)
  rintro (u | e) hr
  swap
  · simp only [Refine.Nilas.branch_err, bind_tc_ok, Refine.Nilas.residual_eq]
    refine (spec_ok _).2 ?_
    rw [← hS, show Session.on g (dealtOf x).session = _ from hr]; rfl
  rw [show Session.on g (dealtOf x).session = _ from hr.1] at hS
  dsimp only [Bind.bind, Except.bind] at hS
  have good := hx hr.2
  simp only [Refine.Nilas.branch_ok, bind_tc_ok]
  apply spec_bind (places_spec U.group U.wide x good req)
  rintro (p | e) hp
  swap
  · simp only [Refine.Nilas.branch_err, bind_tc_ok, Refine.Nilas.residual_eq]
    exact (spec_ok _).2 (hp.1 ▸ yes hS hp.2)
  obtain ⟨⟨fl, total⟩, hp⟩ := hp
  replace hS := no hS (by simp [fl, total])
  rw [bytes_length] at total
  have lp : p.val.length = g.n := by simpa [Group.parties] using congrArg List.length hp
  simp only [Refine.Nilas.branch_ok, bind_tc_ok]
  step as ⟨room, hroom⟩
  step as ⟨e, he⟩
  unfold keygen.Dealt.check_loop
  generalize hV : (dealtOf x).verdicts O g (bytes req.val) = V at hS
  let me := x.session.links.me.val
  let I (k : ℕ) (s : keygen.Dealt × alloc.vec.Vec U8 × alloc.vec.Vec U8) : Prop :=
    dealtOf s.1 = (dealtOf x).after g (firstOf V k) ∧ DealtGood g s.1 ∧ s.1.session.shape = x.session.shape ∧
      s.1.session.links.me = x.session.links.me ∧
      bytes s.2.1.val = (List.range' 1 k).map (fun i => if i = me then 0 else (V i).code) ∧
      bytes s.2.2.val = (List.range' 1 k).flatMap (fun i => match V i with | .complaint => (dealtOf x).seeds[i - 1]! | _ => []) ∧
      s.2.2.val.length ≤ 64 * k
  obtain ⟨⟨⟨hf, -, m1, m2, -, k2, k3⟩, ⟨p1, p2, p3, -⟩, -⟩, -⟩ := id good
  apply spec_bind (party_loop _ I (I g.n) g.n e (x, _, _) (by omega) ⟨?_, good, rfl, rfl, rfl, rfl, by simp⟩ ?_ ?_)
  · rintro ⟨y, reply, seeds⟩ ⟨h1, h2, -, -, h5, h6, h7⟩
    simp only [uncurry_apply_pair]
    dsimp only at h1 h2 h5 h6 h7
    have lr : reply.val.length = g.n := by simpa using congrArg List.length h5
    apply spec_bind (dext reply seeds (by omega))
    rintro r ⟨b, -⟩
    apply spec_bind (Refine.Nilas.vec_zeroize_spec _ seeds)
    intro _ _
    refine (spec_ok _).2 ⟨?_, h2.1⟩
    rw [← hS]
    dsimp only
    rw [b, h5, h6]
    have e1 := congrArg Dealt.session h1
    have e2 := congrArg Dealt.held h1
    simp only [Dealt.after, Dealt.settle, withGood_all] at e1 e2
    refine congrArg Except.ok (Prod.ext ?_ ?_)
    · exact (congrArg₂ Checked.mk e1 e2).symm
    · refine congrArg₂ (· ++ ·) (List.map_congr_left fun i _ => ?_) rfl
      cases V i <;> rfl
  · simp only [Dealt.after, Dealt.settle, withGood_zero V _ _ k2, withGood_zero V _ _ k3, withGood_zero V _ _ p1,
      withGood_zero V _ _ p2, withGood_zero V _ _ p3, dealtOf]
  · rintro i k it it' ⟨y, reply, seeds⟩ hi hk e' ⟨h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    have lr : reply.val.length = k := by simpa using congrArg List.length h5
    unfold keygen.Dealt.check_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, zref, lift]
    step as ⟨i3, hi3⟩
    apply spec_bind (vidx p i3 (by omega))
    intro a ha
    have ea : a.val = if (dealtOf x).Flags (bytes req.val) (k + 1) then (dealtOf x).place g (bytes req.val) (k + 1) else 0 := by
      rw [ha, ← nats_get, hp, hi3, hi, Group.parties, upto_get _ (by omega) (by omega)]
    refine spec_bind (Pₘ := fun v : U8 => byte v = if k + 1 = me then 0 else 1) ?_ ?_
    · split
      · exact (spec_ok _).2 (by rw [if_pos (by simp only [me]; scalar_tac)]; unfold keygen.GOOD; rfl)
      · exact (spec_ok _).2 (by rw [if_neg (by simp only [me]; scalar_tac)]; unfold keygen.MISSING; rfl)
    intro v0 hv0
    refine spec_bind (Pₘ := fun z : keygen.Dealt × U8 => dealtOf z.1 = (dealtOf x).after g (firstOf V (k + 1)) ∧ DealtGood g z.1 ∧
      byte z.2 = (if k + 1 = me then 0 else (V (k + 1)).code) ∧ (k + 1 = me → V (k + 1) = .missing)) ?_ ?_
    · by_cases c : (dealtOf x).Flags (bytes req.val) (k + 1)
      · rw [if_pos c] at ea
        have lo : g.n ≤ a.val := by rw [ea]; exact Nat.le_add_right ..
        have hi' := place_mono (g := g) (dealtOf x) (bytes req.val) (show k + 1 + 1 ≤ g.n + 1 by omega)
        rw [place_succ, if_pos c, total, ← ea] at hi'
        rw [if_pos (by scalar_tac)]
        apply spec_bind (shown_len_spec U.group _ (h3 ▸ hf) i _ (by omega) m2)
        intro n hn'
        rw [h3, hi] at hn'
        have hb : a.val + n.val ≤ req.val.length := by rw [hn']; exact hi'
        step as ⟨i4, hi4⟩
        apply spec_bind (srange req a i4 n.val hi4 (by omega))
        rintro s ⟨hs, ls⟩
        apply spec_bind (take_spec U y h2 i s (by omega) (by omega) (by rw [ls, hn', h3, h4, hi]))
        rintro ⟨c', z⟩ ⟨t1, t2, t3⟩
        have eV : (dealtOf y).verdict O g i.val (bytes s.val) = V (k + 1) := by
          rw [h1, hs, bytes_cut, ea, hn', hi, ← hV, Dealt.verdicts, if_pos c]; rfl
        rw [eV] at t1 t2
        exact (spec_ok _).2 ⟨by rw [t2, h1, hi, after_step _ _ hk], t3, t1.trans (if_neg c.1).symm, fun c' => absurd c' c.1⟩
      · rw [if_neg c] at ea
        have eV : V (k + 1) = .missing := by rw [← hV, Dealt.verdicts, if_neg c]
        rw [if_neg (by scalar_tac)]
        exact (spec_ok _).2 ⟨by rw [← after_step _ _ hk, eV, h1]; rfl, h2, by rw [eV]; exact hv0, fun _ => eV⟩
    rintro ⟨z, v1⟩ ⟨t1, t2, t3, t4⟩
    dsimp only at t1 t2 t3
    simp only [uncurry_apply_pair]
    have cp : v1 = keygen.COMPLAINT ↔ V (k + 1) = .complaint := by
      rw [← byte_injective.eq_iff, t3, show byte keygen.COMPLAINT = 2 by unfold keygen.COMPLAINT; rfl]
      split
      · rw [t4 ‹_›]; simp
      · cases V (k + 1) <;> simp [Verdict.code]
    refine spec_bind (Pₘ := fun u : keygen.Dealt × alloc.vec.Vec U8 => u.1 = z ∧ bytes u.2.val = bytes seeds.val ++
      (match V (k + 1) with | .complaint => (dealtOf x).seeds[k + 1 - 1]! | _ => []) ∧ u.2.val.length ≤ 64 * (k + 1)) ?_ ?_
    · split
      · step as ⟨i4, hi4⟩
        apply spec_bind (vidx _ i4 (by have := t2.2.1; omega))
        intro sd hsd
        apply spec_bind (aext 64 seeds sd (by omega))
        rintro u ⟨b1, l1⟩
        refine (spec_ok _).2 ⟨rfl, ?_, by dsimp only; omega⟩
        rw [b1, cp.1 ‹_›, hsd, ← arrays_get _ _ (by have := t2.2.1; omega), hi4, hi]
        exact congrArg (fun l : List Bytes => bytes seeds.val ++ l[k + 1 - 1]!) (congrArg Dealt.seeds t1)
      · refine (spec_ok _).2 ⟨rfl, ?_, by dsimp only; omega⟩
        cases e : V (k + 1) with
        | complaint => exact absurd (cp.2 e) ‹_›
        | _ => simp
    rintro ⟨_, u⟩ ⟨rfl, u1, u2⟩
    simp only [uncurry_apply_pair]
    apply spec_bind (vpush reply v1 (by omega))
    rintro r1 ⟨b1, -⟩
    have e1 := congrArg (·.session.shape) t1
    have e2 := congrArg (·.session.links.me) t1
    refine (spec_ok _).2 ⟨_, rfl, t1, t2, ?_, UScalar.eq_of_val_eq e2, ?_, ?_, u2⟩
    · exact shapeOf_inj e1
    · rw [b1, upto_succ, List.map_append, bytes_append, h5, List.map_singleton, ← t3]; rfl
    · rw [upto_succ, List.flatMap_append, ← h6, List.flatMap_singleton]; exact u1
  · rintro it it' s e' h
    unfold keygen.Dealt.check_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem dealings (O : Oracles) (g : Group) : Dealings O g := fun _ U seed lasting rnd req =>
  ⟨hello_spec U seed lasting, join_spec U seed lasting rnd req, deal_spec U seed lasting rnd req, check_spec U req⟩

end Refine.RangeKeys
