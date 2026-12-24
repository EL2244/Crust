import Refine.RangeKeys.Proof.Invite
/-! # The coordinator: from the dealings to the requests of round 4 -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem digests_at_spec (h : GroupIs grp g) : coordinator.digests_at grp ⦃ n => n.val = cmsAt g ⦄ := by
  obtain ⟨-, s2, -, -, s5, -⟩ := group_sizes h.ok
  have : g.headerLen ≤ 2 ^ 14 := by unfold Group.headerLen packedLen; omega
  have big := usize_big
  unfold coordinator.digests_at cmsAt
  apply spec_bind (header_len_spec h)
  intro a ha
  apply spec_bind SEAL_LEN_spec
  intro b hb
  exact spec_mono (uadd a b (by omega)) fun r hr => by omega
theorem bodyAt_facts (hg : g.Ok) {sh : Shape} (hs : sh.Fits g) : 128 + 64 * g.n ≤ g.headerLen ∧ g.headerLen ≤ 2 ^ 14 ∧
    cmsAt g = g.headerLen + 7219 ∧ bodyAt g sh 0 = cmsAt g + 64 * sh.lots g ∧ sh.lots g ≤ 10240 ∧
    ∀ a ≤ sh.lots g, bodyAt g sh 0 ≤ bodyAt g sh a ∧ bodyAt g sh a ≤ 2 ^ 28 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, s10, -⟩ := sizes hg hs
  have b1 := (shownLen_le hg hs 0 0).1
  have z : sh.bodyAt g 0 = 0 := by simp [Shape.bodyAt, Shape.keyLots]
  refine ⟨by unfold Group.headerLen; omega, b1, rfl, by rw [bodyAt, z]; rfl, s10, fun a ha => ?_⟩
  have := bodyAt_le hg hs ha
  unfold bodyAt cmsAt; omega
theorem body_at_spec' (h : GroupIs grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (a : Usize)
    (ha : a.val ≤ (shapeOf sh).lots g) : coordinator.body_at grp sh a ⦃ n => n.val = bodyAt g (shapeOf sh) a.val ⦄ := by
  obtain ⟨-, b2, b3, -, b5, -⟩ := bodyAt_facts h.ok hs
  have := bodyAt_le h.ok hs ha
  have big := usize_big
  unfold coordinator.body_at bodyAt
  apply spec_bind (digests_at_spec h)
  intro i hi
  apply spec_bind (lots_spec h sh hs)
  intro i1 hi1
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  apply spec_bind (body_at_spec h sh hs a ha)
  intro i4 hi4
  exact spec_mono (uadd i3 i4 (by omega)) fun r hr => by omega

/-- The end of the parcel for l. -/
def endAt (g : Group) (x : Opened) (i l : ℕ) : ℕ := bodyAt g x.shape (x.shape.lots g) +
  ∑ j ∈ Finset.Icc 1 l, if j ≠ i ∧ x.keys[j - 1]! ≠ [] then parcelLen g x.shape i j else 0
theorem ends_get (x : Opened) (i : ℕ) {l : ℕ} (h : l ≤ g.n) : (x.ends g i)[l]! = endAt g x i l :=
  range_map_get _ (by omega)
theorem ends_length (x : Opened) (i : ℕ) : (x.ends g i).length = g.n + 1 := by simp [Opened.ends]
theorem endAt_succ (x : Opened) (i l : ℕ) : endAt g x i (l + 1) = endAt g x i l +
    if l + 1 ≠ i ∧ x.keys[l + 1 - 1]! ≠ [] then parcelLen g x.shape i (l + 1) else 0 := by
  rw [endAt, Finset.sum_Icc_succ_top (by omega), endAt, Nat.add_assoc]
theorem endAt_mono (x : Opened) (i : ℕ) {l m : ℕ} (h : l ≤ m) : endAt g x i l ≤ endAt g x i m :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h)) _
theorem endAt_le (hg : g.Ok) {x : Opened} (hs : x.shape.Fits g) (i l : ℕ) : endAt g x i l ≤ 2 ^ 28 + 2 ^ 26 * l := by
  induction l with
  | zero => simpa [endAt] using ((bodyAt_facts hg hs).2.2.2.2.2 _ le_rfl).2
  | succ l ih => have := (shownLen_le hg hs i (l + 1)).2.2.1; rw [endAt_succ]; split <;> omega
/-- A parcel that is there goes to another party that joined, and all places lie in order. -/
theorem endAt_facts (hg : g.Ok) {x : Opened} (hs : x.shape.Fits g) (i : ℕ) {l : ℕ} (l1 : 1 ≤ l) (l2 : l ≤ g.n) :
    bodyAt g x.shape 0 ≤ endAt g x i 0 ∧ endAt g x i 0 ≤ endAt g x i (l - 1) ∧ endAt g x i l ≤ endAt g x i g.n ∧
    endAt g x i g.n ≤ 2 ^ 34 ∧ (endAt g x i (l - 1) < endAt g x i l → x.keys[l - 1]! ≠ [] ∧
      endAt g x i (l - 1) + 1568 ≤ endAt g x i l ∧ endAt g x i l ≤ endAt g x i (l - 1) + 2 ^ 26) := by
  obtain ⟨-, s2, -⟩ := group_sizes hg
  have := endAt_le hg hs i g.n
  refine ⟨by simpa [endAt] using ((bodyAt_facts hg hs).2.2.2.2.2 _ le_rfl).1, endAt_mono _ _ (by omega), endAt_mono _ _ l2,
    by omega, fun c => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  obtain ⟨-, b2, b3, -⟩ := shownLen_le hg hs i (l + 1)
  rw [endAt_succ, Nat.add_sub_cancel] at c ⊢
  split at c
  · rw [if_pos ‹_›]; exact ⟨And.right ‹_›, by omega, by omega⟩
  · omega

theorem parcel_places_spec (h : GroupIs grp g) (hw : Wide) (x : coordinator.Opened) (hx : (coOpenedOf x).Ok g) (i : Usize)
    (hi : i.val ≤ g.n) : coordinator.Opened.parcel_places x grp i ⦃ r => nats r.val = (coOpenedOf x).ends g i.val ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have w : 2 ^ 62 ≤ Usize.max := hw
  have hf : (shapeOf x.shape).Fits g := hx.1
  have lk : x.keys.val.length = g.n := by simpa [coOpenedOf] using hx.2.2.2.1
  unfold coordinator.Opened.parcel_places coordinator.Opened.parcel_places_loop
  apply spec_bind (lots_spec h _ hf)
  intro n hn'
  apply spec_bind (body_at_spec' h _ hf n hn'.le)
  intro a ha
  apply spec_bind (vpush _ a (by simp; omega))
  rintro p ⟨hp, -⟩
  step as ⟨e, he⟩
  refine party_loop _ (fun k (s : Usize × alloc.vec.Vec Usize) => s.1.val = endAt g (coOpenedOf x) i.val k ∧
    nats s.2.val = (List.range (k + 1)).map (endAt g (coOpenedOf x) i.val)) _ g.n e _ (by omega)
    ⟨by simp [endAt, ha, hn', coOpenedOf], by simp [hp, nats, endAt, ha, hn', coOpenedOf]⟩ ?_ ?_
  · rintro l k it it' ⟨b, o⟩ hl hk e' ⟨h1, h2⟩
    dsimp only at h1 h2
    have lo : o.val.length = k + 1 := by simpa using congrArg List.length h2
    have bd := endAt_le h.ok hx.1 i.val (k + 1)
    obtain ⟨j, ej, hj⟩ := less l hl
    have ek : (coOpenedOf x).keys[k + 1 - 1]! = bytes (x.keys.val[k]!).val := owned_get _ _
    unfold coordinator.Opened.parcel_places_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, vget x.keys hj (by omega), vempty, decide_eq_true_eq]
    refine spec_bind (Pₘ := fun y : Usize × Span => y.1.val = endAt g (coOpenedOf x) i.val (k + 1) ∧ y.2 = it') ?_ ?_
    · rw [endAt_succ, ek] at bd ⊢
      split
      · split
        · simp only [bind_tc_ok]
          exact (spec_ok _).2 ⟨by rw [if_neg fun c => c.2 (bytes_eq_nil.2 ‹_›)]; exact h1, rfl⟩
        · have c : k + 1 ≠ i.val ∧ bytes (x.keys.val[k]!).val ≠ [] := ⟨by scalar_tac, fun z => ‹¬ _ = []› (bytes_eq_nil.1 z)⟩
          rw [if_pos c] at bd ⊢
          refine spec_bind (Pₘ := fun y : Usize => y.val = b.val + parcelLen g (shapeOf x.shape) i.val (k + 1)) ?_
            fun y hy => (spec_ok _).2 ⟨by rw [hy, h1]; rfl, rfl⟩
          apply spec_bind (parcel_len_spec h _ hf i l hi (by omega))
          intro n hn
          rw [hl] at hn
          exact spec_mono (uadd b n (by rw [show (coOpenedOf x).shape = shapeOf x.shape from rfl] at bd; omega)) fun r hr => by rw [hr, hn]
      · exact (spec_ok _).2 ⟨by rw [if_neg fun c => c.1 (by scalar_tac)]; exact h1, rfl⟩
    rintro ⟨y, _⟩ ⟨hy, rfl⟩
    simp only [uncurry_apply_pair]
    apply spec_bind (vpush o y (by omega))
    rintro o1 ⟨b1, -⟩
    exact (spec_ok _).2 ⟨_, rfl, hy, by rw [b1, nats_append, h2, List.range_succ (n := k + 1), List.map_append, List.map_singleton, ← hy]; rfl⟩
  · rintro it it' ⟨b, o⟩ e' h'
    unfold coordinator.Opened.parcel_places_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h'.2⟩

theorem on_yes (h : GroupIs grp g) {x : coordinator.Opened} (c : bytes x.group.val = g.mark) :
    coordinator.Opened.on x grp = ok (.Ok ()) := by
  obtain ⟨a, e, ha⟩ := spec_imp_exists (group_name_spec h)
  have : x.group = a := Aeneas.Std.Array.ext _ _ (bytes_inj.1 (c.trans ha.symm))
  simp only [coordinator.Opened.on, e, bind_tc_ok, array_eq, this, decide_true, if_true]
theorem on_no (h : GroupIs grp g) {x : coordinator.Opened} (c : ¬ bytes x.group.val = g.mark) :
    coordinator.Opened.on x grp = ok (.Err .Request) := by
  obtain ⟨a, e, ha⟩ := spec_imp_exists (group_name_spec h)
  have : ¬ x.group = a := fun k => c (k ▸ ha)
  simp only [coordinator.Opened.on, e, bind_tc_ok, array_eq, this, decide_false, if_false, Bool.false_eq_true]
theorem gate_yes {α : Type} {x : coordinator.Opened} (c : bytes x.group.val = g.mark) (r : Except Fault α) :
    (coOpenedOf x).gate g r = r := if_pos c
theorem gate_no {α : Type} {x : coordinator.Opened} (c : ¬ bytes x.group.val = g.mark) (r : Except Fault α) :
    (coOpenedOf x).gate g r = .error .request := if_neg c
theorem gated_yes {α : Type} {x : coordinator.Opened} (c : bytes x.group.val = g.mark) (r : Except Stop α) :
    (coOpenedOf x).gated g r = r := if_pos c
theorem gated_no {α : Type} {x : coordinator.Opened} (c : ¬ bytes x.group.val = g.mark) (r : Except Stop α) :
    (coOpenedOf x).gated g r = .error (.request, []) := if_neg c
theorem passed_spec (pl : Slice (alloc.vec.Vec Usize)) : coordinator.passed pl ⦃ n =>
    n.val = ((pl.val.map (nats ·.val)).filter (· ≠ [])).length ⦄ := by
  unfold coordinator.passed coordinator.passed_loop
  refine index_loop _ (fun k (n : Usize) => n.val = (((pl.val.take k).map (nats ·.val)).filter (· ≠ [])).length) _
    0#usize pl.len _ (by simp) rfl ?_ ?_
  · intro i it it' n hi e h1
    have hi' : i.val < pl.val.length := by simpa using hi
    have l2 : n.val ≤ i.val := h1 ▸ (List.length_filter_le _ _).trans (by simp)
    unfold coordinator.passed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget pl rfl hi', vempty]
    rw [List.take_succ_eq_append_getElem hi', List.map_append, List.filter_append, List.length_append, ← h1,
      ← getElem!_pos pl.val i.val hi', List.map_singleton]
    generalize pl.val[i.val]! = y
    split <;> rename_i c
    · exact (spec_ok _).2 ⟨_, rfl, by rw [one_no (by simpa [nats] using c)]; rfl⟩
    · apply spec_bind (uadd n 1#usize (by scalar_tac))
      intro m hm
      exact (spec_ok _).2 ⟨_, rfl, by rw [one_yes (by simpa [nats] using c)]; exact hm⟩
  · intro it it' n e h1
    unfold coordinator.passed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [Slice.len_val, Slice.length, List.take_length] at h1⟩
/-- A call stops with the state that it took. -/
theorem stops {σ α β : Type} {x : σ} {f : α → β} {I : α → Prop} {k : coordinator.Fault} {nm : alloc.vec.Vec U8}
    {S : Except Stop β} (h : S = .error (faultOf k, nats nm.val)) :
    (do let s ← coordinator.stop k nm x; ok (core.result.Result.Err s)) ⦃ r => Keeps x f I r S ⦄ := by
  simp only [coordinator.stop, bind_tc_ok]
  exact (spec_ok _).2 ⟨h, fun _ e => by cases e; rfl⟩
theorem key_length {x : coordinator.Opened} (hx : (coOpenedOf x).Ok g) {l : ℕ} (l1 : 1 ≤ l) (l2 : l ≤ g.n)
    (h : (coOpenedOf x).keys[l - 1]! ≠ []) : (x.keys.val[l - 1]!).val.length = 64 * g.n := by
  rw [← bytes_length, ← owned_get]
  exact (hx.2.2.2.2 _ (get_mem (by rw [hx.2.2.2.1]; omega))).resolve_left h

theorem cut_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Opened) (hx : (coOpenedOf x).Ok g) (i : Usize) (reply : Slice U8)
    (i1 : 1 ≤ i.val) (i2 : i.val ≤ g.n) :
    coordinator.Opened.cut x grp i reply ⦃ r => nats r.val = (coOpenedOf x).cutUp O g i.val (bytes reply.val) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have hf : (shapeOf x.shape).Fits g := hx.1
  have lk : x.keys.val.length = g.n := by simpa [coOpenedOf] using hx.2.2.2.1
  have ll : x.lives.val.length = 64 * g.n := by simpa [coOpenedOf] using hx.2.2.1
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := bodyAt_facts U.group.ok hf
  obtain ⟨c1, c2, c3, c4, -⟩ := endAt_facts U.group.ok hx.1 i.val (l := 1) le_rfl (by omega)
  have c5 := endAt_mono (g := g) (coOpenedOf x) i.val (Nat.zero_le g.n)
  replace c1 : bodyAt g (shapeOf x.shape) 0 ≤ _ := c1
  generalize hS : Opened.cutUp O g _ _ _ = S
  unfold Opened.cutUp at hS
  dsimp only at hS
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  obtain ⟨a1, e1, h1⟩ := times 64#usize 64 j (by omega)
  obtain ⟨a2, e2, h2⟩ := times 64#usize 64 i (by omega)
  unfold coordinator.Opened.cut
  apply spec_bind (parcel_places_spec U.group U.wide x hx i i2)
  intro p hp
  have lp : p.val.length = g.n + 1 := by rw [← nats_length, hp, ends_length]
  have pg : ∀ l ≤ g.n, (p.val[l]!).val = endAt g (coOpenedOf x) i.val l := fun l hl => by rw [← nats_get, hp, ends_get _ _ hl]
  simp only [ej, e1, e2, bind_tc_ok, vget x.keys hj (by omega), vempty, decide_eq_true_eq, vget p hn (by omega),
    vget p (i := 0#usize) (k := 0) rfl (by omega)]
  split
  · exact (spec_ok _).2 (no hS fun c => c.1 ((owned_get _ _).trans (bytes_eq_nil.2 ‹_›)))
  have k0 : (coOpenedOf x).keys[i.val - 1]! ≠ [] := by rw [coOpenedOf, owned_get]; exact fun z => ‹¬ _ = []› (bytes_eq_nil.1 z)
  have pn := pg _ le_rfl
  have p0 := pg 0 (by omega)
  rw [ends_get _ _ le_rfl, ends_get _ _ (Nat.zero_le _), bytes_length] at hS
  split
  · exact (spec_ok _).2 (no hS fun c => by have := c.2.1; scalar_tac)
  have hl : reply.val.length = endAt g (coOpenedOf x) i.val g.n := by scalar_tac
  apply spec_bind (header_len_spec U.group)
  intro a ha
  apply spec_bind (digests_at_spec U.group)
  intro b hb
  apply spec_bind (body_at_spec' U.group _ hf 0#usize (by simp))
  intro c hc
  replace hc : c.val = bodyAt g (shapeOf x.shape) 0 := hc
  apply spec_bind (vrange x.lives a1 a2 64 (by omega) (by omega))
  rintro once ⟨ho, -⟩
  unfold coordinator.leaves_match coordinator.leaves_match_loop
  simp only [bind_assoc_eq]
  step as ⟨e, he⟩
  apply spec_bind (all_loop _ (fun l => ((coOpenedOf x).ends g i.val)[l - 1]! < ((coOpenedOf x).ends g i.val)[l]! →
    cut (bytes reply.val) (128 + 64 * (l - 1)) 64 = leaf O (cut (coOpenedOf x).keys[l - 1]! (64 * (i.val - 1)) 64)
      (between (bytes reply.val) ((coOpenedOf x).ends g i.val) l)) 1#usize e true (by scalar_tac) ?_ ?_)
  · intro t1 ht1
    split
    swap
    · exact (spec_ok _).2 (no hS fun c => ‹¬ _› (ht1.2 ⟨rfl, fun l a b => c.2.2.1 l (mem_upto.2 (by scalar_tac))⟩))
    have q1 := fun l (hl : l ∈ g.parties) => (ht1.1 ‹_›).2 l (by simpa using (mem_upto.1 hl).1) (by have := (mem_upto.1 hl).2; omega)
    apply spec_bind (srange reply b c (c.val - b.val) (by omega) (by omega))
    rintro s ⟨hs, -⟩
    apply spec_bind (label_digests_spec U.runs s)
    intro d hd
    apply spec_bind (digest_at_spec reply 0#usize d (by scalar_tac))
    intro t2 ht2
    rw [hd, hs, bytes_cut, hb, hc, show cut (bytes reply.val) (0#usize).val 64 = (bytes reply.val).take 64 from rfl] at ht2
    split
    swap
    · exact (spec_ok _).2 (no hS fun c => ‹¬ t2 = true› (ht2.2 c.2.2.2.1))
    apply spec_bind (srange reply c _ ((p.val[0]!).val - c.val) (by omega) (by omega))
    rintro s' ⟨hs', -⟩
    apply spec_bind (label_bodies_spec U.runs s')
    intro d' hd'
    apply spec_bind (digest_at_spec reply 64#usize d' (by scalar_tac))
    intro t3 ht3
    rw [hd', hs', bytes_cut, hc, p0] at ht3
    split
    swap
    · exact (spec_ok _).2 (no hS fun c => ‹¬ t3 = true› (ht3.2 c.2.2.2.2.1))
    apply spec_bind (sto reply a (by omega))
    rintro s4 ⟨hs4, n4⟩
    apply spec_bind (srange reply a b 7219 (by omega) (by omega))
    rintro s5 ⟨hs5, n5⟩
    apply spec_bind (sealed_spec U.runs U.wide x.sid i once s4 s5 (by omega) (by omega) (by omega))
    intro t4 ht4
    rw [ho, hs4, hs5, bytes_cut, bytes_cut, bytes_take, ha, h1, hj] at ht4
    split
    · exact (spec_ok _).2 (hp.trans (yes hS ⟨k0, hl, q1, ht2.1 ‹_›, ht3.1 ‹_›, ht4.1 ‹_›⟩).symm)
    · exact (spec_ok _).2 (no hS fun c => ‹¬ t4 = true› (ht4.2 c.2.2.2.2.2))
  · intro l it it' y l1 l2 e'
    have l1' : 1 ≤ l.val := by simpa using l1
    have l2' : l.val ≤ g.n := by omega
    obtain ⟨-, -, d3, -, d5⟩ := endAt_facts U.group.ok hx.1 i.val l1' l2'
    obtain ⟨m, em, hm⟩ := less l (k := l.val - 1) (by omega)
    obtain ⟨a3, e3, h3⟩ := times 64#usize 64 m (by omega)
    have g1 := pg _ l2'
    have g2 := pg (l.val - 1) (by omega)
    unfold coordinator.leaves_match_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, e1, e2, em, e3, sget p.deref rfl (show l.val < _ by rw [deref_val]; omega),
      sget p.deref hm (by rw [deref_val]; omega), sget x.keys.deref hm (by rw [deref_val]; omega), deref_val]
    rw [between, ends_get _ _ l2', ends_get _ _ (show l.val - 1 ≤ g.n by omega)]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, fun c => ⟨c, fun z => absurd z (by scalar_tac)⟩, fun c => c.1⟩
    have lt : endAt g (coOpenedOf x) i.val (l.val - 1) < endAt g (coOpenedOf x) i.val l.val := by scalar_tac
    obtain ⟨d6, d7, d8⟩ := d5 lt
    have kl := key_length hx l1' l2' d6
    apply spec_bind (vrange _ a1 a2 64 (by omega) (by omega))
    rintro s ⟨hs, ls⟩
    apply spec_bind (srange reply _ _ ((p.val[l.val]!).val - (p.val[l.val - 1]!).val) (by omega) (by omega))
    rintro s' ⟨hs', ls'⟩
    apply spec_bind (label_leaf_spec U.runs s s' (by omega))
    intro lf hlf
    apply spec_bind (uadd 128#usize a3 (by scalar_tac))
    intro a4 h4
    apply spec_bind (digest_at_spec reply a4 lf (by scalar_tac))
    intro t ht
    rw [hlf, hs, hs', bytes_cut, bytes_cut, h4, h3, hm, h1, hj, g1, g2, ← owned_get] at ht
    split
    · exact (spec_ok _).2 ⟨_, rfl, fun c => ⟨c, fun _ => ht.1 ‹_›⟩, fun c => c.1⟩
    · exact (spec_ok _).2 ⟨_, rfl, fun c => by simp at c, fun c => absurd (ht.2 (c.2 lt)) ‹_›⟩
  · intro it it' y e'
    unfold coordinator.leaves_match_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

end Refine.RangeKeys
