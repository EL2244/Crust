import Refine.RangeKeys.Proof.Signer
/-! # Rounds 5 and 6 of key generation -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label Within modQ field)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem rows_at (l : List (alloc.vec.Vec U32)) {i : ℕ} (h : i < l.length) : (rowsOf l)[i]! = fq l[i].val := by simp [rowsOf, h]
theorem owned_at (l : List (alloc.vec.Vec U8)) {i : ℕ} (h : i < l.length) : (owned l)[i]! = bytes l[i].val := by simp [owned, h]
theorem arrays_at {n : Usize} (l : List (Std.Array U8 n)) {i : ℕ} (h : i < l.length) : (arrays l)[i]! = bytes l[i].val := by
  simp [arrays, h]
theorem numbers_bytes (l : List U8) : numbers (bytes l) = nats l := Refine.Nilas.map_val_bytes l
theorem nats_at {ty : UScalarTy} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by simp [nats, h]
theorem rising_length {n : ℕ} {S : List ℕ} (h : Refine.Nilas.Rising n S) : S.length ≤ n := by
  have := (List.subperm_of_subset (h.1.imp Nat.ne_of_lt) (l₂ := List.range' 1 n) fun p hp => by
    have := h.2 p hp; simp; omega).length_le
  simpa using this
theorem held_lengths {h : keygen.Holdings} {sh : Shape} (hh : (heldOf h).Ok g sh) :
    h.points.val.val.length = g.n ∧ h.digests.val.length = g.n ∧ h.headers.val.length = g.n := by
  simpa [heldOf, rowsOf, owned] using And.intro hh.1 (And.intro hh.2.1 hh.2.2.1)
theorem clear_flag (b good : Bool) :
    (if b = true then ok false else ok good : Result Bool) ⦃ y => y = true ↔ good = true ∧ ¬ b = true ⦄ := by split <;> simp [*]
theorem all_get {l : List ℕ} {p : ℕ → Prop} : (∀ k < l.length, p l[k]!) ↔ ∀ i ∈ l, p i :=
  ⟨fun c i hi => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi; rw [← getElem!_pos l k hk]; exact c k hk,
    fun c k hk => c _ (by rw [getElem!_pos l k hk]; exact List.getElem_mem hk)⟩
theorem except_ok {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem except_error {ε α β : Type} (k : ε) (f : α → Except ε β) : (Except.error k >>= f) = .error k := rfl

theorem headers_spec (h : keygen.Holdings) (sh : Shape) (hh : (heldOf h).Ok g sh) (hg : g.Ok) (S : alloc.vec.Vec U8)
    (hS : g.Rising (nats S.val)) : keygen.Checked.echo_loop ⟨0#usize, S.len⟩ h S (alloc.vec.Vec.new U8) true ⦃ h' d good =>
      h' = h ∧ bytes d.val = (nats S.val).flatMap (fun i => (heldOf h).headers[i - 1]!) ∧ d.val.length ≤ 64 * 128 ∧
        (good = true ↔ ∀ i ∈ nats S.val, (heldOf h).points[i - 1]! ≠ []) ⦄ := by
  have big := usize_big
  obtain ⟨l1, -, l3⟩ := held_lengths hh
  have l4 : S.val.length ≤ 128 := by simpa using (rising_length hS).trans (group_sizes hg).2.1
  unfold keygen.Checked.echo_loop
  refine index_loop _ (fun j (y : alloc.vec.Vec U8 × Bool) => bytes y.1.val = ((List.range j).flatMap fun k =>
    (heldOf h).headers[(nats S.val)[k]! - 1]!) ∧ y.1.val.length = 64 * j ∧
      (y.2 = true ↔ ∀ k < j, (heldOf h).points[(nats S.val)[k]! - 1]! ≠ [])) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨d, good⟩ hj e ⟨d1, d2, d3⟩
    have hj' : j.val < S.val.length := by simpa using hj
    obtain ⟨m1, m2⟩ := hS.2 S.val[j.val].val (List.mem_map_of_mem (List.getElem_mem hj'))
    unfold keygen.Checked.echo_loop.body
    simp only [e, bind_tc_ok]
    dsimp only at d1 d2 d3
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have e1 : i1.val = S.val[j.val].val := by rw [hi1, ← hi]; simp
    step as ⟨v, hv⟩
    subst hv
    step as ⟨i2, hi2⟩
    step as ⟨p, hp⟩
    step as ⟨b, hb⟩
    have hb' : b = true ↔ (heldOf h).points[(nats S.val)[j.val]! - 1]! = [] := by
      rw [nats_at _ hj', ← e1, ← hi2, show (heldOf h).points = rowsOf h.points.val.val from rfl, rows_at _ (by omega), ← hp, hb]
      simp [fq]
    apply spec_bind (clear_flag b good)
    intro good1 hg1
    step as ⟨i3, hi3⟩
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have la : a.val.length = 64 := a.property
    step as ⟨d', hd'⟩
    refine ⟨_, rfl, ?_, by simp [hd', hs, d2]; omega, ?_⟩
    · rw [List.range_succ, List.flatMap_append, ← d1, List.flatMap_singleton, nats_at _ hj', ← e1, ← hi3,
        show (heldOf h).headers = arrays h.headers.val from rfl, arrays_at _ (by omega), ← ha, hd', hs, bytes_append, to_slice_val]
    · rw [hg1, d3, hb', Nat.forall_lt_succ_right]
  · rintro it it' ⟨d, good⟩ e ⟨d1, d2, d3⟩
    unfold keygen.Checked.echo_loop.body
    simp only [e, bind_tc_ok]
    rw [vec_len_val] at d1 d2 d3
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, d2.trans_le (by omega), d3.trans ?_⟩
    · rw [d1, ← flatMap_range_get (nats S.val), nats_length]
    · rw [← nats_length S.val]
      exact all_get (p := fun i => (heldOf h).points[i - 1]! ≠ [])

theorem echo_deal_spec [X : Ext] (U : Under X O grp g) (req : Slice U8) (x : keygen.Checked)
    (hx : Own g x.session.group (CheckedGood g x)) : keygen.Checked.echo x grp req ⦃ r =>
      Moves id echoedOf (EchoedGood g) r ((checkedOf x).echo O g (bytes req.val)) ⦄ := by
  have big := usize_big
  have hf := U.group.f
  obtain ⟨-, a2, -, -, a5, -⟩ := group_sizes U.group.ok
  unfold keygen.Checked.echo Checked.echo
  step with session_on_spec U.group as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (checkedOf x).session.on g = _ from hr]; rfl)
  obtain ⟨g1, g2, g3⟩ := hx hr.2
  rw [show (checkedOf x).session.on g = _ from hr.1]
  simp only [branch_ok, bind_tc_ok, except_ok, bytes_length]
  split
  · exact (spec_ok _).2 (if_pos (by scalar_tac))
  rw [if_neg (by scalar_tac)]
  step as ⟨s, hs, hsl⟩
  step as ⟨S, hS⟩
  have eS : bytes S.val = (bytes req.val).drop 32 := by simp [hS, hs, bytes_drop]
  rw [← eS, numbers_bytes, nats_length]
  step as ⟨d, hd⟩
  split
  · exact (spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  step with rising_spec U.group as ⟨b, hb⟩
  rw [deref_val, numbers_bytes] at hb
  split
  swap
  · exact (spec_ok _).2 (if_pos (.inr (.inl fun c => ‹¬ b = true› (hb.2 c))))
  have hR := hb.1 ‹_›
  have l4 : S.val.length ≤ 128 := by simpa using (rising_length hR).trans a2
  step with headers_spec x.held _ g2 U.group.ok S hR as ⟨h, hd, good, e1, e2, e3, e4⟩
  split
  swap
  · exact (spec_ok _).2 (if_pos (.inr (.inr (by by_contra c; exact ‹¬ good = true› (e4.2 fun i hi e => c ⟨i, hi, e⟩)))))
  have e4 := e4.1 ‹_›
  rw [if_neg (by rintro (c | c | ⟨i, hi, e⟩); exacts [by scalar_tac, c hR, e4 i hi e])]
  step as ⟨a, ha⟩
  step with label_deal_spec U.runs x.session.sid a S.deref hd.deref U.wide (by simp; omega) (by simp; omega) as ⟨dl, hdl⟩
  step with links_echo_spec U _ g1.2.2 as ⟨reply, hrep⟩
  rw [deref_val, deref_val, ha, eS, e2, cut, List.drop_zero, List.append_assoc _ _ (List.drop ..), List.take_append_drop] at hdl
  subst e1
  exact ⟨by simp only [echoedOf, hrep, hdl]; rfl, ⟨g1, g2, hR, e4⟩, g3⟩

theorem spares_spec [X : Ext] (U : Under X O grp g) (req : Slice U8) (x : keygen.DealEchoed)
    (hx : Own g x.session.group (EchoedGood g x)) : keygen.DealEchoed.spares x grp req ⦃ r =>
      Moves id echoedOf (EchoedGood g) r ((echoedOf x).spares O g (bytes req.val)) ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨-, a2, -⟩ := group_sizes U.group.ok
  unfold keygen.DealEchoed.spares DealEchoed.spares keygen.DealEchoed.spares_loop
  step with session_on_spec U.group as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (echoedOf x).session.on g = _ from hr]; rfl)
  have hg := hx hr.2
  obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := id hg
  rw [show (echoedOf x).session.on g = _ from hr.1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  step with links_hold_spec U _ g1.2.2 as ⟨r1, h1⟩
  rcases r1 with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (echoedOf x).session.links.hold O g (echoedOf x).deal _ = _ from h1]; rfl)
  rw [show (echoedOf x).session.links.hold O g (echoedOf x).deal _ = _ from h1.1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  have l4 : x.counted.val.length ≤ 128 := by simpa [echoedOf] using (rising_length g3).trans a2
  have l5 : (shapeOf x.session.shape).spares ≤ 2046 := by have := g1.1.2.2; simp only [Shape.spares, sessionOf, echoedOf] at *; omega
  obtain ⟨l1, -⟩ := held_lengths g2
  have sv : shape.SEED.val = 17 := by simp [shape.SEED]
  have tv : shape.SPOT_TESTS.val = 2 := by simp [shape.SPOT_TESTS]
  apply spec_bind (spares_len_spec _ g1.1.2.2.2 g1.1.2.2.1)
  intro sp hsp
  step as ⟨a, ha⟩
  rw [sv] at ha
  step as ⟨each, he⟩
  have bd : each.val * x.counted.len.val ≤ 40000 * 128 := Nat.mul_le_mul (by omega) (by rw [vec_len_val]; exact l4)
  step as ⟨room, hroom⟩
  let F (i : ℕ) := spotValues O g (shapeOf x.session.shape) (bytes x.deal.val) i (heldOf x.held).points[i - 1]!
  apply spec_bind (index_loop _ (fun j (v : alloc.vec.Vec U32) => Red v.val ∧ v.val.length ≤ 40000 * j ∧
    fq v.val = (List.range j).flatMap fun k => F (nats x.counted.val)[k]!) (fun y : keygen.Holdings × alloc.vec.Vec U32 =>
      y.1 = x.held ∧ Red y.2.val ∧ y.2.val.length ≤ 40000 * 128 ∧ fq y.2.val = (nats x.counted.val).flatMap F) _ _ _
    (by simp) (by simp) ?_ ?_)
  · rintro ⟨h, v⟩ ⟨rfl, v1, v2, v3⟩
    simp only [uncurry_apply_pair] at v1 v2 v3 ⊢
    step with put_values_spec (alloc.vec.Vec.new U8) v.deref (by rwa [deref_val]) (by simp [packedLen]; omega) as ⟨reply, hrep⟩
    apply spec_bind (Refine.Nilas.vec_zeroize_spec _ v)
    intro _ _
    exact (spec_ok _).2 ⟨by simp only [hrep, deref_val, v3]; rfl, hg⟩
  · rintro j it it' v hj e ⟨v1, v2, v3⟩
    have hj' : j.val < x.counted.val.length := by simpa using hj
    have hm : x.counted.val[j.val].val ∈ nats x.counted.val := List.mem_map_of_mem (List.getElem_mem hj')
    obtain ⟨m1, m2⟩ := g3.2 _ hm
    unfold keygen.DealEchoed.spares_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [← hi] at hm m1 m2
    step as ⟨p, hp⟩
    subst hp
    step as ⟨i1, hi1⟩
    have e1 : i1.val = i.val := by rw [hi1]; simp
    step as ⟨i2, hi2⟩
    step as ⟨p, hp⟩
    have ep : (heldOf x.held).points[i.val - 1]! = fq p.val := by rw [← e1, ← hi2, hp]; exact rows_at _ _
    have lp := (g2.2.2.2 _ (g4 _ hm)).1
    rw [show (echoedOf x).held = heldOf x.held from rfl, ep, fq_length] at lp
    step with spot_values_spec U x.session.shape g1.1 x.deal i p.deref v (by rw [deref_val, hp]; exact g5 _ (List.getElem_mem _)) v1
      (by rw [deref_val, lp]; exact Nat.le_add_right _ _) (by omega) as ⟨v', w1, w2, w3⟩
    refine ⟨_, rfl, w1, by omega, ?_⟩
    rw [List.range_succ, List.flatMap_append, ← v3, List.flatMap_singleton, nats_at _ hj', ← hi, w3, deref_val, ← ep]
  · rintro it it' v e ⟨v1, v2, v3⟩
    unfold keygen.DealEchoed.spares_loop.body
    simp only [e, bind_tc_ok]
    rw [vec_len_val] at v2 v3
    exact (spec_ok _).2 ⟨_, rfl, rfl, v1, by show v.val.length ≤ _; omega, by rw [← flatMap_range_get, nats_length]; exact v3⟩

end Refine.RangeKeys
