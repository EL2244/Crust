import Refine.LargeEngine.Proof.Side.Facts
/-! # The terms of a level -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof
variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K
variable {P : Plan} {d : Slice base.Data} {pts : List Vector} {me test : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)} {Z : Sided ρ}

theorem dot_spec (a b : Slice L) {n : ℕ} {f g : ℕ → Chk ρ} (ha : Are I.one a.val n f) (hb : Are I.one b.val n g) :
    check.side.dot C a b ⦃ r => I.one r (∑ i ∈ range n, f i * g i) ⦄ := by
  unfold check.side.dot check.side.dot_loop
  have hl : (Slice.len a).val = n := by simpa using ha.1
  refine spec_bind K.zero_one fun o ho => index_loop _ (fun k (r : L) => I.one r (∑ i ∈ range k, f i * g i)) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · rintro i it it' r hi nx hr
    simp only [check.side.dot_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at hi
    exact spec_bind (ha.index hi) fun _ h1 => spec_bind (hb.index hi) fun _ h2 => spec_bind (K.times _ _ _ _ h1 h2) fun _ h3 =>
      spec_bind (K.plus _ _ _ _ hr h3) fun _ h4 => (spec_ok _).2 ⟨_, rfl, by rwa [sum_range_succ]⟩
  · rintro it it' r nx hr
    simp only [check.side.dot_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ hr⟩

theorem at_node_spec (cross below : Slice L) (b i : Usize) {f : ℕ → ℕ → Chk ρ} (hb : 1 ≤ b.val ∧ b.val ≤ 8) (hi : i.val < 16)
    (hc : Are I.one cross.val (b.val * b.val) fun k => f (k / b.val) (k % b.val))
    (hd : ∀ a x, I.one a x → check.ring.basis C below a ⦃ r => Are I.one r.val b.val ((basisAt ρ b.val x).getD · 0) ⦄) :
    check.side.at_node C cross below b i ⦃ r => I.one r (if i.val < b.val then f i.val i.val else ∑ m ∈ range b.val,
      (basisAt ρ b.val (knot ρ i.val)).getD m 0 * ∑ k ∈ range b.val, (basisAt ρ b.val (knot ρ i.val)).getD k 0 * f m k) ⦄ := by
  have := w64 C
  have m2 : b.val * b.val ≤ 64 := Nat.mul_le_mul hb.2 hb.2
  unfold check.side.at_node
  split
  · have lt : i.val < b.val := by scalar_tac
    have := index_lt lt lt
    refine spec_bind (add_is b 1#usize rfl (by simp; omega)) fun j ej =>
      spec_bind (mul_is i j (n := i.val * b.val + i.val) (by rw [ej]; simp [mul_add]) (by omega)) fun k ek =>
      spec_mono (hc.index (by omega)) fun r h => ?_
    rwa [ek, block_div _ lt, block_mod _ lt, ← if_pos lt (t := f i.val i.val)] at h
  · rw [if_neg (by scalar_tac)]
    refine spec_bind (K.node i hi) fun t ht => spec_bind (hd _ _ ht) fun w hw => spec_bind K.zero_one fun o ho => ?_
    have hl : (alloc.vec.Vec.len w).val = b.val := by simpa using hw.1
    unfold check.side.at_node_loop
    refine index_loop _ (fun n (r : L) => I.one r (∑ m ∈ range n, (basisAt ρ b.val (knot ρ i.val)).getD m 0 *
      ∑ k ∈ range b.val, (basisAt ρ b.val (knot ρ i.val)).getD k 0 * f m k)) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
    · rintro m it it' r hm nx hr
      simp only [check.side.at_node_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      rw [hl] at hm
      have m1 : m.val * b.val + b.val ≤ b.val * b.val := succ_mul_le hm
      refine spec_bind (hw.at hm) fun u hu => spec_bind (mul_is m b rfl (by omega)) fun a ea =>
        spec_bind (add_is m 1#usize rfl (by simp; omega)) fun m' em =>
        spec_bind (mul_is m' b (n := m.val * b.val + b.val) (by rw [em]; simp [add_mul]) (by omega)) fun z ez => ?_
      have := hc.1
      step as ⟨s, hs, _⟩
      have A := hc.slice (a := a.val) (b := z.val) (by omega) (by omega)
      rw [← hs, show z.val - a.val = b.val by omega] at A
      refine spec_bind (dot_spec C _ s (deref_val w ▸ hw) (A.congr (g := f m.val) fun k hk => by rw [ea, block_div _ hk, block_mod _ hk]))
        fun _ h1 => spec_bind (K.times _ _ _ _ hu h1) fun _ h3 =>
        spec_bind (K.plus _ _ _ _ hr h3) fun _ h4 => (spec_ok _).2 ⟨_, rfl, by rwa [sum_range_succ]⟩
    · rintro it it' r nx hr
      simp only [check.side.at_node_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hl ▸ hr⟩

/-- An element is added to the lanes of one plane from lane a on. -/
theorem write_plane (o : Planes Self (UScalar ty)) (g : Grid) (s : Slice (UScalar ty)) (a : Usize) (b : L) (y : Chk ρ) (ho : Holds ρ o g)
    (hp : g.planes = 1) (es : s.val = o.data.val) (ha : a.val + degreeOf ρ ≤ g.count) (hb : I.one b y) :
    C.write s a b ⦃ r => ∀ v : alloc.vec.Vec (UScalar ty), v.val = r.val → Holds (Self := Self) ρ { o with data := v } ⟨1, g.count, fun _ j =>
      g.val 0 j + if a.val ≤ j ∧ j < a.val + degreeOf ρ then coef ρ y (j - a.val) else 0⟩ ⦄ := by
  have := ho.caps
  have := le_wordsFor ρ g.count
  refine spec_mono (K.write s a b y (by rw [es, ho.length, hp, one_mul]; omega) (by omega) (es ▸ ho.reduced) hb) fun r h v ev => ?_
  rw [es, ← ev] at h
  refine ho.became (x' := { o with data := v }) h rfl rfl hp.symm rfl fun c hc j hj => ?_
  obtain rfl : c = 0 := by omega
  have := ho.see hc hj
  rw [zero_mul, zero_add] at this ⊢
  rw [this]
  split
  · dsimp only
    split <;> simp
  · rw [if_neg (by omega), add_zero]

omit K in
/-- What the check draws for a test with rows. -/
theorem drawn_wires (c : Scene P d pts me test ρ) : let W := wiresAt P test; let n := degreeOf ρ
    Sourced P W.x0 ρ n .Whole ∧ Sourced P W.y0 ρ n .Whole ∧ List.Forall₂ (fun w b =>
      Sourced P w ρ (n / coords ρ * upTo (2 * b - 2) P.terms.slots.val) .Whole) W.masks.val (layout P.steps.val ρ).blocks ∧
    Sourced P W.beta ρ n .Equal ∧ Sourced P W.last ρ (n / coords ρ) .OneWhole := by
  obtain ⟨h1, h2⟩ : test < P.tests.val.length ∧ (testAt P test).rows.isSome := by simpa [withRows] using c.rows
  have ok := (c.formed.tests (testAt P test) (by rw [testAt, List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _)).2
  obtain ⟨W, e⟩ := Option.isSome_iff_exists.1 h2
  rw [e, c.ring] at ok
  obtain ⟨-, -, b, p1, p2, p3, p4, p5, -⟩ := ok
  rw [wiresAt, e, ← b]
  exact ⟨p1, p2, p3, p4, p5⟩
theorem held_source (c : Scene P d pts me test ρ) {w : Usize} {n : ℕ} {s : Shape} (h : Sourced P w ρ n s) :
    check.rows.held C.baseHeldInst d w ⦃ r => Holds ρ r (gridAt pts w.val) ∧ (gridAt pts w.val).planes = coords ρ ∧ (gridAt pts w.val).count = n ⦄ :=
  spec_mono (held_spec C c.data c.stands w h.1.1 h.1.2.1) fun _ p => ⟨p.1, p.2.1, p.2.2.trans h.1.2.2.1⟩
theorem hold_spec' (o : Planes Self (UScalar ty)) (g : Grid) (h : Holds ρ o g) : C.baseHeldInst.hold o ⦃ r => IsData r (some (ρ, g)) ⦄ :=
  spec_mono (K.hold o) fun _ p => (p.2 g).2 h

theorem terms_loop_spec (v : alloc.vec.Vec Element) (z : T) (kept cross below : alloc.vec.Vec L) (m : R) (b n slots low e : Usize)
    (masks out : Planes Self (UScalar ty)) (g : Grid) {w : ℕ → Pt ρ} {f : ℕ → ℕ → Chk ρ} (hv : Are (IsElem ρ) v.val slots.val w)
    (hz : I.ten z (rootOf ρ ^ ·)) (hk : kept.val = []) (hm : I.room m) (hb : 1 ≤ b.val ∧ b.val ≤ 8) (hn : n.val = degreeOf ρ)
    (hs : 1 ≤ slots.val) (hl : low.val ≤ degreeOf ρ) (he : e.val = 2 * b.val - 2)
    (hc : Are I.one cross.val (b.val * b.val) fun k => f (k / b.val) (k % b.val))
    (hd : ∀ a x, I.one a x → check.ring.basis C below.deref a ⦃ r => Are I.one r.val b.val ((basisAt ρ b.val x).getD · 0) ⦄)
    (hg : Holds ρ masks g) (hp : g.planes = coords ρ) (hw : g.count = low.val * upTo e.val slots.val)
    (ho : Holds ρ out (.zero 1 (degreeOf ρ * e.val))) :
    let mask := fun i => joinOf ρ (scaled ρ (tensor ρ (g.part (low.val * (i / slots.val)) low.val)) (w (i % slots.val)))
    let value := fun i => if i < b.val then f i i else ∑ m ∈ range b.val,
      (basisAt ρ b.val (knot ρ i)).getD m 0 * ∑ k ∈ range b.val, (basisAt ρ b.val (knot ρ i)).getD k 0 * f m k
    check.side.Side.level_loop C ⟨0#usize, e⟩ v z kept m b n slots cross low masks below out ⦃ k' m' o => Are I.one k'.val e.val mask ∧ I.room m' ∧
      Holds ρ o (laidOut ((List.range e.val).map fun i => value (i + 1) - mask i)) ⦄ := by
  intro mask value
  have := w64 C
  have := degree_le ρ
  have := degree_pos ρ
  unfold check.side.Side.level_loop
  refine index_loop _ (fun k (u : alloc.vec.Vec L × R × Planes Self (UScalar ty)) => Are I.one u.1.val k mask ∧ I.room u.2.1 ∧
    Holds ρ u.2.2 ⟨1, degreeOf ρ * e.val, fun _ j => if j < degreeOf ρ * k then
      coef ρ (value (j / degreeOf ρ + 1) - mask (j / degreeOf ρ)) (j % degreeOf ρ) else 0⟩) _ _ _ _ (by simp)
    ⟨hk ▸ Are.nil, hm, ho.congr_int rfl rfl fun _ _ _ _ => by simp⟩ ?_ ?_
  · rintro i it it' ⟨kp, r, o⟩ hi nx ⟨q1, q2, q3⟩
    obtain ⟨s, back, e1, e2, e3⟩ := lend_vec o.data
    simp only [check.side.Side.level_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, e1]
    have d1 : i.val / slots.val < upTo e.val slots.val := by
      rw [upTo, Nat.div_lt_iff_lt_mul hs]
      have := Nat.div_add_mod (e.val + slots.val - 1) slots.val
      have := Nat.mod_lt (e.val + slots.val - 1) hs
      rw [mul_comm]; omega
    have d2 : low.val * (i.val / slots.val) + low.val ≤ g.count := by rw [hw, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ d1
    have d3 : degreeOf ρ * i.val + degreeOf ρ ≤ degreeOf ρ * e.val := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    have := hg.caps
    have := q3.caps
    refine spec_bind (add_is i 1#usize (n := i.val + 1) rfl (by omega)) fun i1 f1 =>
      spec_bind (at_node_spec C _ _ b i1 hb (by omega) (deref_val cross ▸ hc) hd) fun y hy => spec_bind (div_is i slots hs) fun i2 f2 =>
      spec_bind (mul_is low i2 (by rw [f2]) (by omega)) fun i3 f3 => spec_bind (whole_spec C masks g i3 low hg hp (by omega) hl) fun t ht =>
      spec_bind (rem_is i slots hs) fun i4 f4 => spec_bind (hv.at (f4 ▸ Nat.mod_lt _ hs)) fun a ha =>
      spec_bind (Sides.scale_spec C _ _ _ _ ht ha) fun t1 h1 => spec_bind (Sides.join_spec C _ _ _ _ hz h1 q2) fun ⟨t2, r'⟩ ⟨h2, h3⟩ =>
      spec_bind (q1.push (x := t2) (by rw [f3, f4] at h2; exact h2) (by omega)) fun kp' h4 =>
      spec_bind (mul_is n i (by rw [hn]) (by dsimp only at this; omega)) fun i5 f5 => spec_bind (h4.at (Nat.lt_succ_self _)) fun t5 h5 =>
      spec_bind (Sides.minus_spec C _ _ _ _ hy h5) fun t6 h6 => spec_bind (write_plane C o _ s i5 t6 _ q3 rfl e2 (by rw [f5]; exact d3) h6)
      fun s' h7 => (spec_ok _).2 ⟨_, rfl, h4, h3, (h7 _ (e3 s')).congr_int rfl rfl fun _ _ j _ => ?_⟩
    dsimp only
    rw [f5, f1, Nat.mul_succ]
    by_cases c : j < degreeOf ρ * i.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), add_zero]
    · rw [if_neg c, zero_add]
      refine if_ctx_congr (by omega) (fun c' => ?_) fun _ => rfl
      have e : j = i.val * degreeOf ρ + (j - degreeOf ρ * i.val) := by rw [mul_comm]; omega
      conv_rhs => rw [e, block_div _ (by omega), block_mod _ (by omega)]
  · rintro it it' ⟨kp, r, o⟩ nx ⟨q1, q2, q3⟩
    simp only [check.side.Side.level_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, q1, q2, q3.congr_int rfl (by simp [laidOut]) fun _ _ j hj => ?_⟩
    have : j / degreeOf ρ < e.val := Nat.div_lt_of_lt_mul hj
    simp only [laidOut, if_pos (show j < degreeOf ρ * e.val from hj)]
    rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]

end Refine.LargeEngine.Sides
