import Refine.LargeEngine.Proof.Side.Facts
/-! # The cross terms of whole entries -/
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

omit K in
theorem sum_getD {α M : Type} [AddCommMonoid M] (l : List α) (f : α → M) (a : α) : (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i a) := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ', ih, add_comm]; rfl
omit K in
theorem extras (h : IsSide I P me test x Z) : Are (fun a (b : Ten ρ × ℕ × Chk ρ) => I.ten a.1 b.1 ∧ a.2.1.val = b.2.1 ∧ I.one a.2.2 b.2.2)
    x.extra.val Z.extra.length (Z.extra.getD · (0, 0, 0)) := Are.of_forall h.extra _

theorem left_spec (h : IsSide I P me test x Z) (a : Usize) (s : S) (ha : a.val < Z.s.length) (hs : I.sum s 0) :
    check.side.Side.left C x a s ⦃ t x' s' => I.ten t (Z.left P me a.val) ∧ IsSide I P me test x' Z ∧ I.sum s' 0 ⦄ := by
  unfold check.side.Side.left
  have hl : (alloc.vec.Vec.len x.extra).val = Z.extra.length := by simpa using (extras h).1
  refine spec_bind ((Are.of_forall h.s 0).at ha) fun t ht =>
    spec_bind (add_dual_spec C s _ t x.room _ _ _ hs (deref_val x.theta ▸ Are.of_map h.theta) ht h.room) fun ⟨s1, m⟩ ⟨h1, h2⟩ =>
    spec_bind (K.take _ _ h1) fun ⟨y, s2⟩ ⟨h3, h4⟩ => spec_bind (Pₘ := fun (t : T) => I.ten t (Z.left P me a.val)) ?_ fun y' h5 =>
    (spec_ok _).2 ⟨h5, with_room h h2, h4⟩
  unfold check.side.Side.left_loop
  refine index_loop _ (fun k (t : T) => I.ten t (dual (atMe P me Z.values .Out) (Z.s.getD a.val 0) + ∑ i ∈ range k,
    if (Z.extra.getD i (0, 0, 0)).2.1 = a.val then (Z.extra.getD i (0, 0, 0)).1 else 0)) _ _ _ _ (by simp) (by simpa using h3) ?_ ?_
  · rintro i it it' t hi nx ht
    simp only [check.side.Side.left_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at hi
    refine spec_bind ((extras h).at hi) fun ⟨_, j, _⟩ ⟨_, e, _⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    dsimp only at e
    split
    · refine spec_bind ((extras h).at hi) fun ⟨u, _, _⟩ ⟨hu, _⟩ => spec_bind (K.add_to _ _ _ _ ht hu) fun t' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [sum_range_succ, if_pos (by scalar_tac), ← add_assoc]
    · exact (spec_ok _).2 ⟨_, rfl, by rwa [sum_range_succ, if_neg (by scalar_tac), add_zero]⟩
  · rintro it it' t nx ht
    simp only [check.side.Side.left_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [Sided.left, sum_getD _ _ (0, 0, 0), ← hl]⟩

theorem cross_entry_spec (h : IsSide I P me test x Z) (hy : Z.y.length = Z.s.length) (t : T) (X : Ten ρ) (each r : Usize) (sums : Slice S)
    {b : ℕ} {e : ℕ → Ten ρ} (ht : I.ten t X) (hs : Are I.sum sums.val b e) (hb : b ≤ 8) (h1 : each.val < 2 ^ 50) (h2 : r.val < 2 ^ 50) :
    check.side.Side.cross_entry C x t each r sums ⦃ x' s' => IsSide I P me test x' Z ∧ Are I.sum s'.val b fun o =>
      e o + if o * each.val + r.val < Z.s.length then X * Z.y.getD (o * each.val + r.val) 0 else 0 ⦄ := by
  have := w64 C
  unfold check.side.Side.cross_entry check.side.Side.cross_entry_loop
  have hl : (Slice.len sums).val = b := by simpa using hs.1
  refine index_loop _ (fun k (z : check.side.Side Self L T S G U R (UScalar ty) × Slice S) => IsSide I P me test z.1 Z ∧
    Are I.sum z.2.val b fun o => if o < k then e o + if o * each.val + r.val < Z.s.length then X * Z.y.getD (o * each.val + r.val) 0 else 0
      else e o) _ _ _ _ (by simp) ⟨h, hs.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro o it it' ⟨y, s⟩ ho nx ⟨q1, q2⟩
    simp only [check.side.Side.cross_entry_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at ho
    have m1 : o.val * each.val ≤ 8 * 2 ^ 50 := Nat.mul_le_mul (by omega) h1.le
    have hn : (alloc.vec.Vec.len y.s).val = Z.s.length := by simpa using q1.s.length_eq
    refine spec_bind (mul_is o each rfl (by omega)) fun a1 e1 => spec_bind (add_is a1 r (by rw [e1]) (by omega)) fun a2 e2 => ?_
    split
    · have lt : o.val * each.val + r.val < Z.s.length := by scalar_tac
      refine spec_bind (q2.lend ho) fun ⟨u, back⟩ ⟨hu, hb⟩ => spec_bind (mul_is o each rfl (by omega)) fun a3 e3 =>
        spec_bind (add_is a3 r (by rw [e3]) (by omega)) fun a4 e4 => spec_bind ((Are.of_forall q1.y 0).at (by omega)) fun v hv =>
        spec_bind (K.add_lanewise _ _ _ _ _ _ _ hu ht hv q1.room) fun ⟨u', m⟩ ⟨h3, h4⟩ => (spec_ok _).2 ⟨_, rfl, with_room q1 h4, ?_⟩
      dsimp only
      rw [hb]
      refine q2.set _ ?_ fun j _ ne => if_congr (by omega) rfl rfl
      rw [if_neg (lt_irrefl _), e4] at h3
      rwa [if_pos (Nat.lt_succ_self _), if_pos lt]
    · refine (spec_ok _).2 ⟨_, rfl, q1, q2.congr fun j _ => ?_⟩
      by_cases c : j = o.val
      · rw [c, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), if_neg (by scalar_tac), add_zero]
      · exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨y, s⟩ nx ⟨q1, q2⟩
    simp only [check.side.Side.cross_entry_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q1, q2.congr fun m hm => if_pos (hl ▸ hm)⟩

theorem cross_block_spec (h : IsSide I P me test x Z) (hy : Z.y.length = Z.s.length) (m each : Usize) (s : S) (sums : Slice S) {b : ℕ}
    (h0 : I.sum s 0) (hs : Are I.sum sums.val b fun _ => 0) (hb : b ≤ 8) (hm : m.val < 8) (h1 : each.val < 2 ^ 46) :
    check.side.Side.cross_block C x m each s sums ⦃ x' s' r => IsSide I P me test x' Z ∧ I.sum s' 0 ∧ Are I.sum r.val b fun o =>
      crossing Z.s.length each.val m.val o fun a y => Z.left P me a * Z.y.getD y 0 ⦄ := by
  have := w64 C
  have m1 : m.val * each.val ≤ 8 * 2 ^ 46 := Nat.mul_le_mul (by omega) h1.le
  have hn : (alloc.vec.Vec.len x.s).val = Z.s.length := by simpa using h.s.length_eq
  unfold check.side.Side.cross_block
  refine spec_bind (mul_is m each rfl (by omega)) fun a ea => spec_bind (add_is m 1#usize rfl (by simp; omega)) fun m' em =>
    spec_bind (mul_is m' each (n := m.val * each.val + each.val) (by rw [em]; simp [add_mul]) (by omega)) fun z ez =>
    spec_bind (min_is _ z) fun w ew => ?_
  unfold check.side.Side.cross_block_loop
  refine span_loop stepsSize _ (fun k (u : check.side.Side Self L T S G U R (UScalar ty) × S × Slice S) => IsSide I P me test u.1 Z ∧
    I.sum u.2.1 0 ∧ Are I.sum u.2.2.val b fun o => ∑ r ∈ range (k - a.val),
      if m.val * each.val + r < Z.s.length ∧ o * each.val + r < Z.s.length then
        Z.left P me (m.val * each.val + r) * Z.y.getD (o * each.val + r) 0 else 0) _ _ _ _ ⟨h, h0, hs.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro i it it' ⟨y, u, v⟩ h2 h3 nx ⟨q1, q2, q3⟩
    simp only [check.side.Side.cross_block_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (left_spec C q1 i u (by omega) q2) fun ⟨t, y1, u1⟩ ⟨p1, p2, p3⟩ => spec_bind (mul_is m each rfl (by omega)) fun a1 e1 =>
      spec_bind (sub_is i a1 (by omega)) fun r er => spec_bind (cross_entry_spec C p2 hy t _ each r v p1 q3 hb (by omega) (by omega))
      fun ⟨y2, v1⟩ ⟨p4, p5⟩ => spec_bind (wiped K.wipes.2.1 t) fun _ _ => (spec_ok _).2 (.inl ⟨_, rfl, p4, p3, p5.congr fun o _ => ?_⟩)
    rw [show i.val + 1 - a.val = r.val + 1 by omega, sum_range_succ, show i.val - a.val = r.val by omega,
      show m.val * each.val + r.val = i.val by omega]
    simp only [show i.val < Z.s.length by omega, true_and]
  · rintro it it' ⟨y, u, v⟩ nx ⟨q1, q2, q3⟩
    simp only [check.side.Side.cross_block_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, q1, q2, q3.congr fun o _ => ?_⟩
    exact sum_subset (range_subset_range.2 (by omega)) fun r h1 h2 => if_neg (by simp only [mem_range] at h1 h2; omega)

theorem add_totals_spec (a : Slice L) (sums : Slice S) {b : ℕ} {f : ℕ → Chk ρ} {e : ℕ → Ten ρ} (ha : Are I.one a.val b f)
    (hs : Are I.sum sums.val b e) : check.side.add_totals C a sums ⦃ r s' =>
      Are I.one r.val b (fun i => f i + ∑ c ∈ range (coords ρ), e i c) ∧ Are I.sum s'.val b fun _ => 0 ⦄ := by
  unfold check.side.add_totals check.side.add_totals_loop
  have hl : (Slice.len sums).val = b := by simpa using hs.1
  refine index_loop _ (fun k (z : Slice L × Slice S) => Are I.one z.1.val b (fun i => if i < k then f i + ∑ c ∈ range (coords ρ), e i c else f i) ∧
    Are I.sum z.2.val b fun i => if i < k then 0 else e i) _ _ _ _ (by simp) ⟨ha.congr fun _ _ => by simp, hs.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi nx ⟨q1, q2⟩
    simp only [check.side.add_totals_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at hi
    refine spec_bind (q1.index hi) fun t ht => spec_bind (q2.lend hi) fun ⟨s, back⟩ ⟨h1, hb⟩ => spec_bind (K.total _ _ h1) fun ⟨y, s'⟩ ⟨h2, h3⟩ =>
      spec_bind (K.plus _ _ _ _ ht h2) fun z hz => spec_bind (Slice.update_spec u i z (by have := q1.1; scalar_tac)) fun u' eu =>
      (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      rw [eu, Slice.set_val_eq]
      exact q1.set _ (by simpa using hz) fun j _ ne => if_congr (by omega) rfl rfl
    · dsimp only
      rw [hb]
      exact q2.set _ (by simpa using h3) fun j _ ne => if_congr (by omega) rfl rfl
  · rintro it it' ⟨u, v⟩ nx ⟨q1, q2⟩
    simp only [check.side.add_totals_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at q1 q2
    exact (spec_ok _).2 ⟨_, rfl, q1.congr fun m hm => if_pos hm, q2.congr fun m hm => if_pos hm⟩

theorem cross_whole_spec (h : IsSide I P me test x Z) (hy : Z.y.length = Z.s.length) (hn : Z.s.length < 2 ^ 45) (b : Usize) (cross : Slice L)
    {f : ℕ → Chk ρ} (hb : 1 ≤ b.val ∧ b.val ≤ 8) (hc : Are I.one cross.val (b.val * b.val) f) :
    check.side.Side.cross_whole C x b cross ⦃ x' r => IsSide I P me test x' Z ∧ Are I.one r.val (b.val * b.val) fun k => f k +
      crossing Z.s.length (upTo Z.s.length b.val) (k / b.val) (k % b.val) fun a y => pairing ρ (Z.left P me a) (Z.y.getD y 0) ⦄ := by
  have := w64 C
  have hl : (alloc.vec.Vec.len x.s).val = Z.s.length := by simpa using h.s.length_eq
  unfold check.side.Side.cross_whole
  refine spec_bind (ceil_is _ b hb.1) fun each ee => spec_bind K.sum fun s h0 => spec_bind (zeros_spec C b (by omega)) fun sums hs => ?_
  rw [hl] at ee
  have he : each.val < 2 ^ 46 := by rw [ee]; exact (Nat.div_le_self _ _).trans_lt (by omega)
  unfold check.side.Side.cross_whole_loop
  refine index_loop _ (fun j (z : check.side.Side Self L T S G U R (UScalar ty) × Slice L × S × alloc.vec.Vec S) => IsSide I P me test z.1 Z ∧
    I.sum z.2.2.1 0 ∧ Are I.sum z.2.2.2.val b.val (fun _ => 0) ∧ Are I.one z.2.1.val (b.val * b.val) fun k => f k + if k < j * b.val then
      crossing Z.s.length each.val (k / b.val) (k % b.val) fun a y => pairing ρ (Z.left P me a) (Z.y.getD y 0) else 0) _ _ _ _ (by simp)
    ⟨h, h0, hs, hc.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro m it it' ⟨y, c, u, v⟩ hm nx ⟨q1, q2, q3, q4⟩
    obtain ⟨s1, back, e1, e2, e3⟩ := lend_vec v
    simp only [check.side.Side.cross_whole_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, e1]
    have m1 : m.val * b.val + b.val ≤ b.val * b.val := succ_mul_le hm
    have m2 : b.val * b.val ≤ 64 := Nat.mul_le_mul hb.2 hb.2
    refine spec_bind (cross_block_spec C q1 hy m each u s1 q2 (e2 ▸ q3) hb.2 (by omega) he) fun ⟨y1, u1, s2⟩ ⟨p1, p2, p3⟩ =>
      spec_bind (mul_is m b rfl (by omega)) fun a ea => spec_bind (add_is m 1#usize rfl (by simp; omega)) fun m' em =>
      spec_bind (mul_is m' b (n := m.val * b.val + b.val) (by rw [em]; simp [add_mul]) (by omega)) fun z ez => ?_
    have := q4.1
    dsimp only at q4 this
    step as ⟨part, back', k1, k2, k3⟩
    obtain ⟨s3, back1, g1, g2, g3⟩ := lend_vec (back s2)
    simp only [g1, bind_tc_ok, Std.uncurry_apply_pair]
    have A := q4.slice (a := a.val) (b := z.val) (by omega) (by omega)
    rw [← k1, show z.val - a.val = b.val by omega] at A
    refine spec_bind (add_totals_spec C part s3 A ((g2.trans (e3 s2)).symm ▸ p3)) fun ⟨r, s4⟩ ⟨v1, v2⟩ =>
      (spec_ok _).2 ⟨_, rfl, p1, p2, (g3 s4).symm ▸ v2, ?_⟩
    dsimp only
    rw [k3, Slice.setSlice!_val]
    refine q4.setSlice (k := b.val) (a := a.val) (v1.congr fun i hi => ?_) (by omega) fun j _ hj => ?_
    swap
    · rw [add_mul, one_mul]; exact congrArg _ (if_congr (by omega) rfl rfl)
    rw [if_neg (by omega), add_zero, if_pos (by rw [add_mul, one_mul]; omega), ea, block_div _ hi, block_mod _ hi]
    simp only [crossing, Finset.sum_apply, pairing]
    rw [sum_comm]
    exact congrArg _ (sum_congr rfl fun r _ => by split <;> simp)
  · rintro it it' ⟨y, c, u, v⟩ nx ⟨q1, -, -, q⟩
    simp only [check.side.Side.cross_whole_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q1, q.congr fun k hk => by rw [if_pos hk, ee]⟩

end Refine.LargeEngine.Sides
