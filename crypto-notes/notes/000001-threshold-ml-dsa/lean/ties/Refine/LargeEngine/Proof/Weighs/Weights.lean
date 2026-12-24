import Refine.LargeEngine.Proof.Weighs.Loops
import Refine.LargeEngine.Proof.Points.Weights
/-! # Weights over all holders, and readers -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring} {t : Terms}

/-- A loop that multiplies by f l in each turn l but j. -/
theorem erase_loop (f : ℕ → Pt ρ) (j : ℕ) (body : Span × Element → Result (ControlFlow (Span × Element) Element)) (n : Usize) (a : Element)
    (y : Pt ρ) (h0 : IsElem ρ a y)
    (hs : ∀ (l : Usize) it it' x g, l.val < n.val → nextOf it = ok (some l, it') → IsElem ρ x g →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ IsElem ρ x' (if l.val = j then g else g * f l.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, a) ⦃ r => IsElem ρ r (y * ∏ l ∈ (range n.val).erase j, f l) ⦄ := by
  refine index_loop body (fun k x => IsElem ρ x (y * ∏ l ∈ (range k).erase j, f l)) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
  · intro i it it' x hi nx p
    refine spec_mono (hs i it it' x _ hi nx p) ?_
    rintro _ ⟨x', rfl, h⟩
    exact ⟨_, rfl, by rw [Points.prod_erase_succ]; split <;> simp_all [mul_assoc]⟩
  · intro it it' x nx p
    exact spec_mono (hd it it' x nx) fun _ e => ⟨x, e, p⟩
theorem getD_map_range {α : Type} (f : ℕ → α) {n i : ℕ} (h : i < n) (z : α) : ((List.range n).map f).getD i z = f i := by
  simp [List.getD_eq_getElem?_getD, h]
theorem weight_points (x : Pt ρ) {j : ℕ} (hj : j < t.n.val) : weightAt (pointsOf t ρ) x j =
    Ring.inverse (∏ l ∈ (range t.n.val).erase j, (pointAt t ρ j - pointAt t ρ l)) * ∏ l ∈ (range t.n.val).erase j, (x - pointAt t ρ l) := by
  rw [weightAt, inverse_product, ← prod_mul_distrib, pointsOf, List.length_map, List.length_range]
  exact prod_congr rfl fun l hl => by rw [getD_map_range _ hj, getD_map_range _ (mem_range.1 (mem_of_mem_erase hl)), mul_comm]

variable [L : Laws B ρ] (v : Valid t)
include v
theorem points_spec : supply.all_weights_loop0 B ⟨0#usize, t.n⟩ t.n t.f t.slots t.base t.numbers (alloc.vec.Vec.new _) ⦃ r =>
    AreElems ρ r.val (pointsOf t ρ) ⦄ := by
  have := n_le v
  unfold supply.all_weights_loop0
  refine map_loop _ _ _ _ _ [] .nil (by simp; omega) (fun c it it' x hc nx hx => ?_) fun it it' x nx => ?_
  all_goals simp only [supply.all_weights_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  exacts [spec_bind (Terms.point_spec B t c (number_lt v hc)) fun a ha => pushed hx ha, (spec_ok _).2 rfl]
variable (ne : ρ ≠ .Huge)
include ne
theorem weights_spec (j : Usize) (hj : j.val < t.n.val) : supply.weights B t j ⦃ r => AreElems ρ r.val (weightsOf t ρ j.val) ⦄ := by
  have := slot_lt v
  unfold supply.weights
  refine spec_bind (points.constant_spec 1#u64 1 (scalar_one ρ)) fun a ha => ?_
  refine spec_bind (Pₘ := fun r => IsElem ρ r (((1 : ℤ) : Pt ρ) * ∏ l ∈ (range t.n.val).erase j.val, (pointAt t ρ j.val - pointAt t ρ l))) ?_
    fun b hb => spec_bind (points.inverse_spec B ne _ _ hb) fun c hc => ?_
  · unfold supply.weights_loop0
    refine erase_loop _ _ _ _ _ _ ha (fun l it it' x g hl nx hx => ?_) fun it it' x nx => ?_
    all_goals simp only [supply.weights_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    · split
      · rename_i e
        exact spec_bind (Terms.point_spec B t j (number_lt v hj)) fun _ h1 => spec_bind (Terms.point_spec B t l (number_lt v hl)) fun _ h2 =>
          spec_bind (points.sub_spec B ne _ _ _ _ h1 h2) fun _ h => spec_bind (points.mul_spec B ne _ _ _ _ hx h) fun _ h =>
            (spec_ok _).2 ⟨_, rfl, by rwa [if_neg ((bne_val _ _).1 e)]⟩
      · rename_i e
        exact (spec_ok _).2 ⟨_, rfl, by rwa [if_pos (not_not.1 (mt (bne_val l j).2 e))]⟩
    · exact (spec_ok _).2 rfl
  rw [Int.cast_one, one_mul] at hc
  unfold supply.weights_loop1
  rw [weightsOf, slotsAt, List.map_map]
  refine map_loop _ _ _ _ _ [] .nil (by simp; omega) (fun s it it' x hs nx hx => ?_) fun it it' x nx => ?_
  all_goals simp only [supply.weights_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  · refine spec_bind ?_ fun _ h => pushed hx h
    rw [Function.comp_apply, weight_points _ hj]
    unfold supply.weights_loop1_loop0
    refine erase_loop _ _ _ _ _ _ hc (fun l it it' x g hl nx hx => ?_) fun it it' x nx => ?_
    all_goals simp only [supply.weights_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    · split
      · rename_i e
        exact spec_bind (Terms.slot_spec B t s (by omega)) fun _ h1 => spec_bind (Terms.point_spec B t l (number_lt v hl)) fun _ h2 =>
          spec_bind (points.sub_spec B ne _ _ _ _ h1 h2) fun _ h => spec_bind (points.mul_spec B ne _ _ _ _ hx h) fun _ h =>
            (spec_ok _).2 ⟨_, rfl, by rwa [if_neg ((bne_val _ _).1 e)]⟩
      · rename_i e
        exact (spec_ok _).2 ⟨_, rfl, by rwa [if_pos (not_not.1 (mt (bne_val l j).2 e))]⟩
    · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 rfl
theorem all_weights_spec : supply.all_weights B t ⦃ r => AreElems ρ r.val (allWeights t ρ) ⦄ := by
  have := slot_lt v
  have := n_le v
  unfold supply.all_weights
  refine spec_bind (points_spec v) fun a ha => spec_bind (Pₘ := fun r => AreElems ρ r.val (slotsAt ρ t.slots.val)) ?_ fun b hb =>
    points.lagrange_spec B ne _ _ _ _ (by simpa using ha) (by simpa using hb) (by simp [pointsOf]; omega) (by simp [slotsAt]; omega)
  unfold supply.all_weights_loop1
  refine map_loop _ _ _ _ _ [] .nil (by simp; omega) (fun c it it' x hc nx hx => ?_) fun it it' x nx => ?_
  all_goals simp only [supply.all_weights_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  exacts [spec_bind (Terms.slot_spec B t c (by omega)) fun a ha => pushed hx ha, (spec_ok _).2 rfl]

omit v
theorem reader_row {m : base.Matrix} {M : Mat} (hm : IsMat ρ m M) (high : m.high.val = []) {w n r : Usize} (hw : w.val = coords ρ)
    (hn : n.val = lanes ρ) {rows : ℕ} (hr : r.val < rows) (cap : rows < 2 ^ 16) (room : (r.val / lanes ρ + 1) * coords ρ ≤ M.rows)
    {row : Element} {f} (hf : IsRow ρ row.val f) {x : alloc.vec.Vec U64} {g} (hx : Cells ρ (rows * M.cols) x.val g) :
    supply.reader_loop0_loop0 B ⟨0#usize, w⟩ w n m.cols m.at x r row ⦃ y => Cells ρ (rows * M.cols) y.val
      (g + ∑ c ∈ range (coords ρ), ∑ k ∈ range M.cols, Pi.single (r.val * M.cols + k) (f c * M.val (r.val / lanes ρ * coords ρ + c) k)) ⦄ := by
  have := coords_le ρ
  have := lanes_le ρ
  have caps := hm.caps
  have small := hm.small
  have big := @usize_big
  have : rows * M.cols < 2 ^ 32 - 1 := (Nat.mul_le_mul (Nat.le_pred_of_lt cap) (Nat.le_pred_of_lt caps.2)).trans_lt (by decide +kernel)
  unfold supply.reader_loop0_loop0
  rw [← hw]
  refine add_loop (fun y : alloc.vec.Vec U64 => Cells ρ (rows * M.cols) y.val) _ _ _ _ _ hx (fun c it it' x g hc nx hx => ?_)
    fun it it' x nx => ?_
  all_goals simp only [supply.reader_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  swap; · exact (spec_ok _).2 rfl
  refine spec_bind ?_ fun _ h => (spec_ok _).2 ⟨_, rfl, h⟩
  unfold supply.reader_loop0_loop0_loop0
  rw [← hm.cols]
  refine add_loop (fun y : alloc.vec.Vec U64 => Cells ρ (rows * m.cols.val) y.val) _ _ _ _ _ (hm.cols ▸ hx) (fun k it it' x g hk nx hx => ?_)
    fun it it' x nx => ?_
  all_goals simp only [supply.reader_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  swap; · exact (spec_ok _).2 rfl
  have ec := hm.cols
  rw [ec] at hx hk ⊢
  have l1 := index_lt hr hk
  have hc' : r.val / lanes ρ * coords ρ + c.val < M.rows := by rw [Nat.succ_mul] at room; omega
  have l2 := index_lt hc' hk
  refine spec_bind (Usize.mul_spec (by rw [ec]; omega)) fun i1 e1 => spec_bind (Usize.add_spec (by rw [e1, ec]; omega)) fun p ep => ?_
  rw [e1, ec] at ep
  simp only [vget x p (by rw [hx.1]; omega), vmut x p (by rw [hx.1]; omega), aget row c (show _ < 8 by omega), bind_tc_ok,
    Std.uncurry_apply_pair]
  refine spec_bind (Usize.div_spec _ (by omega)) fun i4 e4 => spec_bind (Usize.mul_spec (by rw [e4, hn, hw]; omega)) fun i5 e5 => ?_
  rw [e4, hn, hw] at e5
  refine spec_bind (Usize.add_spec (by omega)) fun i6 e6 => spec_bind (Usize.mul_spec (by rw [e6, e5, ec]; omega)) fun i7 e7 => ?_
  rw [e6, e5, ec] at e7
  refine spec_bind (Usize.add_spec (by omega)) fun i8 e8 => ?_
  rw [e7] at e8
  simp only [vget m.at i8 (by rw [hm.length]; omega), bind_tc_ok]
  refine spec_bind (L.mul ne _ _ _ _ (row_eight.1 hf _ (by omega)) (e8 ▸ hm.entry (fun _ => high) hc' hk)) fun _ h =>
    spec_bind (L.add ne _ _ _ _ (hx.at (by omega)) h) fun _ h => (spec_ok _).2 ⟨_, rfl, ?_⟩
  rw [alloc.vec.Vec.set_val_eq, hw, ← ep]
  exact hx.add (by omega) h
include v
theorem reader_spec (a : Slice Element) (y : List (Pt ρ)) (k : ℕ) (ha : AreElems ρ a.val y) (hy : y.length = t.slots.val * k) (h1 : 1 ≤ k)
    (hk : k ≤ 256) : supply.reader B t a ⦃ r => IsMat ρ r (reader t ρ y) ∧ r.high.val = [] ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  obtain ⟨n, en, hn⟩ := lanes_ok ρ
  have := coords_le ρ
  have := lanes_le ρ
  have := slot_lt v
  have := v.slots.1
  have big := @usize_big
  have ek : y.length / t.slots.val = k := by rw [hy, Nat.mul_div_cancel_left _ (by omega)]
  have es : y.length / k = t.slots.val := by rw [hy, Nat.mul_div_cancel _ (by omega)]
  have b1 : t.slots.val * lanes ρ ≤ 256 * 4 := Nat.mul_le_mul (by omega) (by omega)
  unfold supply.reader
  simp only [L.ring, ew, en, bind_tc_ok]
  refine spec_bind (Usize.div_spec _ (by omega)) fun i1 e1 => ?_
  rw [Slice.len_val, Slice.length, elems_length ha, ek] at e1
  refine spec_bind (points.expand_spec B ne a i1 y ha (by omega) (by omega) (by rw [e1, hy]; simp) (by rw [e1]; omega)) fun all ⟨hm, high⟩ =>
    spec_bind (Usize.mul_spec (by rw [hn]; omega)) fun i2 e2 => ?_
  rw [hn] at e2
  rw [e1] at hm
  refine spec_bind (Matrix.new_spec i2 all.cols (by omega) (hm.cols ▸ hm.caps.2)) fun out ⟨ho, oh⟩ => ?_
  have ho := ho ρ
  rw [e2, hm.cols] at ho
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec U64 => Cells ρ (t.slots.val * lanes ρ * (expand ρ y k).cols) x.val (0 + ∑ r ∈ range out.rows.val,
    ∑ c ∈ range (coords ρ), ∑ j ∈ range (expand ρ y k).cols, Pi.single (r * (expand ρ y k).cols + j)
      (laneOut ρ (r % lanes ρ) c * (expand ρ y k).val (r / lanes ρ * coords ρ + c) j))) ?_ fun x hx => (spec_ok _).2 ⟨?_, oh⟩
  · unfold supply.reader_loop0
    refine add_loop (fun y : alloc.vec.Vec U64 => Cells ρ _ y.val) _ _ _ _ _ (cells_of_zero ho oh) (fun r it it' x g hr nx hx => ?_)
      fun it it' x nx => ?_
    all_goals simp only [supply.reader_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    swap; · exact (spec_ok _).2 rfl
    rw [ho.rows, matZero_rows] at hr
    refine spec_bind (Usize.rem_spec _ (by omega)) fun i e => ?_
    rw [hn] at e
    refine spec_bind (points.lane_out_spec B ne i (e ▸ (Nat.mod_lt _ (by omega)).trans_le (by omega))) fun row hf =>
      spec_bind (reader_row ne hm high hw hn hr (by omega) ?_ hf hx) fun _ h => (spec_ok _).2 ⟨_, rfl, e ▸ h⟩
    rw [expand_rows, es]
    exact Nat.mul_le_mul_right _ (Nat.div_lt_of_lt_mul (mul_comm (lanes ρ) _ ▸ hr))
  · rw [reader, ek]
    refine hx.mat (m := { out with «at» := x }) ho.rows ho.cols ho.caps oh fun r hr c hc => congrArg _ ?_
    dsimp only at hr hc ⊢
    simp only [zero_add, Finset.sum_apply, ho.rows, matZero_rows]
    rw [sum_eq_single r (fun r' _ e => sum_eq_zero fun d _ => sum_eq_zero fun j hj => by rw [single_at hc (mem_range.1 hj), if_neg (by omega)])
      fun e => absurd (mem_range.2 hr) e]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_eq_single c (fun j hj e => by rw [single_at hc (mem_range.1 hj), if_neg (by omega)]) fun e => absurd (mem_range.2 hc) e,
      Pi.single_eq_same]

end Refine.LargeEngine.Proof.Frames
