import Moulin.Proof.Lines.Chain.Plan
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal
open Moulin.Sampler (weights spread w)

structure Fit (d : ℕ × ℕ) (lift : ℕ) (floor : ℝ) : Prop where
  floor_pos : 0 < floor
  gain_pos : 0 < gain lift
  room : floor ^ 2 + gain lift ^ 2 ≤ width d ^ 2
  chain : 1 ≤ d.1 ∧ d.2 ≤ w (d.1 + 1)
  short : (weights d.1 d.2).length ≤ 21
def squares (d : ℕ × ℕ) : ℕ := ((weights d.1 d.2).map (· ^ 2)).sum
theorem width_sq (d : ℕ × ℕ) : width d ^ 2 = 13.2 ^ 2 * squares d / (Moulin.P : ℝ) ^ 2 := by
  have e : ((weights d.1 d.2).map fun k : ℕ => (k : ℝ) ^ 2).sum = squares d := by
    rw [squares, Nat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun k _ => by simp)
  rw [width, spread, div_pow, mul_pow, e, Real.sq_sqrt (Nat.cast_nonneg _)]
theorem width_nonneg (d : ℕ × ℕ) : 0 ≤ width d := by unfold width spread; positivity
theorem fit_of {v s : ℕ} (hv : Kit.src.variance = v) (hs : Kit.src.split = s) {d : ℕ × ℕ} {lift floor : ℕ} (h : 0 < floor ∧
    0 < lift ∧ 4000 * s * (floor * Moulin.P) ^ 2 + 4000 * v * (q * lift) ^ 2 ≤ s * 160 * 66 ^ 2 * squares d ∧
    (1 ≤ d.1 ∧ d.2 ≤ w (d.1 + 1)) ∧ (weights d.1 d.2).length ≤ 21) : Fit d lift floor := by
  obtain ⟨a, b, c, e, f⟩ := h
  have P : (0 : ℝ) < Moulin.P := by norm_num
  have s0 : (0 : ℝ) < s := by rw [← hs]; exact Kit.split_pos
  have v0 : (0 : ℝ) < v := by rw [← hv]; exact Kit.var_pos
  refine ⟨by positivity, by unfold gain; rw [hv, hs]; positivity, ?_, e, f⟩
  have c' : (4000 : ℝ) * s * (floor * Moulin.P) ^ 2 + 4000 * v * (q * lift) ^ 2 ≤ s * 160 * 66 ^ 2 * squares d := by exact_mod_cast c
  rw [width_sq, gain, hv, hs, mul_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity), add_mul, div_pow, mul_right_comm,
    div_mul_cancel₀ _ (by positivity), ← mul_pow, show (13.2 : ℝ) ^ 2 = 160 * 66 ^ 2 / 4000 by norm_num]
  generalize ((floor : ℝ) * Moulin.P) ^ 2 = X at c' ⊢
  generalize ((q : ℝ) * lift) ^ 2 = Y at c' ⊢
  have : X + Y * (v / s) = (4000 * s * X + 4000 * v * Y) / (4000 * s) := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith
theorem gain_pos {lift : ℕ} (h : 0 < lift) : 0 < gain lift := by
  have := Kit.var_pos; have := Kit.split_pos; unfold gain; positivity
theorem fits (h : Fits) (cls : Class) : Fit cls.row.d1 cls.row.lift1 (floors cls).1 ∧ Fit cls.row.d2 cls.row.lift2 (floors cls).2 :=
  let ⟨⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩⟩ := h cls
  ⟨⟨a1, gain_pos (Class.lift_pos cls).1, b1, ⟨c1, d1.1⟩, d1.2⟩, ⟨a2, gain_pos (Class.lift_pos cls).2, b2, ⟨c2, d2.1⟩, d2.2⟩⟩
variable {d : ℕ × ℕ} {lift : ℕ} {floor : ℝ} (h : Fit d lift floor)
include h
theorem Fit.split : width d ^ 2 = gain lift ^ 2 + rest d lift ^ 2 := by
  rw [rest, Real.sq_sqrt (by nlinarith [h.room, sq_nonneg floor])]; ring
theorem Fit.le_rest : floor ≤ rest d lift := Real.le_sqrt_of_sq_le (by linarith [h.room])
theorem Fit.le_width : floor ≤ width d :=
  (pow_le_pow_iff_left₀ h.floor_pos.le (width_nonneg d) two_ne_zero).1 (by nlinarith [h.room, sq_nonneg (gain lift)])
theorem Fit.rest_pos : 0 < rest d lift := h.floor_pos.trans_le h.le_rest
theorem Fit.width_pos : 0 < width d := h.floor_pos.trans_le h.le_width
end Moulin.Proof.Lines.Chain.Dither
