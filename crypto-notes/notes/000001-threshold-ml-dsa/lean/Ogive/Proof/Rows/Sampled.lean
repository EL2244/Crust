import Ogive.Proof.Plan.Fit
import Rime.Proof.Bound.NumPlain
/-! # What the samplers cost -/
noncomputable section
namespace Ogive.Ints
open Real
open Rime.Constants (vector)

theorem two_rpow_le {x : ℝ} {n : ℕ} (h : x ≤ -n) : (2 : ℝ) ^ x ≤ 1 / 2 ^ n := by
  rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two h
theorem unit_le : 0 < unit ∧ unit ≤ 0.7424 / 2 ^ 92 := by
  refine ⟨by unfold unit; positivity, ?_⟩
  have a : (2 : ℝ) ^ (-0.43 : ℝ) ≤ 0.7424 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 100 ≠ 0 by norm_num), ← rpow_natCast, ← rpow_mul (by norm_num),
      show (-0.43 : ℝ) * (100 : ℕ) = -(43 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    norm_num
  rw [unit, show (-92.43 : ℝ) = -0.43 - (92 : ℕ) by norm_num, rpow_sub two_pos, rpow_natCast]
  gcongr
theorem vector_mem : 2816 * unit ≤ vector ∧ vector ≤ 2816 * unit + 1 / 2 ^ 118 := by
  have := two_rpow_le (x := -118.1) (n := 118) (by norm_num)
  have p : (0 : ℝ) ≤ 2 ^ (-118.1 : ℝ) := by positivity
  unfold vector unit; constructor <;> linarith
theorem nonceError_le (ρ : Row) : 0 ≤ ρ.nonceError ∧ ρ.nonceError ≤ 19151 * unit ∧ (ρ.L = 0 ∨ ρ.L = 32 → ρ.nonceError ≤ vector) := by
  obtain ⟨u0, u1⟩ := unit_le; obtain ⟨v0, v1⟩ := vector_mem
  have s : (1 : ℝ) / 2 ^ 118 ≤ unit := by
    rw [unit, one_div, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  unfold Row.nonceError
  change _ ≤ ite _ _ (_ * unit) ∧ ite _ _ (_ * unit) ≤ _ ∧ (_ → ite _ _ (_ * unit) ≤ _)
  split_ifs <;> refine ⟨by linarith, by linarith, fun _ => by first | omega | linarith⟩
theorem three_grids : ∀ r ∈ Three.rows, r.ρ.L = 0 ∨ r.ρ.L = 32 := by decide +kernel
theorem mem_rows {r} (h : r ∈ Three.rows) : r.ρ ∈ rows := List.mem_append_left _ (List.mem_map_of_mem h)
theorem count_mem (ρ : Row) : 0 ≤ ρ.errors.count ∧ ρ.errors.count ≤ 8 * unit + 6 / 2 ^ 92 := by
  have := unit_le.1
  change 0 ≤ 8 * unit + _ + _ + _ ∧ 8 * unit + _ + _ + _ ≤ _
  constructor
  · positivity
  · norm_num; linarith
theorem loss_mem {r} (h : r ∈ Three.rows) {Γ : Setting} (q : Γ.Qa ≤ 2 ^ 70) :
    0 ≤ Three.Λs Γ r.ρ.errors ∧ Three.Λs Γ r.ρ.errors ≤ 0.00151 ∧ 0 ≤ Three.maskLoss Γ ∧ Three.maskLoss Γ ≤ 0.000115 := by
  have q' : (Γ.Qa : ℝ) ≤ 2 ^ 70 := by exact_mod_cast q
  obtain ⟨u0, u1⟩ := unit_le; obtain ⟨v0, v1⟩ := vector_mem; obtain ⟨c0, c1⟩ := count_mem r.ρ
  obtain ⟨n0, -, n1⟩ := nonceError_le r.ρ
  have n1 := n1 (three_grids r h)
  have s : r.ρ.nonceError + r.ρ.errors.count ≤ 2103 / 2 ^ 92 := by norm_num at *; linarith
  have m := mul_le_mul (mul_le_mul_of_nonneg_left q' (show (0 : ℝ) ≤ 3 by norm_num)) s (add_nonneg n0 c0) (by positivity)
  change 0 ≤ vector + 3 * Γ.Qa * (r.ρ.nonceError + r.ρ.errors.count) ∧ vector + 3 * Γ.Qa * (r.ρ.nonceError + r.ρ.errors.count) ≤ _ ∧ _
  refine ⟨add_nonneg (by linarith) (mul_nonneg (by positivity) (add_nonneg n0 c0)), by norm_num at *; linarith, ?_, ?_⟩ <;> unfold Three.maskLoss
  · positivity
  · rw [div_le_iff₀ (by positivity)]; linarith
theorem toSampled : ToSampled := by
  rintro scored drawn r h Γ ⟨e, e'⟩
  refine ⟨⟨?_, ?_, ?_⟩, fun q => ?_⟩
  · rw [e, e']; exact drawn _ (mem_rows h)
  · rw [e, e']; exact scored r h
  · obtain ⟨u0, u1⟩ := unit_le; obtain ⟨v0, v1⟩ := vector_mem; obtain ⟨c0, c1⟩ := count_mem r.ρ
    have n1 := (nonceError_le r.ρ).2.2 (three_grids r h)
    change r.ρ.nonceError + _ ≤ _
    norm_num at *; linarith
  · obtain ⟨-, a, -, b⟩ := loss_mem h q
    constructor <;> linarith
end Ogive.Ints
