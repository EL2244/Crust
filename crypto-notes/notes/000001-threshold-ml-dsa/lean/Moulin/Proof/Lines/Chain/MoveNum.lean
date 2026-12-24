import Moulin.Proof.Lines.Chain.Spec
open Moulin.Sampler
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Move
open Shared.Games

def lam (a : ℝ) : ℝ := a * (a - 1) / (2 * sW ^ 2)
def ex (a : ℝ) : ℝ := 1 - 2 * lam a * (5461.25 * 250040)
def Psi (a : ℝ) : ℝ := ex a ^ (-1 / 2 : ℝ) * Real.exp (lam a * (320 * 250040) / ex a)
theorem psibar_eq (a : ℝ) : psibar a = Real.exp (lam a * 250040) * (Psi a ^ 21 + 1 / 2 ^ 100) := rfl
theorem weights13 : weights 13 0 = [1, 6, 41, 281, 1926, 13201, 90481, 620166, 4250681, 29134601, 199691526,
    1368706081, 9381251041] := by decide +kernel
theorem sW_sq : sW ^ 2 = 13.2 ^ 2 * 89921971422221299353 := by
  have e : ((weights 13 0).map fun k : ℕ => (k : ℝ) ^ 2).sum = 89921971422221299353 := by rw [weights13]; norm_num
  rw [sW, spread, e, mul_pow, Real.sq_sqrt (by norm_num)]
theorem sW_pos : 0 < sW := by
  rw [sW, spread]; exact mul_pos (by norm_num) (Real.sqrt_pos.2 (by rw [weights13]; norm_num))
variable {a : ℝ}
theorem lam_pos (ha : 1 < a) : 0 < lam a := by
  unfold lam; have := sW_pos; have : 0 < a * (a - 1) := mul_pos (by linarith) (by linarith); positivity
theorem lam_le (ha : 1 < a) (hb : a ≤ 2 ^ 16) : lam a ≤ 1371 / 10 ^ 16 := by
  unfold lam; rw [sW_sq, div_le_div_iff₀ (by norm_num) (by norm_num)]
  have : a * (a - 1) ≤ 2 ^ 16 * (2 ^ 16 - 1) := mul_le_mul hb (by linarith) (by linarith) (by norm_num)
  nlinarith
theorem lam_rows (ha : 1 < a) (hb : a ≤ 2 ^ 16) : lam a * (21 * 16384 * 1280 * 250040) ≤ 16 := by
  nlinarith [lam_le ha hb]
theorem ex_pos (ha : 1 < a) (hb : a ≤ 2 ^ 16) : 999 / 1000 ≤ ex a ∧ ex a ≤ 1 := by
  have := lam_le ha hb; have := lam_pos ha; unfold ex; constructor <;> nlinarith
theorem one_le_Psi (ha : 1 < a) (hb : a ≤ 2 ^ 16) : 1 ≤ Psi a := by
  obtain ⟨e0, e1⟩ := ex_pos ha hb
  have l := lam_pos ha
  unfold Psi
  refine one_le_mul_of_one_le_of_one_le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) e1 (by norm_num)) ?_
  exact Real.one_le_exp (div_nonneg (by positivity) (by linarith))
theorem exp_le_psibar (ha : 1 < a) (hb : a ≤ 2 ^ 16) {c : ℝ} (hc : c ≤ 250040) : Real.exp (lam a * c) ≤ psibar a := by
  rw [psibar_eq]
  have p : 1 ≤ Psi a ^ 21 := one_le_pow₀ (one_le_Psi ha hb)
  calc Real.exp (lam a * c) ≤ Real.exp (lam a * 250040) * 1 := by
        rw [mul_one]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hc (lam_pos ha).le)
    _ ≤ _ := by
        have : (0 : ℝ) ≤ 1 / 2 ^ 100 := by norm_num
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
theorem one_le_psibar (ha : 1 < a) (hb : a ≤ 2 ^ 16) : 1 ≤ psibar a := by
  simpa using exp_le_psibar ha hb (c := 0) (by norm_num)
end Moulin.Proof.Lines.Chain.Move
