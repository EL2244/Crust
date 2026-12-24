import Common.Tools.Prog
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Function Common
open scoped ENNReal
theorem order_one : (1 : ℝ) < 16384 := by norm_num
theorem exp_order {x y : ℝ} (h : x ≤ 16383 * y) (hy : 0 ≤ y) : Real.exp (x / 16384) ≤ Real.exp y :=
  Real.exp_le_exp.2 (by rw [div_le_iff₀ (by norm_num)]; linarith)
end Rime.Mldsa87.MaskedForm.Core
