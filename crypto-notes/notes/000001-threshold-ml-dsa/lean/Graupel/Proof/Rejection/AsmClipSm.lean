import Graupel.Proof.Rejection.AsmClipPair
import Graupel.Proof.Rejection.BlockIdealA
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Clip

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sq_smul (k : ℝ) (u : ι → ℝ) : normSq (k • u) = k ^ 2 * normSq u := by
  unfold normSq; rw [mul_sum]; exact sum_congr rfl fun a _ => by simp [mul_pow]

lemma sm_wl {ρ : ℝ} (h1 : ρ ^ 2 < 1) (u x : ι → ℝ) :
    sm ρ (wl u) x = Real.exp (-(x ⬝ᵥ u) - ρ ^ 2 * normSq u / 2) := by
  unfold sm
  rw [integral_wl_shift, Real.sq_sqrt (by linarith)]
  congr 1; ring

end Mldsa.LawG.Clip
