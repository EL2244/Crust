import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hybrids.Defs
-- A copy of `Rime.Proof.Lemmas.Gaussian.HintDefs`, cut to what is used here, with no constant changed.
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hybrids (DG wP)
open Rime.Lemmas.Ring

section matrixGauss
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def rhoM (S : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := Real.exp (-(x ⬝ᵥ (S⁻¹ *ᵥ x)) / 2)
noncomputable def pdfM (S : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  rhoM S x / (√(2 * Real.pi) ^ Fintype.card ι * √S.det)
end matrixGauss

end Rime.Lemmas.GaussianHints
