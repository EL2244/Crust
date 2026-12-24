import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hybrids.Defs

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
noncomputable def DM (S : Matrix ι ι ℝ) (m : ι → ℝ) : PMF (ι → ℤ) :=
  wP fun z => ENNReal.ofReal (rhoM S fun i => z i - m i)
end matrixGauss

section flood
variable {ι V G : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G]
  [MeasurableSpace G] [MeasurableSingletonClass G]

noncomputable def smOf (ss a : ι → ℝ) : ι → ℝ := fun i => √(ss i ^ 2 - a i ^ 2)
end flood

end Rime.Lemmas.GaussianHints
