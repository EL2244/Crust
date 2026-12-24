import Mathlib

open MeasureTheory ProbabilityTheory Matrix

namespace Rime.Lemmas.Hints

abbrev E (ι : Type) := EuclideanSpace ℝ ι

noncomputable abbrev N {ι : Type} [Fintype ι] [DecidableEq ι] (μ : E ι) (S : Matrix ι ι ℝ) :
    Measure (E ι) := multivariateGaussian μ S

noncomputable def mv {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) : E ι →L[ℝ] E κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

@[simp] lemma mv_ofLp {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : E ι) : (mv M x).ofLp = M *ᵥ x.ofLp := rfl

lemma mv_apply {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : E ι) (i : κ) : mv M x i = ∑ j, M i j * x j := rfl

def MeasM {H ι κ : Type} [MeasurableSpace H] (S : H → Matrix ι κ ℝ) : Prop :=
  ∀ i j, Measurable fun h => S h i j

end Rime.Lemmas.Hints
