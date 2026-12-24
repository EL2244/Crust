import Whiteout.Statement.Simulator.Gauss
/-! # The entries of the product of a matrix and a vector -/

open MeasureTheory ProbabilityTheory Matrix
namespace AdaptiveHints.Proof

@[simp] lemma mv_ofLp {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : E ι) : (mv M x).ofLp = M *ᵥ x.ofLp := rfl

end AdaptiveHints.Proof
