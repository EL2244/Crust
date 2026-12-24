import MoulinTracked.Proof.Gradient.E

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Chaos.Ph2Hol

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.XiG Moulin.Proof.Renyi.Ad.XiP

lemma xiSqGT_lin (n k : ℕ) (β vb2 gb gam ψ1 ch la lam2 nk2 t : ℝ) :
    xiSqGT n k β vb2 gb gam ψ1 ch la lam2 (k * nk2) nk2 t =
      nk2 * xiSqGT n k β vb2 gb gam ψ1 ch la lam2 k 1 t := by
  unfold xiSqGT; ring

end MoulinTracked.Proof.Chaos.Ph2Hol
