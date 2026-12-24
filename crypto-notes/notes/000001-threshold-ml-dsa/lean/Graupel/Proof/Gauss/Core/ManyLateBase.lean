import Common.Dist
import Common.Tools.Prog
import Shared.Gauss.Lemmas.GadgetFreshGraupel
noncomputable section
namespace Graupel.Proof.Hops.Core.Late
open Classical Function Common
open scoped ENNReal
variable {Q α β γ σ τ M : Type} {n h : ℕ}
theorem mean_each_swap (p : Fin h → Fin n → PMF α) (G : (Fin h → Fin n → α) → ℝ≥0∞) :
    mean (each h fun i => each n (p i)) G = mean (each n fun k => each h (p · k)) fun v => G fun i k => v k i := by
  unfold mean
  rw [← (Equiv.piComm fun (_ : Fin n) (_ : Fin h) => α).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [each_apply, Equiv.piComm_apply, Function.swap]
  rw [Finset.prod_comm]; rfl
end Graupel.Proof.Hops.Core.Late
