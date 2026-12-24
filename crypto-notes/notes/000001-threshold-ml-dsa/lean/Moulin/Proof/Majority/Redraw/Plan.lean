import Common.Dist
import Common.Laws
import Common.Regularity.Proof.Ring
import Moulin.Proof.Circuit.Base1
open Common
noncomputable section
namespace MoulinMajority.Check
open Classical Finset
open scoped ENNReal

def Balance : Prop := ∀ (Ω U : Type) (μ : PMF Ω) (π : PMF U) (K : Ω → Prop) (C : Ω → U → Prop) (Ψ : Ω × U → Ω × U)
  (φ : Ω → ℝ≥0∞) (ψ : Ω → U → ℝ≥0∞), (∀ ω, K ω → ∃ u, C ω u ∧ u ∈ π.support) →
  (∀ ω u, K ω → C ω u → let p := Ψ (ω, u)
    K p.1 ∧ C p.1 p.2 ∧ C p.1 = C ω ∧ μ p.1 * π p.2 = μ ω * π u ∧ φ ω ≤ ψ p.1 p.2 ∧ Ψ p = (ω, u)) →
  ∑' ω, μ ω * (if K ω then φ ω else 0) ≤ ∑' ω, μ ω * if K ω then mean (given π (C ω)) (ψ ω) else 0

end MoulinMajority.Check
