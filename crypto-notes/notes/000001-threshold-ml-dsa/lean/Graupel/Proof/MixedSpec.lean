import Graupel.Statement.Reductions.Commitments
import Quantum.Statement.Rules
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Mixed
open Common Quantum
open Common (Gains)

def collide (c δ N γ : ℝ) : ℝ := (6.5 * √(δ * c * (c + N) * γ) + 1.75 * √(N * (c + N) * γ)) ^ 2
def CollideMixed : Prop := ∀ α, Each α fun o p j q d h => ∀ (k n : ℕ) (γ : ℝ), 0 ≤ γ → let i := max (2 * j * k - 1) 0
  Collide.Resists o p k n γ (collide (i * q) (i * d) (n + k * h) γ)
def factor (c δ N M : ℝ) : ℝ := 18 * √(δ * c * (c + N) / M) + 7 * √(N * (c + N) / M)
def FactorMixed : Prop := Each Bool fun o p j q d h => ∀ k n M : ℕ, 0 < M →
  SmallRange.Resists o p k n M (factor (2 * j * k * q) (2 * j * k * d) (n + k * h) M) 0
def mixed (q d h : ℕ) : Gains :=
  { Gains.quantum q d h with collide := fun k n γ => let i : ℝ := max (2 * k - 1) 0; collide (i * q) (i * d) (n + k * h) γ }
def part (q d h k n : ℕ) : ℝ := factor (2 * k * q) (2 * k * d) (n + k * h) (2 ^ 512)
def Meets : Prop := ∀ (I Q α : Type) (R : Q → Type) o (A : Attacker I Q R α) q d h, A.Caps o 1 q d h →
  (mixed q d h).Bounds o A.shadow ∧ Commit.Parts o A.shadow (part q d h) fun _ _ => 0
end Graupel.Proof.Mixed
