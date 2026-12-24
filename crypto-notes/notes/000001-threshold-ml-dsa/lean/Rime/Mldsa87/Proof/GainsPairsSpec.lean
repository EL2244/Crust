import Rime.Mldsa87.Proof.GainsLooksSpec
noncomputable section
open Common
namespace Quantum
def CollidePairs : Prop := ∀ α, Each α fun o p j q d h => ∀ (k n : ℕ) (γ : ℝ), 0 ≤ γ → let N := n + k * h; let J := 2 * j * k
  Collide.Resists o p k n γ ((14 * J * √((J * q + N) * d * q) + 4 * √(J * q * N) + 2 * N) ^ 2 * γ)
end Quantum
namespace Rime
def paired (q d h : ℕ) : Gains := { looks q d h with
  collide k n μ := let N : ℝ := n + k * h
    min ((looks q d h).collide k n μ) ((28 * k * √((2 * k * q + N) * d * q) + 4 * √(2 * k * q * N) + 2 * N) ^ 2 * μ) }
def MeetsPaired : Prop := Quantum.CollidePairs ∧ (∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) (A : Quantum.Attacker I Q R α) q d h,
    A.Caps o 1 q d h → (paired q d h).Bounds o A.shadow) ∧ ∀ q d h k n μ, 0 ≤ μ → 0 ≤ (paired q d h).collide k n μ
end Rime
