import Common.Hops.Gains
import Quantum.Proof.WalkDefs
import Quantum.Statement.Model
/-! # Collisions for adversaries with quantum and classical queries

Classical queries are recorded and weigh less than queries in superposition, as in the hybrid analysis of Hamoudi, Liu
and Sinha (Eurocrypt 2024). -/
noncomputable section
namespace MoulinMajority.Mix
open Classical Common Common.Walk

/-- The bound on a collision for c calls in superposition in δ layers and n classical calls, on marks that meet with
probability γ. It is linear in γ. -/
def price (c δ n γ : ℝ) : ℝ := (8 * √(2 * δ * c) + √(6 * n)) ^ 2 * ((c + n) * γ)
def mixed (q d h : ℕ) : Gains :=
  { Gains.quantum q d h with
    collide := fun k n μ => let i : ℝ := max (2 * k - 1) 0; price (i * q) (i * d) (n + k * h) μ }
def RunBound : Prop := ∀ (B C V T : Type) [Fintype B] [Fintype C] [Fintype V] [Nonempty V] (t : Walk.Run B C V)
  (ψ : B → ℂ) (f : C → V → T) (γ : ℝ) (c d n : ℕ), 0 ≤ γ →
  (∀ x x' y', x ≠ x' → (Compressed.chance {y | f x y = f x' y'} : ℝ) ≤ γ) → ∑ b, ‖ψ b‖ ^ 2 ≤ 1 → t.Sound (fun _ => True) →
  t.Fit (fun _ => false) (start ψ) c d n 0 →
  t.chance ψ (fun D => ∃ a ∈ entries D, ∃ b ∈ entries D, a.1 ≠ b.1 ∧ f a.1 a.2 = f b.1 b.2) ≤ price c d n γ
def Claim : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) (A : Quantum.Attacker I Q R α) (q d h : ℕ),
  A.Caps o 1 q d h → (mixed q d h).Bounds o A.shadow
end MoulinMajority.Mix
