import LowerBounds.Reject.Masked.Witness.ThreeBound
import LowerBounds.Reject.Masked.Witness.Always
/-! # The control for the bound in closed form -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open Real Finset
open LowerBounds.Reject.Gauss (discount)

/-- **Control: the proof must be key-free.** At 2 of 3 and error `2^-64`, the test that always passes meets every other
premise of `LowerBound`, where the bound lies under 0.7. -/
theorem control_always :
    ∃ (S : Model 2 1 160 3 Unit) (X : Chain 2 3 1 (Fin 3)) (Ξ : Fin 2 → EuclideanSpace ℝ (Fin 3 ⊕ Fin 3))
      (τ ε K κ lam ς α α' s s' ℓ : ℝ), ε = 1 / 2 ^ 64 ∧ S.pass = 1 ∧
      S.Ok τ ∧ X.Ok S.key ∧ (∀ J, 0 < X.pad J) ∧ X.Shift Ξ ∧ 0 < ε ∧
      0 < K ∧ 0 < κ ∧ 0 < lam ∧ X.Gap lam ∧ X.Peak Ξ ς ∧ ς ≤ 1 ∧ α.HolderConjugate α' ∧ s.HolderConjugate s' ∧
      let b := (2 : ℕ) * √(value Ξ * S.base τ)
      let late := 1 - X.share Ξ 0
      let j := max 1 (κ * α / 2)
      let ϱ := (2 * s' - 1) * late
      let ω := 2 * ℓ ^ 2 - log (1 - 2 * α' * ℓ ^ 2) / (2 * α')
      let x₁ := √(1 / tail K) * √(2 * (2 : ℕ) * ε / lam)
      let x₂ := 2 * √(ε * exp κ) * (1 - (s ^ 2 - s) * ℓ ^ 2) ^ (-(b ^ 2 / (4 * s * ℓ ^ 2))) *
        √(both K ϱ * X.crowd Ξ (1 / (1 - 1 / (2 * s'))))
      (∀ r, b ^ 2 * τ * S.weight τ r / (160 : ℕ) ≤ ℓ ^ 2) ∧ (∀ r, 2 * j * τ * S.weight τ r < (160 : ℕ)) ∧
      2 * α' * ℓ ^ 2 < 1 ∧ (s ^ 2 - s) * ℓ ^ 2 < 1 ∧ ϱ < 1 ∧
      κ ≤ depth K κ * b * (discount (160 : ℕ) (j * τ * ς) (S.weight τ) ^ ((1 - late) / 2) *
        discount (160 : ℕ) (j * τ) (S.weight τ) ^ (late / 2)) ∧
      x₁ + x₂ < 1 ∧ 0 < late ∧ exp (-κ + ω) / ((1 - x₁) * (1 - x₁ - x₂)) < 0.7 := by
  obtain ⟨S, X, Ξ, τ, ε, K, κ, lam, ς, α, α', s, s', ℓ, h1, -, h2, h3, h4, h5, h6, -, h7⟩ := witness_bound
  have hS : Model.Ok (T := 2) { S with acc := fun _ _ _ => 1 } τ :=
    ⟨h2.1, h2.2.1, measurable_const, fun _ _ _ => le_rfl, h2.2.2.2.2⟩
  exact ⟨{ S with acc := fun _ _ _ => 1 }, X, Ξ, τ, ε, K, κ, lam, ς, α, α', s, s', ℓ, h1, pass_one hS fun _ _ _ => rfl, hS,
    h3, h4, h5, h6, h7⟩

end LowerBounds.Reject.Masked.Witness
