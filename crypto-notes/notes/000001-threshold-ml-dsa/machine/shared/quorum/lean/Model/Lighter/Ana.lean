import Model.Lighter.Fun
/-! The analytic premises of the reduction, with their constants and simulators. -/
namespace Lighter
open Skel Sig E2E
structure Ana extends Sims where
  b : Nat
  (δ ρ F δA R₁ R₂ : Rat)
  bad : Mat → Bool
def masked (n : Nat) (σ : Int) (v : Nat → Int) : Dist (Nat → Int) := (draws wideN 0 n).map fun w i => if i < n then v i + σ * w i else 0
structure Ana.Holds (H : Ana) (K : Layer) : Prop where
  block : ∀ R ∈ K.rows, R.Block H.b H.δ H.ρ (H.sim R)
  rare : K.matLaw.Pr H.bad ≤ H.δA
  smooth : ∀ R ∈ K.rows, ∀ A, H.bad A = false → ∀ f, 1 ≤ f → f ≤ 63 → ∀ x xa, Dom H.F ((R.rounded f x xa).map (K.abar A)) K.flat
  key : ∀ s, K.Short s → RenyiLe H.b (masked K.d (-1) s) H.simW H.R₁
  blind : ∀ y : Nat → Int, (∀ r, r < 86 → (y r).natAbs ≤ 8 * K.eta * K.d) →
    RenyiLe H.b (masked 86 1 y) H.simB H.R₂
  pos : 1 ≤ H.b ∧ 0 ≤ H.δ ∧ 1 ≤ H.ρ ∧ 1 ≤ H.F ∧ H.F ≤ 2 ∧ 0 ≤ H.δA ∧ 1 ≤ H.R₁ ∧ 1 ≤ H.R₂
/-- The three parameter sets. -/
def Level.Ok (Λ : Level) : Prop := 4 ≤ Λ.l ∧ Λ.l ≤ Λ.k ∧ Λ.k ≤ 8 ∧ 1 ≤ Λ.eta ∧ Λ.eta ≤ 4 ∧ Λ.l * Λ.eta ≤ 20 ∧ Λ.nV ≤ 41 ∧
  ((Λ.gamma2 = 261888 ∧ 6 ≤ Λ.k) ∨ Λ.gamma2 = 95232)
def Ana.loss (H : Ana) (Q : Nat) : Rat := H.δA + 1 / 2 ^ 5000 + Q * (H.F ^ 32 * H.δ)
def Ana.C (H : Ana) (Q : Nat) : Rat := H.R₁ * H.R₂ * ((H.F ^ 32) ^ (H.b + 1) * H.ρ) ^ Q
end Lighter
