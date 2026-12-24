import Glaze.Game.Statement.Honest

/-! # Glaze: how often an attempt passes the window

The rate of the honest run has three factors: steering finds a challenge, the sum of the scores lies in the window, and Combine accepts the
response. This file gives the second factor in numbers, `C e^(-Λ) (1 - e^(-W))` by lemma 1 of proofs/glaze.md. The third is not shown. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly JointTest Real

/-- **An attempt that has a challenge passes with a chance between `0.96 e^(-Λ)` and `0.98 e^(-Λ)`**, on each table and under each good key. Here `u` is the
share of the sums of cells for which steering finds a challenge. -/
def PassRate : Prop := ∀ (Γ : Setting) r S (a : Rho × Mat) d mu g, Γ.ρ ∈ rows → Γ.Δ.Sound r → S.card = Γ.ρ.T → Γ.Δ.listed S →
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 → Γ.Δ.pass d →
  let k : Public := (a, image a.2 d.secret)
  let u := (Env.fixed g).Pr do pure ((← steered Γ.rules (world Γ).hash k mu (← sample (Common.unif (Pad 10)))) ≠ none)
  let p := (Env.fixed g).Pr ((·.2 ≠ none) <$> plainAttempt S k d mu)
  0.96 * exp (-(Γ.ρ.level / 100)) * u ≤ p ∧ p ≤ 0.98 * exp (-(Γ.ρ.level / 100)) * u
/-- **The harm of a false total.** With `Λ + 1.5` added to the coin, an attempt that has a challenge passes with a chance of at least 0.4. -/
def ShiftPasses : Prop := ∀ (Γ : Setting) r S (a : Rho × Mat) d mu g, Γ.ρ ∈ rows → Γ.Δ.Sound r → S.card = Γ.ρ.T → Γ.Δ.listed S →
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 → Γ.Δ.pass d →
  let k : Public := (a, image a.2 d.secret)
  0.4 * (Env.fixed g).Pr (do pure ((← steered Γ.rules (world Γ).hash k mu (← sample (Common.unif (Pad 10)))) ≠ none)) ≤
    (Env.fixed g).Pr ((·.2 ≠ none) <$> plainAttempt S k d mu (Γ.ρ.start + units 1.5))

end Glaze.Game
