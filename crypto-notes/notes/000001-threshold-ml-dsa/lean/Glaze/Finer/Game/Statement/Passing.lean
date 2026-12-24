import Glaze.Finer.Game.Statement.Honest
-- A copy of `Glaze.Game.Statement.Passing` for cells of 11 bits and more signers.
/-! # Glaze: how often an attempt passes the window

The rate of the honest run has three factors: steering finds a challenge, the sum of the scores lies in the window, and Combine accepts the
response. This file gives the second factor in numbers. It lies near `e^(-Λ) (1 - e^(-W))`, whose inverse is the count of attempts in the cost model (section 13
of specs/glaze.md). The third is not shown. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly JointTest Real

/-- **An attempt that has a challenge passes with a chance between `0.96 e^(-Λ)` and `0.98 e^(-Λ)`**, on each table and under each good key. Here `u` is the
share of the sums of cells for which steering finds a challenge. -/
def PassRate : Prop := ∀ (Γ : Setting) r S (a : Rho × Mat) d mu g, Γ.ρ ∈ rows → Γ.Δ.Sound r → S.card = Γ.ρ.T' → Γ.Δ.listed S →
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 → Γ.Δ.pass d →
  let k : Public := (a, image a.2 d.secret)
  let u := (Env.fixed g).Pr do pure ((← steered Γ.rules (world Γ).hash k mu (← sample (Common.unif (Pad 11)))) ≠ none)
  let p := (Env.fixed g).Pr ((·.2 ≠ none) <$> plainAttempt S k d mu)
  0.96 * exp (-(Γ.ρ.level / 1000)) * u ≤ p ∧ p ≤ 0.98 * exp (-(Γ.ρ.level / 1000)) * u
/-- **The harm of a false total.** With `Λ + 1.5` added to the coin, an attempt that has a challenge passes with a chance of at least 0.75. With the
true total, `PassRate` allows at most 0.21 on each row. -/
def ShiftPasses : Prop := ∀ (Γ : Setting) r S (a : Rho × Mat) d mu g, Γ.ρ ∈ rows → Γ.Δ.Sound r → S.card = Γ.ρ.T' → Γ.Δ.listed S →
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 → Γ.Δ.pass d →
  let k : Public := (a, image a.2 d.secret)
  0.75 * (Env.fixed g).Pr (do pure ((← steered Γ.rules (world Γ).hash k mu (← sample (Common.unif (Pad 11)))) ≠ none)) ≤
    (Env.fixed g).Pr ((·.2 ≠ none) <$> plainAttempt S k d mu (Γ.ρ.start + units 1.5)) ∧ 0.98 * exp (-(Γ.ρ.level / 1000)) ≤ 0.21

end Glaze.Game
