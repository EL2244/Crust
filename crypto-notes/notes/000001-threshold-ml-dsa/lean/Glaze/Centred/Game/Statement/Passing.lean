import Glaze.Centred.Game.Statement.Honest
-- A copy of `Glaze.Game.Statement.Passing` for lists of rows, files and three widths.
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
def PassRate : Prop := ∀ (Γ : Setting) r S (B : Order Γ) (a : Rho × Mat) d mu g, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.Δ.Sound r → S.card = (Γ.row B.row).T' → Γ.Δ.listed S B.row →
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 → Γ.Δ.pass d →
  let k : Public := (a, image a.2 d.secret)
  let u := (Env.fixed g).Pr do pure ((← steered B.rules (world Γ).hash k mu (← sample (Common.unif (Pad 11)))) ≠ none)
  let p := (Env.fixed g).Pr ((·.2 ≠ none) <$> plainAttempt S B k d mu)
  0.96 * exp (-((Γ.row B.row).level / 1000)) * u ≤ p ∧ p ≤ 0.98 * exp (-((Γ.row B.row).level / 1000)) * u
/-- **The harm of a false total.** With `Λ + 1.5` added to the coin, an attempt that has a challenge passes with a chance of at least 0.72. With the
true total, `PassRate` allows at most 0.18 on each row. -/
def ShiftPasses : Prop := ∀ (Γ : Setting) r S (B : Order Γ) (a : Rho × Mat) d mu g, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.Δ.Sound r → S.card = (Γ.row B.row).T' → Γ.Δ.listed S B.row →
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 → Γ.Δ.pass d →
  let k : Public := (a, image a.2 d.secret)
  0.72 * (Env.fixed g).Pr (do pure ((← steered B.rules (world Γ).hash k mu (← sample (Common.unif (Pad 11)))) ≠ none)) ≤
    (Env.fixed g).Pr ((·.2 ≠ none) <$> plainAttempt S B k d mu ((Γ.row B.row).start + units 1.5)) ∧ 0.98 * exp (-((Γ.row B.row).level / 1000)) ≤ 0.18

end Glaze.Game
