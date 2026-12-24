import Ml87.Glaze.Game.Statement.Whole
import Ml87.Glaze.Game.Statement.KeyRate
-- A copy of `Glaze.Game.Statement.KeyRateJoined` at the constants of ML-DSA-87.
/-! # Glaze: the bound in print with a number for `R`

The layers with seeds and with the engine keep `R` as a premise. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest

/-- The bound of `Printed`, with `r` in place of `R`, for each rotation, steering and sampler of heavy draws. -/
def Dealer.AtRate {ρ : Row} (Δ : Dealer ρ) (r : ℝ) : Prop := ∀ rot rules heavy, let Γ : Setting := ⟨ρ, rot, Δ, rules, heavy⟩
  ∀ (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A, Γ.Specified n → C ⊆ U.1 → Counted₃ n A → n.total ≤ 2 ^ 180 →
  let B := forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
  advantage₃ C n Qr A ≤ n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165 +
    2 ^ (0.41 : ℝ) * r * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)

/-- **With the further rules**, for the named dealers and each dealer that keeps the same deals, for one size and for all sizes of a key. The factor on `hardness` is 0.43 to 0.55 bit, and at `T < N`
the step to the grid adds up to 0.04 bit inside it. -/
def PrintedAtRate : Prop := (∀ p ∈ rows.zip rates, (∀ L, (p.1.dealer L).AtRate p.2) ∧ ∀ Δ : Dealer p.1, Δ.Keeps → Δ.OneSize → Δ.AtRate p.2) ∧
  ∀ p ∈ rows.zip keyRates, (∀ L, (p.1.familyDealer L).AtRate p.2) ∧ ∀ Δ : Dealer p.1, Δ.Keeps → Δ.AtRate p.2

end Glaze.Game
