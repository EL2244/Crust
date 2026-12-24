import Glaze.Game.Statement.Whole
import Glaze.Game.Statement.KeyRate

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
  advantage₃ C n Qr A ≤ n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162 +
    2 ^ (0.47 : ℝ) * r * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)

/-- **With the further rules**, for the named dealer and each dealer that keeps the same deals. The factor is 0.56 to 1.11 bits. -/
def PrintedAtRate : Prop := ∀ p ∈ rows.zip rates, (∀ L, (p.1.dealer L).AtRate p.2) ∧ ∀ Δ : Dealer p.1, Δ.Keeps → Δ.AtRate p.2
/-- **With the specification's rule alone**, at `T = N`. The factor is 1.22 to 1.86 bits. -/
def PrintedAtOwnRate : Prop := ∀ p ∈ (rows.drop 8).zip printedRates, ∀ Δ : Dealer p.1, (∀ d, (p.1.trier []).pass d → Δ.pass d) → Δ.AtRate p.2

end Glaze.Game
