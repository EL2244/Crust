import Ml87.Glaze.Game.Rate.Joined.Main
import Ml87.Glaze.Game.Witness.Specified
/-! # Glaze at ML-DSA-87: how often a deal passes the key check -/
namespace Ml87.Glaze
open _root_.Glaze

theorem rowsServed : Game.RowsServed := Game.rowsServed
theorem rateDealer : Game.RateDealer := Game.rateDealer
theorem familySizes : Game.FamilySizes := Game.familySizes
theorem rateFamily : Game.RateFamily := Game.rateFamily
theorem rateKept : Game.RateKept := Game.rateKept
theorem printedAtRate : Game.PrintedAtRate := Game.printedAtRate
open Game in
theorem Witness.specified_met : ∀ p ∈ rows.zip keyRates, ∃ R ≤ p.2, let Δ := p.1.familyDealer; Setting.Specified
    ⟨p.1, .spec, Δ, Δ.steering, fun t => exactly (Δ.row t) .spec⟩ (Game.Witness.atCaps R) ∧ (Game.Witness.atCaps R).total ≤ 2 ^ 180 :=
  Game.Witness.specified_met

end Ml87.Glaze
