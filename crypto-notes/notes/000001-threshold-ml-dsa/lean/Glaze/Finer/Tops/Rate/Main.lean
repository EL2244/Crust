import Glaze.Finer.Game.Rate.Joined.Main
import Glaze.Finer.Game.Witness.Specified
/-! # Glaze at ML-DSA-65: how often a deal passes the key check -/
namespace Glaze.Finer
open _root_.Glaze

theorem rowsServed : _root_.Glaze.Game.RowsServed := _root_.Glaze.Game.rowsServed
theorem rateDealer : _root_.Glaze.Game.RateDealer := _root_.Glaze.Game.rateDealer
theorem rateKept : _root_.Glaze.Game.RateKept := _root_.Glaze.Game.rateKept
theorem printedAtRate : _root_.Glaze.Game.PrintedAtRate := _root_.Glaze.Game.printedAtRate
open Game in
theorem Witness.specified_met : ∀ p ∈ rows.zip rates, ∃ R ≤ p.2, Setting.Specified
    ⟨p.1, .spec, p.1.dealer, .spec p.1.T' p.1.dev₂, exactly p.1 .spec⟩ (_root_.Glaze.Game.Witness.atCaps R) ∧ (_root_.Glaze.Game.Witness.atCaps R).total ≤ 2 ^ 180 :=
  _root_.Glaze.Game.Witness.specified_met

end Glaze.Finer
