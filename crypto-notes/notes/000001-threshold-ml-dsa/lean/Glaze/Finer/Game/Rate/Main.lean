import Glaze.Finer.Game.Rate.Proof.Wider
-- A copy of `Glaze.Game.Rate.Main` for cells of 11 bits and more signers.
/-! # Glaze: how often a deal passes the key check -/
namespace Glaze.Game

theorem rowsServed : RowsServed := ⟨rfl, by decide +kernel⟩
theorem rateDealer : RateDealer := Rate.rateDealer
theorem rateKept : RateKept := Rate.rateKept

end Glaze.Game
