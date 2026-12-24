import Ml87.Glaze.Game.Rate.Proof.Wider
-- A copy of `Glaze.Game.Rate.Main` at the constants of ML-DSA-87.
/-! # Glaze: how often a deal passes the key check -/
namespace Glaze.Game

theorem rowsServed : RowsServed := ⟨rfl, by decide +kernel⟩
theorem rateDealer : RateDealer := Rate.rateDealer
theorem familySizes : FamilySizes := Rate.familySizes
theorem rateFamily : RateFamily := Rate.rateFamily
theorem rateKept : RateKept := Rate.rateKept

end Glaze.Game
