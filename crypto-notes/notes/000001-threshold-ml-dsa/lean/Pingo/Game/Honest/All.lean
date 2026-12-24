import Pingo.Game.Honest.Random
import Pingo.Game.Honest.Exact
import Pingo.Game.Honest.Witness

/-! # Pingo, an honest run: the theorems -/
namespace Pingo.Honest

theorem completes : Completes := completes_proof
theorem refuses : Refuses := refuses_proof
theorem unbroken : Unbroken := unbroken_proof
theorem stockUnbroken : StockUnbroken := stockUnbroken_of unbroken
theorem Toy.reaches : Toy.Reaches := Toy.reaches_of completes
theorem Toy.missedKey : Toy.MissedKey := Toy.missedKey_of completes

end Pingo.Honest
