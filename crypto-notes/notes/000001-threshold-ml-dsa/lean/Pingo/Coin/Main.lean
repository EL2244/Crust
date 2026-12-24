import Pingo.Coin.Statement
import Pingo.Coin.Proof.Window
import Pingo.Coin.Proof.Lack
import Pingo.Coin.Proof.Late

/-! # Pingo, the coin: the theorems -/
namespace Pingo.Coin

theorem rowValues : RowValues := Proof.rowValues
theorem rowSizes : RowSizes := Proof.rowSizes
theorem firstZero : FirstZero := Proof.firstZero
theorem chain : Chain := Proof.chain
theorem digitMass : DigitMass := Proof.digitMass
theorem rounded : Rounded := Proof.rounded
theorem coinMass : CoinMass := Proof.coinMass
theorem ripple : Ripple := Proof.ripple
theorem keptBits : KeptBits := Proof.keptBits
theorem hides : Hides := Proof.hides
theorem reordered : Reordered := Proof.reordered
theorem fromBits : FromBits := Proof.fromBits
theorem blind : Blind := Proof.blind
theorem window : Window := Proof.window
theorem windowOfRow : WindowOfRow := Proof.windowOfRow
theorem room : Room := Proof.room
theorem lack : Lack := Proof.lack
theorem lackFinite : LackFinite := Proof.lackFinite

end Pingo.Coin
