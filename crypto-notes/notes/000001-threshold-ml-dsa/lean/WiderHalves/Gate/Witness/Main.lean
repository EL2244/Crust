import WiderHalves.Gate.Witness.Stock
import WiderHalves.Gate.Witness.Ideal
/-! # Servers gated by approvals: the witnesses -/
namespace WiderHalves.Gate.Witness.Main

theorem stockBound : StockBound := Witness.stockBound
theorem atSizes : AtSizes := Witness.atSizes
theorem ideal : Ideal := Witness.ideal_claim
theorem unchanged : Unchanged := Witness.unchanged
theorem honest : Honest := Witness.honest
theorem threshold : Threshold := Witness.threshold
theorem controls : Controls := Witness.controls

end WiderHalves.Gate.Witness.Main
