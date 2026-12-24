import HelpersCores.Wire.Statement
import HelpersCores.Wire.Proof.Top
/-! # Outside helpers on cores, on messages: the theorems -/
namespace HelpersCores.Wire.Main
theorem layerHolds : LayerHolds := Wire.layerHolds
theorem allFit : AllFit := Wire.allFit
theorem unforgeable : Unforgeable := Wire.unforgeable
theorem inNumbers : InNumbers := Wire.inNumbers
end HelpersCores.Wire.Main
