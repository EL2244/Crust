import Fips204.Proof.Sizes
/-! # The losses of the steps to the standard, at every admitted bound -/
namespace Fips204.Main
theorem lossSizeAbove : LossSizeAbove := Sizes.lossSizeAbove
theorem quantumSizeAbove : QuantumSizeAbove := Sizes.quantumSizeAbove
theorem admits : Admits := Sizes.admits
end Fips204.Main
