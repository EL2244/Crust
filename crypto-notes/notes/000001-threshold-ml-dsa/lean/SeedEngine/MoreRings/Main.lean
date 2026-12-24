import SeedEngine.MoreRings.Proof
import SeedEngine.OnFamily.Main
import SeedEngine.Setup.Main
/-! # The engine on seeds with several further rings: the theorems -/
namespace SeedEngine.MoreRings

theorem wholeBound : WholeBound := Proof.wholeBound
theorem atSize : AtSize := Proof.atSize_of SeedEngine.realizes
theorem coveredAtSize : CoveredAtSize := Proof.coveredAtSize_of OnFamily.realizes
theorem priceAtSize : PriceAtSize := Proof.priceAtSize
theorem widens : Widens := Proof.widens
theorem freshAtSize : FreshAtSize := Proof.freshAtSize_of Setup.wholeFresh Setup.atSize

end SeedEngine.MoreRings
