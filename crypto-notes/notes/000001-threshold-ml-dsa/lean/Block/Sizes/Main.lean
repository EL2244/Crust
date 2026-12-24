import Block.Sizes.Proof
/-! # The theorems on blocks at the sizes of the note -/
namespace Block.Sizes.Main
theorem fits : Fits := Sizes.fits
theorem at_caps : AtCaps := atCaps
theorem priced : Priced := Sizes.priced
end Block.Sizes.Main
