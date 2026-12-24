import SeedEngine.Specified.Proof.Refused
/-! # The claims with the price of refused strings as a term -/
namespace SeedEngine.Specified

theorem priceSplits : PriceSplits := Proof.priceSplits
theorem priceRefused : PriceRefused := Proof.priceRefused
theorem wholeAtPrice : WholeAtPrice := Proof.wholeAtPrice
theorem sizeAtPrice : SizeAtPrice := Proof.sizeAtPrice
theorem refusedFigures : RefusedFigures := Proof.refusedFigures
end SeedEngine.Specified
