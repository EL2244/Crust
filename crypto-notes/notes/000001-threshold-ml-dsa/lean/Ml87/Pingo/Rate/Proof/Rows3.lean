import Ml87.Pingo.Rate.Proof.Rows
/-! # The certificates, checked -/
namespace Ml87.Pingo.Rate
theorem row8 : checkAt 8 = true := by decide +kernel
theorem row11 : checkAt 11 = true := by decide +kernel
theorem row13 : checkAt 13 = true := by decide +kernel
end Ml87.Pingo.Rate
