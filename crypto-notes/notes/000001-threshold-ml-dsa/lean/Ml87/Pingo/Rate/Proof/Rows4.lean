import Ml87.Pingo.Rate.Proof.Rows
/-! # The certificates, checked -/
namespace Ml87.Pingo.Rate
theorem row12 : checkAt 12 = true := by decide +kernel
theorem row14 : checkAt 14 = true := by decide +kernel
theorem row15 : checkAt 15 = true := by decide +kernel
end Ml87.Pingo.Rate
