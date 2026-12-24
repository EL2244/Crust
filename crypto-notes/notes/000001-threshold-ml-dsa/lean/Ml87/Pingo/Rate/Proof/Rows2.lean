import Ml87.Pingo.Rate.Proof.Rows
/-! # The certificates, checked -/
namespace Ml87.Pingo.Rate
theorem row5 : checkAt 5 = true := by decide +kernel
theorem row9 : checkAt 9 = true := by decide +kernel
theorem row10 : checkAt 10 = true := by decide +kernel
end Ml87.Pingo.Rate
