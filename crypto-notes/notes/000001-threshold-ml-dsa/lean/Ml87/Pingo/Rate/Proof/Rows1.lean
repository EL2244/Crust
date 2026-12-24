import Ml87.Pingo.Rate.Proof.Rows
/-! # The certificates, checked -/
namespace Ml87.Pingo.Rate
theorem row2 : checkAt 2 = true := by decide +kernel
theorem row6 : checkAt 6 = true := by decide +kernel
theorem row7 : checkAt 7 = true := by decide +kernel
end Ml87.Pingo.Rate
