import Ml87.Pingo.Rate.Proof.Rows
/-! # The certificates, checked -/
namespace Ml87.Pingo.Rate
theorem row0 : checkAt 0 = true := by decide +kernel
theorem row1 : checkAt 1 = true := by decide +kernel
theorem row3 : checkAt 3 = true := by decide +kernel
theorem row4 : checkAt 4 = true := by decide +kernel
end Ml87.Pingo.Rate
