import Fips204.Witness.Check
/-! # A run of the twins in the kernel -/
namespace Fips204.Witness
set_option maxRecDepth 100000

theorem sign87_check : sign87.check ml87 = true := by decide +kernel

end Fips204.Witness
