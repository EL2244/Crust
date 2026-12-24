import Fips204.Witness.Check
/-! # A run of the twins in the kernel -/
namespace Fips204.Witness
set_option maxRecDepth 100000

theorem hashed65_check : hashed65.check ml65 = true := by decide +kernel

end Fips204.Witness
