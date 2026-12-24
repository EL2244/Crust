import Fips204.Witness.Check
/-! # A run of the twins in the kernel -/
namespace Fips204.Witness
set_option maxRecDepth 100000

theorem refuse65_check : verifies ml65 verify65.pk (0 :: verify65.msg) verify65.sig verify65.ctx false = true := by decide +kernel
theorem short65_check : verifies ml65 verify65.pk verify65.msg verify65.sig.dropLast verify65.ctx false = true := by decide +kernel

end Fips204.Witness
