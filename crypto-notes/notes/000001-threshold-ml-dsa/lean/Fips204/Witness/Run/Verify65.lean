import Fips204.Witness.Check
/-! # A run of the twins in the kernel -/
namespace Fips204.Witness
set_option maxRecDepth 100000

theorem verify65_check : verifies ml65 verify65.pk verify65.msg verify65.sig verify65.ctx true = true := by decide +kernel

end Fips204.Witness
