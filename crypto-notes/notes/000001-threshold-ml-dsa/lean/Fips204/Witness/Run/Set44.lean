import Fips204.Witness.Check
/-! # A run of the twins in the kernel -/
namespace Fips204.Witness
set_option maxRecDepth 100000

theorem key44_check : key44.check ml44 = true := by decide +kernel
theorem sign44_check : sign44.check ml44 = true := by decide +kernel
theorem verify44_check : verifies ml44 verify44.pk verify44.msg verify44.sig verify44.ctx true = true := by decide +kernel

end Fips204.Witness
