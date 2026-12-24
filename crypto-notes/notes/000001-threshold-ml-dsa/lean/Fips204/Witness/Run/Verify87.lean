import Fips204.Witness.Check
/-! # A run of the twins in the kernel -/
namespace Fips204.Witness
set_option maxRecDepth 100000

theorem verify87_check : verifies ml87 verify87.pk verify87.msg verify87.sig verify87.ctx true = true := by decide +kernel

end Fips204.Witness
