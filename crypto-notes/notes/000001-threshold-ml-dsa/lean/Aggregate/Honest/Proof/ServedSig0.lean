import Aggregate.Honest.Statement.ServedData
import Fips204.Witness.Check
/-! # A run of the verifier in the kernel -/
namespace Aggregate.Honest.Sample
open Fips204 Fips204.Witness
set_option maxRecDepth 100000

theorem signed0 : verifies ml65 key0 [98, 108, 111, 99, 107, 32, 55] signature0 [100, 101, 109, 111] true = true := by
  decide +kernel

end Aggregate.Honest.Sample
