import Refine.SeedEngineFirm.Witness.Keys.Check
/-! # Two runs of the check in the kernel -/
namespace Refine.SeedEngineFirm.Met.Keys
open Fips204
set_option maxRecDepth 100000

theorem keyA : Checked 0 228 hedge (integerToBytes 0 32) :=
  check_spec (by decide +kernel) (by decide +kernel)

end Refine.SeedEngineFirm.Met.Keys
