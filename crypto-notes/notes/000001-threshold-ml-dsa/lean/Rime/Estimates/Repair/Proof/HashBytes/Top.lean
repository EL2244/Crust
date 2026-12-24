import Rime.Estimates.Repair.Proof.Bound.Base
import Rime.Estimates.Repair.Proof.Bound.Cd
import Rime.Estimates.Repair.Proof.HashBytes.All
open Rime.Estimates.Repair.Bound
namespace Rime.Estimates.Repair.Whole
variable [Caps]
theorem claims : Claims := claims_from Bound.claims.1
theorem digest_claims : Through digested := claims_from Bound.digest_claims.1.1
end Rime.Estimates.Repair.Whole
