import Rime.Estimates.Repair.Proof.Forgery.HedgedOf
import Rime.Estimates.Repair.Proof.Identity.All
open Rime.Estimates.Repair.Identity
namespace Rime.Estimates.Repair.Model.Hedged
/-- The claims on the forgery game under EUF-CMA of the hedged identity signer. -/
theorem claims : Claims := claims_of Identity.all.1 Identity.all.2
end Rime.Estimates.Repair.Model.Hedged
