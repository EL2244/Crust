import Rime.Reasons.Proof.Shake.Identity.All
import Rime.Reasons.Proof.Shake.LeastAll
import Rime.Reasons.Proof.Shake.PlainAll
import Rime.Reasons.Proof.Shake.Top
open Rime.Shake.Identity
namespace Rime.Shake.Reasons
theorem below : Below :=
  ⟨Shown.claims, Least.Shown.claims, Plain.Shown.claims, Rows.Shown.claims, Identity.Shown.claims.1, Identity.Shown.claims.2⟩
theorem claims : Claims := claims_of below
end Rime.Shake.Reasons
