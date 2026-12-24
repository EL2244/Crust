import Proof.Routine.Same
import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
import Proof.Dsa.neon.verify_row65_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine verify_row65_5 Code.dsa_neon "fastpq_dsa_verify_row65_neon" (verifyRow (neon).target 160 mldsa65 8000).sig
same_fn verify_row65_0.fn verify_row65_5.fn
theorem verify_row65_5.means (h0 : (verifyRowClaim (neon) mldsa65).Met verify_row65_0.fn) : Means Code.dsa_neon "fastpq_dsa_verify_row65_neon" (verifyRow (neon).target 160 mldsa65 8000).total :=
  verify_row65_5.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (verifyRow_done (by decide +kernel) (verify_row65_5.fn.same ▸ h0 : (verifyRowClaim (neon) mldsa65).Met verify_row65_5.fn)))
end PQ.Dsa.neon
