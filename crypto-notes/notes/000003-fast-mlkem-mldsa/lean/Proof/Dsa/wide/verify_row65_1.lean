import Proof.Routine.Same
import Proof.Code.dsa_wide
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
import Proof.Dsa.wide.verify_row65_0.Fn
namespace PQ.Dsa.wide
open Spec.Dsa Lanes Isa
routine verify_row65_1 Code.dsa_wide "fastpq_dsa_verify_row65_wide" (verifyRow (neon).target 160 mldsa65 1600).sig
same_fn verify_row65_0.fn verify_row65_1.fn
theorem verify_row65_1.means (h0 : (verifyRowClaim (neon) mldsa65).Met verify_row65_0.fn) : Means Code.dsa_wide "fastpq_dsa_verify_row65_wide" (verifyRow (neon).target 160 mldsa65 1600).total :=
  verify_row65_1.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (verifyRow_done (by decide +kernel) (verify_row65_1.fn.same ▸ h0 : (verifyRowClaim (neon) mldsa65).Met verify_row65_1.fn)))
end PQ.Dsa.wide
