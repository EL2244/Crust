import Proof.Routine.Same
import Proof.Code.dsa_wide
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
import Proof.Dsa.wide.verify_row44_0.Fn
namespace PQ.Dsa.wide
open Spec.Dsa Lanes Isa
routine verify_row44_2 Code.dsa_wide "fastpq_dsa_verify_row44_wide" (verifyRow (neon).target 160 mldsa44 3200).sig
same_fn verify_row44_0.fn verify_row44_2.fn
theorem verify_row44_2.means (h0 : (verifyRowClaim (neon) mldsa44).Met verify_row44_0.fn) : Means Code.dsa_wide "fastpq_dsa_verify_row44_wide" (verifyRow (neon).target 160 mldsa44 3200).total :=
  verify_row44_2.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (verifyRow_done (by decide +kernel) (verify_row44_2.fn.same ▸ h0 : (verifyRowClaim (neon) mldsa44).Met verify_row44_2.fn)))
end PQ.Dsa.wide
