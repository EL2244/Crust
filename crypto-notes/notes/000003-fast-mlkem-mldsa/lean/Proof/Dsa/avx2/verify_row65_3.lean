import Proof.Routine.Same
import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
import Proof.Dsa.avx2.verify_row65_0.Fn
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine verify_row65_3 Code.dsa_avx2 "fastpq_dsa_verify_row65_avx2" (verifyRow (x86 8).target 64 mldsa65 4800).sig
same_fn verify_row65_0.fn verify_row65_3.fn
theorem verify_row65_3.means (h0 : (verifyRowClaim (x86 8) mldsa65).Met verify_row65_0.fn) : Means Code.dsa_avx2 "fastpq_dsa_verify_row65_avx2" (verifyRow (x86 8).target 64 mldsa65 4800).total :=
  verify_row65_3.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (verifyRow_done (by decide +kernel) (verify_row65_3.fn.same ▸ h0 : (verifyRowClaim (x86 8) mldsa65).Met verify_row65_3.fn)))
end PQ.Dsa.avx2
