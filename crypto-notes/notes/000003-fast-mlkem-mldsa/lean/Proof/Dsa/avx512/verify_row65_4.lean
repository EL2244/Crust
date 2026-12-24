import Proof.Routine.Same
import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
import Proof.Dsa.avx512.verify_row65_0.Fn
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine verify_row65_4 Code.dsa_avx512 "fastpq_dsa_verify_row65_avx512" (verifyRow (x86 16).target 64 mldsa65 6400).sig
same_fn verify_row65_0.fn verify_row65_4.fn
theorem verify_row65_4.means (h0 : (verifyRowClaim (x86 16) mldsa65).Met verify_row65_0.fn) : Means Code.dsa_avx512 "fastpq_dsa_verify_row65_avx512" (verifyRow (x86 16).target 64 mldsa65 6400).total :=
  verify_row65_4.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (verifyRow_done (by decide +kernel) (verify_row65_4.fn.same ▸ h0 : (verifyRowClaim (x86 16) mldsa65).Met verify_row65_4.fn)))
end PQ.Dsa.avx512
