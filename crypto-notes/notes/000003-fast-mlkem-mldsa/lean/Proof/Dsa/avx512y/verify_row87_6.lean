import Proof.Routine.Same
import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
import Proof.Dsa.avx512y.verify_row87_0.Fn
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine verify_row87_6 Code.dsa_avx512y "fastpq_dsa_verify_row87_avx512y" (verifyRow (x86 8).target 64 mldsa87 9600).sig
same_fn verify_row87_0.fn verify_row87_6.fn
theorem verify_row87_6.means (h0 : (verifyRowClaim (x86 8) mldsa87).Met verify_row87_0.fn) : Means Code.dsa_avx512y "fastpq_dsa_verify_row87_avx512y" (verifyRow (x86 8).target 64 mldsa87 9600).total :=
  verify_row87_6.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (verifyRow_done (by decide +kernel) (verify_row87_6.fn.same ▸ h0 : (verifyRowClaim (x86 8) mldsa87).Met verify_row87_6.fn)))
end PQ.Dsa.avx512y
