import Proof.Routine.Same
import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx512.r0_87_0.Fn
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine r0_87_6 Code.dsa_avx512 "fastpq_dsa_r0_87_avx512" (r0 (x86 16).target 64 mldsa87 10816).sig
same_fn r0_87_0.fn r0_87_6.fn
theorem r0_87_6.means (h0 : (r0Claim (x86 16) mldsa87).Met r0_87_0.fn) : Means Code.dsa_avx512 "fastpq_dsa_r0_87_avx512" (r0 (x86 16).target 64 mldsa87 10816).total :=
  r0_87_6.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) (r0_87_6.fn.same ▸ h0 : (r0Claim (x86 16) mldsa87).Met r0_87_6.fn)))
end PQ.Dsa.avx512
