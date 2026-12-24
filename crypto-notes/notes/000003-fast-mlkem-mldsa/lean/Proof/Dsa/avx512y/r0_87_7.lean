import Proof.Routine.Same
import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx512y.r0_87_0.Fn
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine r0_87_7 Code.dsa_avx512y "fastpq_dsa_r0_87_avx512y" (r0 (x86 8).target 64 mldsa87 11648).sig
same_fn r0_87_0.fn r0_87_7.fn
theorem r0_87_7.means (h0 : (r0Claim (x86 8) mldsa87).Met r0_87_0.fn) : Means Code.dsa_avx512y "fastpq_dsa_r0_87_avx512y" (r0 (x86 8).target 64 mldsa87 11648).total :=
  r0_87_7.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) (r0_87_7.fn.same ▸ h0 : (r0Claim (x86 8) mldsa87).Met r0_87_7.fn)))
end PQ.Dsa.avx512y
