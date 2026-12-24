import Proof.Routine.Same
import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx2.r0_44_0.Fn
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine r0_44_3 Code.dsa_avx2 "fastpq_dsa_r0_44_avx2" (r0 (x86 8).target 64 mldsa44 5824).sig
same_fn r0_44_0.fn r0_44_3.fn
theorem r0_44_3.means (h0 : (r0Claim (x86 8) mldsa44).Met r0_44_0.fn) : Means Code.dsa_avx2 "fastpq_dsa_r0_44_avx2" (r0 (x86 8).target 64 mldsa44 5824).total :=
  r0_44_3.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) (r0_44_3.fn.same ▸ h0 : (r0Claim (x86 8) mldsa44).Met r0_44_3.fn)))
end PQ.Dsa.avx2
