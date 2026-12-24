import Proof.Routine.Same
import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx2.hint44_0.Fn
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine hint44_1 Code.dsa_avx2 "fastpq_dsa_hint44_avx2" (hint (x86 8).target 64 mldsa44 1600).sig
same_fn hint44_0.fn hint44_1.fn
theorem hint44_1.means (h0 : (hintClaim (x86 8) mldsa44).Met hint44_0.fn) : Means Code.dsa_avx2 "fastpq_dsa_hint44_avx2" (hint (x86 8).target 64 mldsa44 1600).total :=
  hint44_1.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) (hint44_1.fn.same ▸ h0 : (hintClaim (x86 8) mldsa44).Met hint44_1.fn)))
end PQ.Dsa.avx2
