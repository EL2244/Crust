import Proof.Routine.Same
import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx512.hint44_0.Fn
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine hint44_2 Code.dsa_avx512 "fastpq_dsa_hint44_avx512" (hint (x86 16).target 64 mldsa44 3200).sig
same_fn hint44_0.fn hint44_2.fn
theorem hint44_2.means (h0 : (hintClaim (x86 16) mldsa44).Met hint44_0.fn) : Means Code.dsa_avx512 "fastpq_dsa_hint44_avx512" (hint (x86 16).target 64 mldsa44 3200).total :=
  hint44_2.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) (hint44_2.fn.same ▸ h0 : (hintClaim (x86 16) mldsa44).Met hint44_2.fn)))
end PQ.Dsa.avx512
