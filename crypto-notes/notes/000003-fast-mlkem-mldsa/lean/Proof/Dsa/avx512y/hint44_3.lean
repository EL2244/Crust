import Proof.Routine.Same
import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx512y.hint44_0.Fn
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine hint44_3 Code.dsa_avx512y "fastpq_dsa_hint44_avx512y" (hint (x86 8).target 64 mldsa44 4800).sig
same_fn hint44_0.fn hint44_3.fn
theorem hint44_3.means (h0 : (hintClaim (x86 8) mldsa44).Met hint44_0.fn) : Means Code.dsa_avx512y "fastpq_dsa_hint44_avx512y" (hint (x86 8).target 64 mldsa44 4800).total :=
  hint44_3.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) (hint44_3.fn.same ▸ h0 : (hintClaim (x86 8) mldsa44).Met hint44_3.fn)))
end PQ.Dsa.avx512y
