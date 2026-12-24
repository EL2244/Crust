import Proof.Routine.Same
import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx512.hint65_0.Fn
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine hint65_5 Code.dsa_avx512 "fastpq_dsa_hint65_avx512" (hint (x86 16).target 64 mldsa65 8000).sig
same_fn hint65_0.fn hint65_5.fn
theorem hint65_5.means (h0 : (hintClaim (x86 16) mldsa65).Met hint65_0.fn) : Means Code.dsa_avx512 "fastpq_dsa_hint65_avx512" (hint (x86 16).target 64 mldsa65 8000).total :=
  hint65_5.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) (hint65_5.fn.same ▸ h0 : (hintClaim (x86 16) mldsa65).Met hint65_5.fn)))
end PQ.Dsa.avx512
