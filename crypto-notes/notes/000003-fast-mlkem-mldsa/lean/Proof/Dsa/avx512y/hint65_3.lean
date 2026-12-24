import Proof.Routine.Same
import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx512y.hint65_0.Fn
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine hint65_3 Code.dsa_avx512y "fastpq_dsa_hint65_avx512y" (hint (x86 8).target 64 mldsa65 4800).sig
same_fn hint65_0.fn hint65_3.fn
theorem hint65_3.means (h0 : (hintClaim (x86 8) mldsa65).Met hint65_0.fn) : Means Code.dsa_avx512y "fastpq_dsa_hint65_avx512y" (hint (x86 8).target 64 mldsa65 4800).total :=
  hint65_3.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) (hint65_3.fn.same ▸ h0 : (hintClaim (x86 8) mldsa65).Met hint65_3.fn)))
end PQ.Dsa.avx512y
