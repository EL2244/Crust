import Proof.Routine.Same
import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx512y.hint87_0.Fn
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine hint87_7 Code.dsa_avx512y "fastpq_dsa_hint87_avx512y" (hint (x86 8).target 64 mldsa87 11200).sig
same_fn hint87_0.fn hint87_7.fn
theorem hint87_7.means (h0 : (hintClaim (x86 8) mldsa87).Met hint87_0.fn) : Means Code.dsa_avx512y "fastpq_dsa_hint87_avx512y" (hint (x86 8).target 64 mldsa87 11200).total :=
  hint87_7.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) (hint87_7.fn.same ▸ h0 : (hintClaim (x86 8) mldsa87).Met hint87_7.fn)))
end PQ.Dsa.avx512y
