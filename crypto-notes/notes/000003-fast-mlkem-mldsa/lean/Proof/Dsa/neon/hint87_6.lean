import Proof.Routine.Same
import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.neon.hint87_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine hint87_6 Code.dsa_windows "fastpq_dsa_hint87_neon" (hint (neon).target 160 mldsa87 9600).sig
same_fn hint87_0.fn hint87_6.fn
theorem hint87_6.means (h0 : (hintClaim (neon) mldsa87).Met hint87_0.fn) : Means Code.dsa_windows "fastpq_dsa_hint87_neon" (hint (neon).target 160 mldsa87 9600).total :=
  hint87_6.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) (hint87_6.fn.same ▸ h0 : (hintClaim (neon) mldsa87).Met hint87_6.fn)))
end PQ.Dsa.neon
