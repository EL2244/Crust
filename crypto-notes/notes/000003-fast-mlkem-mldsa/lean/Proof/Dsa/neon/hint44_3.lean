import Proof.Routine.Same
import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.neon.hint44_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine hint44_3 Code.dsa_windows "fastpq_dsa_hint44_neon" (hint (neon).target 160 mldsa44 4800).sig
same_fn hint44_0.fn hint44_3.fn
theorem hint44_3.means (h0 : (hintClaim (neon) mldsa44).Met hint44_0.fn) : Means Code.dsa_windows "fastpq_dsa_hint44_neon" (hint (neon).target 160 mldsa44 4800).total :=
  hint44_3.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) (hint44_3.fn.same ▸ h0 : (hintClaim (neon) mldsa44).Met hint44_3.fn)))
end PQ.Dsa.neon
