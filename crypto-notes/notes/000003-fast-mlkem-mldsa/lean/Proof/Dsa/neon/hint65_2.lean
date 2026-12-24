import Proof.Routine.Same
import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.neon.hint65_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine hint65_2 Code.dsa_windows "fastpq_dsa_hint65_neon" (hint (neon).target 160 mldsa65 3200).sig
same_fn hint65_0.fn hint65_2.fn
theorem hint65_2.means (h0 : (hintClaim (neon) mldsa65).Met hint65_0.fn) : Means Code.dsa_windows "fastpq_dsa_hint65_neon" (hint (neon).target 160 mldsa65 3200).total :=
  hint65_2.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) (hint65_2.fn.same ▸ h0 : (hintClaim (neon) mldsa65).Met hint65_2.fn)))
end PQ.Dsa.neon
