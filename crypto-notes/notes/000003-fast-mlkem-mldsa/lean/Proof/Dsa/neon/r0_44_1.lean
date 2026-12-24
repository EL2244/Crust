import Proof.Routine.Same
import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.neon.r0_44_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine r0_44_1 Code.dsa_windows "fastpq_dsa_r0_44_neon" (r0 (neon).target 160 mldsa44 4160).sig
same_fn r0_44_0.fn r0_44_1.fn
theorem r0_44_1.means (h0 : (r0Claim (neon) mldsa44).Met r0_44_0.fn) : Means Code.dsa_windows "fastpq_dsa_r0_44_neon" (r0 (neon).target 160 mldsa44 4160).total :=
  r0_44_1.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) (r0_44_1.fn.same ▸ h0 : (r0Claim (neon) mldsa44).Met r0_44_1.fn)))
end PQ.Dsa.neon
