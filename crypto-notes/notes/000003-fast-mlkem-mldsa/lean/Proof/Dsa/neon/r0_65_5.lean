import Proof.Routine.Same
import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.neon.r0_65_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine r0_65_5 Code.dsa_windows "fastpq_dsa_r0_65_neon" (r0 (neon).target 160 mldsa65 8320).sig
same_fn r0_65_0.fn r0_65_5.fn
theorem r0_65_5.means (h0 : (r0Claim (neon) mldsa65).Met r0_65_0.fn) : Means Code.dsa_windows "fastpq_dsa_r0_65_neon" (r0 (neon).target 160 mldsa65 8320).total :=
  r0_65_5.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) (r0_65_5.fn.same ▸ h0 : (r0Claim (neon) mldsa65).Met r0_65_5.fn)))
end PQ.Dsa.neon
