import Proof.Routine.Same
import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.neon.r0_87_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine r0_87_1 Code.dsa_windows "fastpq_dsa_r0_87_neon" (r0 (neon).target 160 mldsa87 6656).sig
same_fn r0_87_0.fn r0_87_1.fn
theorem r0_87_1.means (h0 : (r0Claim (neon) mldsa87).Met r0_87_0.fn) : Means Code.dsa_windows "fastpq_dsa_r0_87_neon" (r0 (neon).target 160 mldsa87 6656).total :=
  r0_87_1.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) (r0_87_1.fn.same ▸ h0 : (r0Claim (neon) mldsa87).Met r0_87_1.fn)))
end PQ.Dsa.neon
