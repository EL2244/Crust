import Proof.Routine.Same
import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.neon.r0_87_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine r0_87_6 Code.dsa_windows "fastpq_dsa_r0_87_neon" (r0 (neon).target 160 mldsa87 10816).sig
same_fn r0_87_0.fn r0_87_6.fn
theorem r0_87_6.means (h0 : (r0Claim (neon) mldsa87).Met r0_87_0.fn) : Means Code.dsa_windows "fastpq_dsa_r0_87_neon" (r0 (neon).target 160 mldsa87 10816).total :=
  r0_87_6.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) (r0_87_6.fn.same ▸ h0 : (r0Claim (neon) mldsa87).Met r0_87_6.fn)))
end PQ.Dsa.neon
