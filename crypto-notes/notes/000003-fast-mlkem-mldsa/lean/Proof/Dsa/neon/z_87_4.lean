import Proof.Routine.Same
import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.neon.z_87_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine z_87_4 Code.dsa_windows "fastpq_dsa_z_87_neon" (z (neon).target 160 mldsa87 3328).sig
same_fn z_87_0.fn z_87_4.fn
theorem z_87_4.means (h0 : (zClaim (neon) mldsa87).Met z_87_0.fn) (h1 : (zClaim' (neon) mldsa87).Met z_87_0.fn) : Means Code.dsa_windows "fastpq_dsa_z_87_neon" (z (neon).target 160 mldsa87 3328).total :=
  z_87_4.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) (z_87_4.fn.same ▸ h0 : (zClaim (neon) mldsa87).Met z_87_4.fn) (z_87_4.fn.same ▸ h1 : (zClaim' (neon) mldsa87).Met z_87_4.fn)))
end PQ.Dsa.neon
