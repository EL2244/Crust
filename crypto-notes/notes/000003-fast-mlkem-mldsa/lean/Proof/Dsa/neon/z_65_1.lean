import Proof.Routine.Same
import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.neon.z_65_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine z_65_1 Code.dsa_windows "fastpq_dsa_z_65_neon" (z (neon).target 160 mldsa65 832).sig
same_fn z_65_0.fn z_65_1.fn
theorem z_65_1.means (h0 : (zClaim (neon) mldsa65).Met z_65_0.fn) (h1 : (zClaim' (neon) mldsa65).Met z_65_0.fn) : Means Code.dsa_windows "fastpq_dsa_z_65_neon" (z (neon).target 160 mldsa65 832).total :=
  z_65_1.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) (z_65_1.fn.same ▸ h0 : (zClaim (neon) mldsa65).Met z_65_1.fn) (z_65_1.fn.same ▸ h1 : (zClaim' (neon) mldsa65).Met z_65_1.fn)))
end PQ.Dsa.neon
