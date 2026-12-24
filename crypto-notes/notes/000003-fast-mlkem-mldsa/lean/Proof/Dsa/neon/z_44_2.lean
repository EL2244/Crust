import Proof.Routine.Same
import Proof.Code.dsa_windows
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.neon.z_44_0.Fn
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine z_44_2 Code.dsa_windows "fastpq_dsa_z_44_neon" (z (neon).target 160 mldsa44 1664).sig
same_fn z_44_0.fn z_44_2.fn
theorem z_44_2.means (h0 : (zClaim (neon) mldsa44).Met z_44_0.fn) (h1 : (zClaim' (neon) mldsa44).Met z_44_0.fn) : Means Code.dsa_windows "fastpq_dsa_z_44_neon" (z (neon).target 160 mldsa44 1664).total :=
  z_44_2.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) (z_44_2.fn.same ▸ h0 : (zClaim (neon) mldsa44).Met z_44_2.fn) (z_44_2.fn.same ▸ h1 : (zClaim' (neon) mldsa44).Met z_44_2.fn)))
end PQ.Dsa.neon
