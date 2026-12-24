import Proof.Routine.Same
import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx2.z_65_0.Fn
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine z_65_4 Code.dsa_avx2 "fastpq_dsa_z_65_avx2" (z (x86 8).target 64 mldsa65 3328).sig
same_fn z_65_0.fn z_65_4.fn
theorem z_65_4.means (h0 : (zClaim (x86 8) mldsa65).Met z_65_0.fn) (h1 : (zClaim' (x86 8) mldsa65).Met z_65_0.fn) : Means Code.dsa_avx2 "fastpq_dsa_z_65_avx2" (z (x86 8).target 64 mldsa65 3328).total :=
  z_65_4.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) (z_65_4.fn.same ▸ h0 : (zClaim (x86 8) mldsa65).Met z_65_4.fn) (z_65_4.fn.same ▸ h1 : (zClaim' (x86 8) mldsa65).Met z_65_4.fn)))
end PQ.Dsa.avx2
