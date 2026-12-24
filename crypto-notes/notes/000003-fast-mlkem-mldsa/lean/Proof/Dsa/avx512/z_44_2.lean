import Proof.Routine.Same
import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx512.z_44_0.Fn
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine z_44_2 Code.dsa_avx512 "fastpq_dsa_z_44_avx512" (z (x86 16).target 64 mldsa44 1664).sig
same_fn z_44_0.fn z_44_2.fn
theorem z_44_2.means (h0 : (zClaim (x86 16) mldsa44).Met z_44_0.fn) (h1 : (zClaim' (x86 16) mldsa44).Met z_44_0.fn) : Means Code.dsa_avx512 "fastpq_dsa_z_44_avx512" (z (x86 16).target 64 mldsa44 1664).total :=
  z_44_2.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) (z_44_2.fn.same ▸ h0 : (zClaim (x86 16) mldsa44).Met z_44_2.fn) (z_44_2.fn.same ▸ h1 : (zClaim' (x86 16) mldsa44).Met z_44_2.fn)))
end PQ.Dsa.avx512
