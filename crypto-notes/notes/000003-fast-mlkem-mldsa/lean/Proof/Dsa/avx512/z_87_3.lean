import Proof.Routine.Same
import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx512.z_87_0.Fn
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine z_87_3 Code.dsa_avx512 "fastpq_dsa_z_87_avx512" (z (x86 16).target 64 mldsa87 2496).sig
same_fn z_87_0.fn z_87_3.fn
theorem z_87_3.means (h0 : (zClaim (x86 16) mldsa87).Met z_87_0.fn) (h1 : (zClaim' (x86 16) mldsa87).Met z_87_0.fn) : Means Code.dsa_avx512 "fastpq_dsa_z_87_avx512" (z (x86 16).target 64 mldsa87 2496).total :=
  z_87_3.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) (z_87_3.fn.same ▸ h0 : (zClaim (x86 16) mldsa87).Met z_87_3.fn) (z_87_3.fn.same ▸ h1 : (zClaim' (x86 16) mldsa87).Met z_87_3.fn)))
end PQ.Dsa.avx512
