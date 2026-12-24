import Proof.Routine.Same
import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Terms
import Proof.Dsa.avx512y.z_87_0.Fn
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine z_87_2 Code.dsa_avx512y "fastpq_dsa_z_87_avx512y" (z (x86 8).target 64 mldsa87 1664).sig
same_fn z_87_0.fn z_87_2.fn
theorem z_87_2.means (h0 : (zClaim (x86 8) mldsa87).Met z_87_0.fn) (h1 : (zClaim' (x86 8) mldsa87).Met z_87_0.fn) : Means Code.dsa_avx512y "fastpq_dsa_z_87_avx512y" (z (x86 8).target 64 mldsa87 1664).total :=
  z_87_2.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) (z_87_2.fn.same ▸ h0 : (zClaim (x86 8) mldsa87).Met z_87_2.fn) (z_87_2.fn.same ▸ h1 : (zClaim' (x86 8) mldsa87).Met z_87_2.fn)))
end PQ.Dsa.avx512y
