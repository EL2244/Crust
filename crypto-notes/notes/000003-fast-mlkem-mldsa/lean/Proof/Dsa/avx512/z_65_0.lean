import Proof.Dsa.avx512.z_65_0.Lanes0
import Proof.Dsa.avx512.z_65_0.Lanes1
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
theorem z_65_0.means : Means Code.dsa_avx512 "fastpq_dsa_z_65_avx512" (z (x86 16).target 64 mldsa65 0).total :=
  z_65_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) z_65_0.c0.met z_65_0.c1.met))
end PQ.Dsa.avx512
