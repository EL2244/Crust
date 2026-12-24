import Proof.Dsa.avx512y.z_65_0.Lanes0
import Proof.Dsa.avx512y.z_65_0.Lanes1
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
theorem z_65_0.means : Means Code.dsa_avx512y "fastpq_dsa_z_65_avx512y" (z (x86 8).target 64 mldsa65 0).total :=
  z_65_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) z_65_0.c0.met z_65_0.c1.met))
end PQ.Dsa.avx512y
