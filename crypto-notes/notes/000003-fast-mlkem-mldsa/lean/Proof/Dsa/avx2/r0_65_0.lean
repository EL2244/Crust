import Proof.Dsa.avx2.r0_65_0.Lanes0
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
theorem r0_65_0.means : Means Code.dsa_avx2 "fastpq_dsa_r0_65_avx2" (r0 (x86 8).target 64 mldsa65 4160).total :=
  r0_65_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) r0_65_0.c0.met))
end PQ.Dsa.avx2
