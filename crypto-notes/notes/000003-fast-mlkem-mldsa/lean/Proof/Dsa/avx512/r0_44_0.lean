import Proof.Dsa.avx512.r0_44_0.Lanes0
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
theorem r0_44_0.means : Means Code.dsa_avx512 "fastpq_dsa_r0_44_avx512" (r0 (x86 16).target 64 mldsa44 3328).total :=
  r0_44_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) r0_44_0.c0.met))
end PQ.Dsa.avx512
