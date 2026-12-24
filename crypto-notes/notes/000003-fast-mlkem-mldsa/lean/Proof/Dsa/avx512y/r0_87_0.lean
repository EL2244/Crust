import Proof.Dsa.avx512y.r0_87_0.Lanes0
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
theorem r0_87_0.means : Means Code.dsa_avx512y "fastpq_dsa_r0_87_avx512y" (r0 (x86 8).target 64 mldsa87 5824).total :=
  r0_87_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) r0_87_0.c0.met))
end PQ.Dsa.avx512y
