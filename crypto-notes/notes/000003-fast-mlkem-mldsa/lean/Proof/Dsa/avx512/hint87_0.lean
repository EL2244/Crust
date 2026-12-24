import Proof.Dsa.avx512.hint87_0.Lanes0
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
theorem hint87_0.means : Means Code.dsa_avx512 "fastpq_dsa_hint87_avx512" (hint (x86 16).target 64 mldsa87 0).total :=
  hint87_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) hint87_0.c0.met))
end PQ.Dsa.avx512
