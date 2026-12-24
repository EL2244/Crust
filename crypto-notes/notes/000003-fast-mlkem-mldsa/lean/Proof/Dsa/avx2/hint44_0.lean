import Proof.Dsa.avx2.hint44_0.Lanes0
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
theorem hint44_0.means : Means Code.dsa_avx2 "fastpq_dsa_hint44_avx2" (hint (x86 8).target 64 mldsa44 0).total :=
  hint44_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) hint44_0.c0.met))
end PQ.Dsa.avx2
