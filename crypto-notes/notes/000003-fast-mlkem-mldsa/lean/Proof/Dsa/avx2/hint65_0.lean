import Proof.Dsa.avx2.hint65_0.Lanes0
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
theorem hint65_0.means : Means Code.dsa_avx2 "fastpq_dsa_hint65_avx2" (hint (x86 8).target 64 mldsa65 0).total :=
  hint65_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) hint65_0.c0.met))
end PQ.Dsa.avx2
