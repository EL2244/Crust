import Proof.Dsa.neon.hint44_0.Lanes0
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
theorem hint44_0.means : Means Code.dsa_windows "fastpq_dsa_hint44_neon" (hint (neon).target 160 mldsa44 0).total :=
  hint44_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (hint_done (by decide +kernel) hint44_0.c0.met))
end PQ.Dsa.neon
