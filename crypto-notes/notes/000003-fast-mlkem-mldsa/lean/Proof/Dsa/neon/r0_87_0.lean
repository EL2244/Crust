import Proof.Dsa.neon.r0_87_0.Lanes0
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
theorem r0_87_0.means : Means Code.dsa_windows "fastpq_dsa_r0_87_neon" (r0 (neon).target 160 mldsa87 5824).total :=
  r0_87_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) r0_87_0.c0.met))
end PQ.Dsa.neon
