import Proof.Dsa.neon.r0_65_0.Lanes0
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
theorem r0_65_0.means : Means Code.dsa_windows "fastpq_dsa_r0_65_neon" (r0 (neon).target 160 mldsa65 4160).total :=
  r0_65_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (r0_done (by decide +kernel) r0_65_0.c0.met))
end PQ.Dsa.neon
