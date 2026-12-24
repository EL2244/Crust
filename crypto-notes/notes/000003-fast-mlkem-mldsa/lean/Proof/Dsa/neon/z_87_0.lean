import Proof.Dsa.neon.z_87_0.Lanes0
import Proof.Dsa.neon.z_87_0.Lanes1
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
theorem z_87_0.means : Means Code.dsa_windows "fastpq_dsa_z_87_neon" (z (neon).target 160 mldsa87 0).total :=
  z_87_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) z_87_0.c0.met z_87_0.c1.met))
end PQ.Dsa.neon
