import Proof.Dsa.avx2.z_87_0.Lanes0
import Proof.Dsa.avx2.z_87_0.Lanes1
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
theorem z_87_0.means : Means Code.dsa_avx2 "fastpq_dsa_z_87_avx2" (z (x86 8).target 64 mldsa87 0).total :=
  z_87_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (z_done (by decide +kernel) z_87_0.c0.met z_87_0.c1.met))
end PQ.Dsa.avx2
