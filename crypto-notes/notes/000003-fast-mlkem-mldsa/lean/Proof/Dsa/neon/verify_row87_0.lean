import Proof.Dsa.neon.verify_row87_0.Lanes0
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
theorem verify_row87_0.means : Means Code.dsa_neon "fastpq_dsa_verify_row87_neon" (verifyRow (neon).target 160 mldsa87 0).total :=
  verify_row87_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (verifyRow_done (by decide +kernel) verify_row87_0.c0.met))
end PQ.Dsa.neon
