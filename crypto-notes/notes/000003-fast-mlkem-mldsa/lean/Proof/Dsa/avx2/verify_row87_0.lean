import Proof.Dsa.avx2.verify_row87_0.Lanes0
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
theorem verify_row87_0.means : Means Code.dsa_avx2 "fastpq_dsa_verify_row87_avx2" (verifyRow (x86 8).target 64 mldsa87 0).total :=
  verify_row87_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (verifyRow_done (by decide +kernel) verify_row87_0.c0.met))
end PQ.Dsa.avx2
