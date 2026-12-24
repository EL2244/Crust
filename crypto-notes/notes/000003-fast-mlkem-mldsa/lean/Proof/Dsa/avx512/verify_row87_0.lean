import Proof.Dsa.avx512.verify_row87_0.Lanes0
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
theorem verify_row87_0.means : Means Code.dsa_avx512 "fastpq_dsa_verify_row87_avx512" (verifyRow (x86 16).target 64 mldsa87 0).total :=
  verify_row87_0.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (verifyRow_done (by decide +kernel) verify_row87_0.c0.met))
end PQ.Dsa.avx512
