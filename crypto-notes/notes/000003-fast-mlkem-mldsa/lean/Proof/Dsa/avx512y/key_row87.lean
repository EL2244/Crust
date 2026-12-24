import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine key_row87 Code.dsa_avx512y "fastpq_dsa_key_row87_avx512y" (keyRow (x86 8).target 64 mldsa87).sig
lanes key_row87.c0 key_row87.fn (keyRowClaim (x86 8) mldsa87)
theorem key_row87.means : Means Code.dsa_avx512y "fastpq_dsa_key_row87_avx512y" (keyRow (x86 8).target 64 mldsa87).total :=
  key_row87.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (keyRow_done (by decide +kernel) key_row87.c0.met))
end PQ.Dsa.avx512y
