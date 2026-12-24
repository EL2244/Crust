import Proof.Code.dsa_avx512
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.avx512
open Spec.Dsa Lanes Isa
routine key_row65 Code.dsa_avx512 "fastpq_dsa_key_row65_avx512" (keyRow (x86 16).target 64 mldsa65).sig
lanes key_row65.c0 key_row65.fn (keyRowClaim (x86 16) mldsa65)
theorem key_row65.means : Means Code.dsa_avx512 "fastpq_dsa_key_row65_avx512" (keyRow (x86 16).target 64 mldsa65).total :=
  key_row65.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (keyRow_done (by decide +kernel) key_row65.c0.met))
end PQ.Dsa.avx512
