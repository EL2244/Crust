import Proof.Code.dsa_avx512y
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.avx512y
open Spec.Dsa Lanes Isa
routine key_row44 Code.dsa_avx512y "fastpq_dsa_key_row44_avx512y" (keyRow (x86 8).target 64 mldsa44).sig
lanes key_row44.c0 key_row44.fn (keyRowClaim (x86 8) mldsa44)
theorem key_row44.means : Means Code.dsa_avx512y "fastpq_dsa_key_row44_avx512y" (keyRow (x86 8).target 64 mldsa44).total :=
  key_row44.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (keyRow_done (by decide +kernel) key_row44.c0.met))
end PQ.Dsa.avx512y
