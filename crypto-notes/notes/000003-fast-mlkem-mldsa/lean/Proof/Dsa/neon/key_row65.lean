import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine key_row65 Code.dsa_neon "fastpq_dsa_key_row65_neon" (keyRow (neon).target 160 mldsa65).sig
lanes key_row65.c0 key_row65.fn (keyRowClaim (neon) mldsa65)
theorem key_row65.means : Means Code.dsa_neon "fastpq_dsa_key_row65_neon" (keyRow (neon).target 160 mldsa65).total :=
  key_row65.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (keyRow_done (by decide +kernel) key_row65.c0.met))
end PQ.Dsa.neon
