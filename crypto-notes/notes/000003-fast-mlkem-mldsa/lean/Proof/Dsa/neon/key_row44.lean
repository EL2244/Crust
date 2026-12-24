import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine key_row44 Code.dsa_neon "fastpq_dsa_key_row44_neon" (keyRow (neon).target 160 mldsa44).sig
lanes key_row44.c0 key_row44.fn (keyRowClaim (neon) mldsa44)
theorem key_row44.means : Means Code.dsa_neon "fastpq_dsa_key_row44_neon" (keyRow (neon).target 160 mldsa44).total :=
  key_row44.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (keyRow_done (by decide +kernel) key_row44.c0.met))
end PQ.Dsa.neon
