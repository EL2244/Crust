import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine commit_row65 Code.dsa_neon "fastpq_dsa_commit_row65_neon" (commitRow (neon).target 160 mldsa65).sig
lanes commit_row65.c0 commit_row65.fn (commitRowClaim (neon) mldsa65)
theorem commit_row65.means : Means Code.dsa_neon "fastpq_dsa_commit_row65_neon" (commitRow (neon).target 160 mldsa65).total :=
  commit_row65.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (commitRow_done (by decide +kernel) commit_row65.c0.met))
end PQ.Dsa.neon
