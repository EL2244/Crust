import Proof.Code.dsa_neon
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.neon
open Spec.Dsa Lanes Isa
routine commit_row87 Code.dsa_neon "fastpq_dsa_commit_row87_neon" (commitRow (neon).target 160 mldsa87).sig
lanes commit_row87.c0 commit_row87.fn (commitRowClaim (neon) mldsa87)
theorem commit_row87.means : Means Code.dsa_neon "fastpq_dsa_commit_row87_neon" (commitRow (neon).target 160 mldsa87).total :=
  commit_row87.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (commitRow_done (by decide +kernel) commit_row87.c0.met))
end PQ.Dsa.neon
