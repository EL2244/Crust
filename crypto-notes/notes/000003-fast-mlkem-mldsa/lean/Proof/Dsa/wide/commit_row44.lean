import Proof.Code.dsa_wide
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.wide
open Spec.Dsa Lanes Isa
routine commit_row44 Code.dsa_wide "fastpq_dsa_commit_row44_wide" (commitRow (neon).target 160 mldsa44).sig
lanes commit_row44.c0 commit_row44.fn (commitRowClaim (neon) mldsa44)
theorem commit_row44.means : Means Code.dsa_wide "fastpq_dsa_commit_row44_wide" (commitRow (neon).target 160 mldsa44).total :=
  commit_row44.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (commitRow_done (by decide +kernel) commit_row44.c0.met))
end PQ.Dsa.wide
