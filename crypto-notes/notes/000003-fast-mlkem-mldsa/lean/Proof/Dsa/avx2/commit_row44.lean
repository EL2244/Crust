import Proof.Code.dsa_avx2
import Proof.Lanes.Command
import Proof.Lanes.Total
import Proof.Dsa.Claims.Rows
namespace PQ.Dsa.avx2
open Spec.Dsa Lanes Isa
routine commit_row44 Code.dsa_avx2 "fastpq_dsa_commit_row44_avx2" (commitRow (x86 8).target 64 mldsa44).sig
lanes commit_row44.c0 commit_row44.fn (commitRowClaim (x86 8) mldsa44)
theorem commit_row44.means : Means Code.dsa_avx2 "fastpq_dsa_commit_row44_avx2" (commitRow (x86 8).target 64 mldsa44).total :=
  commit_row44.routine (F := noCalls) (Meaning.total_of (pre_of_plain (by decide +kernel) _) (commitRow_done (by decide +kernel) commit_row44.c0.met))
end PQ.Dsa.avx2
