import Proof.Port.Run.Dsa.commit_row87
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes commit_row87.c0 commit_row87.fn (commitRowClaim S mldsa87)
theorem commit_row87.does : Does "fastpq_dsa_commit_row87_portable" { (commitRow T 64 mldsa87).total with sig := (gathered (commitRow T 64 mldsa87).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (commitRow_done (by decide +kernel) commit_row87.c0.met)) commit_row87.found commit_row87.own commit_row87.flat (by kernel_rfl) commit_row87.wf (by decide +kernel)
end PQ.Dsa.Portable
