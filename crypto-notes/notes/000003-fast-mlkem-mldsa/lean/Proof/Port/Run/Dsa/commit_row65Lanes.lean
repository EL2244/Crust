import Proof.Port.Run.Dsa.commit_row65
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes commit_row65.c0 commit_row65.fn (commitRowClaim S mldsa65)
theorem commit_row65.does : Does "fastpq_dsa_commit_row65_portable" { (commitRow T 64 mldsa65).total with sig := (gathered (commitRow T 64 mldsa65).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (commitRow_done (by decide +kernel) commit_row65.c0.met)) commit_row65.found commit_row65.own commit_row65.flat (by kernel_rfl) commit_row65.wf (by decide +kernel)
end PQ.Dsa.Portable
