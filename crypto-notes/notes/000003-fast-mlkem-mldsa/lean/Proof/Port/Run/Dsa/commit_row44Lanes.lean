import Proof.Port.Run.Dsa.commit_row44
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes commit_row44.c0 commit_row44.fn (commitRowClaim S mldsa44)
theorem commit_row44.does : Does "fastpq_dsa_commit_row44_portable" { (commitRow T 64 mldsa44).total with sig := (gathered (commitRow T 64 mldsa44).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (commitRow_done (by decide +kernel) commit_row44.c0.met)) commit_row44.found commit_row44.own commit_row44.flat (by kernel_rfl) commit_row44.wf (by decide +kernel)
end PQ.Dsa.Portable
