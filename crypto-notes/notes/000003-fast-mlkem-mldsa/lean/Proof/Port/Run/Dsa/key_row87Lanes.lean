import Proof.Port.Run.Dsa.key_row87
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes key_row87.c0 key_row87.fn (keyRowClaim S mldsa87)
theorem key_row87.does : Does "fastpq_dsa_key_row87_portable" { (keyRow T 64 mldsa87).total with sig := (gathered (keyRow T 64 mldsa87).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (keyRow_done (by decide +kernel) key_row87.c0.met)) key_row87.found key_row87.own key_row87.flat (by kernel_rfl) key_row87.wf (by decide +kernel)
end PQ.Dsa.Portable
