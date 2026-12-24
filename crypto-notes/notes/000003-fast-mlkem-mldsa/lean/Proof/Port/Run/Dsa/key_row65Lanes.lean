import Proof.Port.Run.Dsa.key_row65
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes key_row65.c0 key_row65.fn (keyRowClaim S mldsa65)
theorem key_row65.does : Does "fastpq_dsa_key_row65_portable" { (keyRow T 64 mldsa65).total with sig := (gathered (keyRow T 64 mldsa65).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (keyRow_done (by decide +kernel) key_row65.c0.met)) key_row65.found key_row65.own key_row65.flat (by kernel_rfl) key_row65.wf (by decide +kernel)
end PQ.Dsa.Portable
