import Proof.Port.Run.Dsa.key_row44
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes key_row44.c0 key_row44.fn (keyRowClaim S mldsa44)
theorem key_row44.does : Does "fastpq_dsa_key_row44_portable" { (keyRow T 64 mldsa44).total with sig := (gathered (keyRow T 64 mldsa44).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (keyRow_done (by decide +kernel) key_row44.c0.met)) key_row44.found key_row44.own key_row44.flat (by kernel_rfl) key_row44.wf (by decide +kernel)
end PQ.Dsa.Portable
