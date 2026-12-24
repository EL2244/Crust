import Proof.Port.Run.Dsa.pack_eta4
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes pack_eta4.c0 pack_eta4.fn (packEtaClaim 4)
theorem pack_eta4.does : Does "fastpq_dsa_pack_eta4_portable" { (packEta T 64 4).total with sig := (gathered (packEta T 64 4).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (packEta_done (by decide +kernel) pack_eta4.c0.met)) pack_eta4.found pack_eta4.own pack_eta4.flat (by kernel_rfl) pack_eta4.wf (by decide +kernel)
end PQ.Dsa.Portable
