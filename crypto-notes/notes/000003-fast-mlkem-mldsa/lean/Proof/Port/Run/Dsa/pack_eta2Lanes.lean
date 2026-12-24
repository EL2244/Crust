import Proof.Port.Run.Dsa.pack_eta2
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes pack_eta2.c0 pack_eta2.fn (packEtaClaim 2)
theorem pack_eta2.does : Does "fastpq_dsa_pack_eta2_portable" { (packEta T 64 2).total with sig := (gathered (packEta T 64 2).sig) } :=
  Portable.does (Meaning.total_of (pre_of_plain (by kernel_rfl) _) (packEta_done (by decide +kernel) pack_eta2.c0.met)) pack_eta2.found pack_eta2.own pack_eta2.flat (by kernel_rfl) pack_eta2.wf (by decide +kernel)
end PQ.Dsa.Portable
