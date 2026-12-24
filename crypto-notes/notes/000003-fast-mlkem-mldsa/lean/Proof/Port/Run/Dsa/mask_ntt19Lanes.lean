import Proof.Port.Run.Dsa.mask_ntt19
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes mask_ntt19.c0 mask_ntt19.fn (maskNttClaim S 19)
theorem mask_ntt19.does : Does "fastpq_dsa_mask_ntt19_portable" { (maskNtt T 64 (2 ^ 19)) with sig := (gathered (maskNtt T 64 (2 ^ 19)).sig) } :=
  Portable.does (maskNtt_done (log := 19) (by decide +kernel) mask_ntt19.c0.met) mask_ntt19.found mask_ntt19.own mask_ntt19.flat (by kernel_rfl) mask_ntt19.wf (by decide +kernel)
end PQ.Dsa.Portable
