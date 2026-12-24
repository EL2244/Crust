import Proof.Port.Run.Dsa.mask_ntt17
import Proof.Port.DsaTransform
namespace PQ.Dsa.Portable
open Spec.Dsa Lanes Isa
lanes mask_ntt17.c0 mask_ntt17.fn (maskNttClaim S 17)
theorem mask_ntt17.does : Does "fastpq_dsa_mask_ntt17_portable" { (maskNtt T 64 (2 ^ 17)) with sig := (gathered (maskNtt T 64 (2 ^ 17)).sig) } :=
  Portable.does (maskNtt_done (log := 17) (by decide +kernel) mask_ntt17.c0.met) mask_ntt17.found mask_ntt17.own mask_ntt17.flat (by kernel_rfl) mask_ntt17.wf (by decide +kernel)
end PQ.Dsa.Portable
