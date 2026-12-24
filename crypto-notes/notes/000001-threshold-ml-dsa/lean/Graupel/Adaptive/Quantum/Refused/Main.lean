import Graupel.Adaptive.Quantum.Refused.Proof
/-! # The top theorems on the adaptive strong forms, when a refused command to reshare counts for nothing -/
namespace Graupel.Adaptive.Strong.Refused
theorem transfers : Transfers := transfers_hold
theorem no_loss : NoLoss := noLoss
theorem kept : Kept := kept_holds
theorem by_points : ByPoints := byPoints
theorem by_hashes : ByHashes := byHashes
end Graupel.Adaptive.Strong.Refused
