import Shamir.Protocol.Complete
import Shamir.Protocol.CompleteRare
import Shamir.Protocol.CompleteExact
import Shamir.Protocol.CompleteState
import Shamir.Protocol.CompleteMaterial
import Shamir.Protocol.CompleteClash
/-! The statements of Shamir/Spec/Completeness.lean, from the steps of the proof of Secure. -/
namespace Faest.Shamir

theorem finishes_from (hv : ValueStep) (ha : AgreeStep) (hs : SetupStep) (hc : CoupleStep) : Finishes :=
  finishes_of (stateStep materialStep) (exactStep materialStep (stateStep materialStep)) hv ha hs hc

theorem rarelyStops_from (ho : OffsetStep) (hv : ValueStep) (ha : AgreeStep) (hs : SetupStep) (hc : CoupleStep) : RarelyStops :=
  rarelyStops_of ho hc (stateStep materialStep) (stopStep (stateStep materialStep) (exactStep materialStep (stateStep materialStep)) hv ha hs)

theorem honestNeverClash : HonestNeverClash := honestNeverClash_of (stateStep materialStep)

end Faest.Shamir
