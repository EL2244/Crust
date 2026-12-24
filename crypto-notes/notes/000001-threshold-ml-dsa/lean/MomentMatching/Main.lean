import MomentMatching.Proof.Floor
import MomentMatching.Proof.MaskedSum
import MomentMatching.Proof.Masks
import MomentMatching.Proof.OneFlag
import MomentMatching.Proof.ShareLength
/-! # Local rejection under masks: the theorems -/
namespace MomentMatching

theorem maskedSum : MaskedSum := Proof.maskedSum_holds

theorem oneFlag : OneFlag := Proof.oneFlag_holds

theorem masks : Masks := Proof.masks_holds

theorem floor : Floor := Proof.floor_holds

theorem floorSlope : FloorSlope := Proof.floorSlope_holds

theorem shareLength : ShareLength := Proof.Shares.shareLength_holds

end MomentMatching
