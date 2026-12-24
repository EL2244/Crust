import LowerBounds.Certificates.Statement
import LowerBounds.Certificates.Proof.Shares
import LowerBounds.Certificates.Proof.BatchBound
import LowerBounds.Certificates.Proof.Images
import LowerBounds.Certificates.Proof.Noise
/-! # What a judge must read: the theorems -/
namespace LowerBounds.Certificates.Main

theorem sharesConvict : SharesConvict := Certificates.sharesConvict
theorem sharesNameNoOne : SharesNameNoOne := Certificates.sharesNameNoOne
theorem exactThreshold : ExactThreshold := Certificates.exactThreshold
theorem shortString : ShortString := Certificates.shortString
theorem resampled : Resampled := Certificates.resampled
theorem shortStringBits : ShortStringBits := Certificates.shortStringBits
theorem stringLength : StringLength := Certificates.stringLength
theorem emptyString : EmptyString := Certificates.emptyString
theorem longImages : LongImages := Certificates.longImages
theorem longImages65 : LongImages65 := Certificates.longImages65
theorem sharedSample : SharedSample := Certificates.sharedSample
theorem summedVariance : SummedVariance := Certificates.summedVariance
theorem sharedIsWorst : SharedIsWorst := Certificates.sharedIsWorst
theorem growth17 : Growth17 := Certificates.growth17

end LowerBounds.Certificates.Main
