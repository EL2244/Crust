import Packed.Proof

/-! # The packed engine's last check: the theorems -/

namespace Packed.Main

open Packed

theorem distance : Distance := Packed.distance
theorem misses : Misses := Packed.misses
theorem coinMisses : CoinMisses := Packed.coinMisses
theorem flaggedTruth : FlaggedTruth := Packed.flaggedTruth
theorem trueFlags : TrueFlags := Packed.trueFlags
theorem designMisses : DesignMisses := Packed.designMisses
theorem designTruth : DesignTruth := Packed.designTruth
theorem crateSizes : CrateSizes := Packed.crateSizes
theorem trueDegree : TrueDegree := Packed.trueDegree
theorem hides : Hides := Packed.hides
theorem uniform : Uniform := Packed.uniform
theorem shownFits : ShownFits := Packed.shownFits
theorem maskOnto : MaskOnto := Packed.maskOnto
theorem maskHides : MaskHides := Packed.maskHides
theorem maskedTest : MaskedTest := Packed.maskedTest
theorem bitRow : BitRow := Packed.bitRow
theorem bitMask : BitMask := Packed.bitMask
theorem subcodeDistance : SubcodeDistance := Packed.subcodeDistance
theorem subcodeSizes : SubcodeSizes := Packed.subcodeSizes

end Packed.Main
