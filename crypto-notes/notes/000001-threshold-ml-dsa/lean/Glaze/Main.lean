import Glaze.Proof.CombLaw
import Glaze.Proof.LatentLaw
import Glaze.Proof.Cheaters
import Glaze.Proof.Larger
import Glaze.Proof.OneView
import Glaze.Proof.Masked
import Glaze.Proof.KeyCheck
import Glaze.Proof.Release
import Glaze.Proof.Ratio
import Glaze.Proof.Lack
import Glaze.Proof.LackConvex
import Glaze.Proof.MeanLack
import Glaze.Proof.CombTable
import Glaze.Proof.JoinedOf
import Glaze.Proof.Chain
import Glaze.Proof.NoAdvantage
/-! # Glaze: the theorems -/
namespace Glaze

theorem combLaw' : CombLaw := combLaw
theorem comb' : Comb := comb
theorem latentLaw' : LatentLaw := latentLaw
theorem ditherLink' : DitherLink := ditherLink
theorem polar' : Polar := polar
theorem sphereInvariant' : SphereInvariant := sphereInvariant
theorem latentForced' : LatentForced := latentForced
theorem forcedDirection' : ForcedDirection := forcedDirection
theorem forcedScore' : ForcedScore := forcedScore
theorem relation' : Relation := relation
theorem excessMean' : ExcessMean := excessMean
theorem topRadius' : TopRadius := topRadius
theorem cheaters' : Cheaters := cheaters
theorem largerRests' : LargerRests := Proof.largerRests
theorem ring' : Ring := Proof.ring
theorem ringExact' : RingExact := Proof.ringExact
theorem masked' : Masked := Proof.masked
theorem trueTotal' : TrueTotal := Proof.trueTotal
theorem oneView' : OneView := Proof.oneView
theorem trueTotalChance' : TrueTotalChance := Proof.trueTotalChance
theorem manyPools' : ManyPools := Proof.manyPools
theorem cheatersTotal' : CheatersTotal := Proof.cheatersTotal
theorem provedTotal' : ProvedTotal := Proof.provedTotal
theorem keyCheck' : KeyCheck := Proof.keyCheck
theorem checkedDither' : CheckedDither := Proof.checkedDither
theorem release' : Release := Proof.release
theorem ratio' : Ratio := Proof.ratio
theorem oneAttempt' : OneAttempt := Proof.oneAttempt
theorem lack' : Lack := Proof.lack
theorem lackConvex' : LackConvex := Proof.lackConvex
theorem meanLack' : MeanLack := Proof.meanLack
theorem combFigures' : CombFigures := Proof.combFigures
theorem checkedRelease' : CheckedRelease := Proof.checkedRelease_of Proof.combFigures
theorem combConvex' : CombConvex := Proof.combConvex_of Proof.combFigures Proof.lackConvex
theorem moment' : Moment := Proof.moment
theorem product' : Product := Proof.product
theorem chain' : Chain := Proof.chain
theorem chainSampled' : ChainSampled := Proof.chainSampled
theorem loss' : Loss := Proof.loss
theorem smallTerms' : SmallTerms := Proof.smallTerms
theorem noAdvantage' : NoAdvantage := Proof.noAdvantage
end Glaze
