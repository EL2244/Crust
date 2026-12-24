import Pingo.Game.Contents.Wire
import Pingo.Game.Contents.Engine
import Pingo.Game.Contents.Stronger
import Pingo.Game.Contents.Join
import Pingo.Game.Written
import Pingo.Game.Inner.Top
import Pingo.Scores.Twist.Main
import JointTest.Main
import JointTest.Nonce.Main

/-! # Pingo: the claims on forgery, counted at complete contents -/
namespace Pingo.Game.Contents

theorem middle : Contents.Middle := middleAt_of wireHop wireCounts innerHops
theorem toKeyOnly : Contents.ToKeyOnly := toKeyOnlyAt_of middle reductionCalls Scores.meets JointTest.forges JointTest.goodMatrices
theorem wholeToKeyOnly : Contents.WholeToKeyOnly := wholeToKeyOnlyAt_of withEngine toKeyOnly
theorem sized : Contents.Sized := sizedAt_of (keyOnlyInNumbersAt_of toKeyOnly)
theorem rampSized : Contents.RampSized := rampSizedAt_of withEngine sized Scores.printedHolds
theorem stockSized : Contents.StockSized := stockSizedAt_of withEngine sized Scores.printedHolds
/-- The same for the forms with the loop. -/
example : open Pingo.Contents in let φ := Pingo.forgery; let ψ : WholeChance := fun _ κ => κ.forgery
  ToKeyOnlyLoopedAt φ = Pingo.ToKeyOnlyLooped ∧ SizedLoopedAt φ = Pingo.SizedLooped ∧ WholeLoopedAt ψ = Pingo.WholeLooped ∧
  RampLoopedAt ψ = Pingo.RampLooped ∧ ContinuousLoopedAt ψ = Pingo.ContinuousLooped ∧ StockLoopedSizedAt ψ = Pingo.StockLoopedSized := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem toKeyOnlyLooped : Contents.ToKeyOnlyLooped := Looped.toKeyOnlyLoopedAt_of middle reductionCalls
theorem sizedLooped : Contents.SizedLooped := Written.sizedLoopedAt_of toKeyOnlyLooped
theorem wholeLooped : Contents.WholeLooped := Written.wholeLoopedAt_of withEngine sizedLooped
theorem rampLooped : Contents.RampLooped := Written.rampLoopedAt_of wholeLooped Scores.printedHolds
theorem continuousLooped : Contents.ContinuousLooped := Written.continuousLoopedAt_of wholeLooped Scores.printedHolds
theorem stockLoopedSized : Contents.StockLoopedSized := Written.stockLoopedSizedAt_of wholeLooped Scores.printedHolds
end Pingo.Game.Contents
