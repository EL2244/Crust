import Pingo.Statement
import Pingo.Game.Solvers
import Pingo.Game.Stock
import Pingo.Game.Numbers
import Pingo.Game.Ramp.Continuous
import Pingo.Game.Join
import Pingo.Game.Wire.Top
import Pingo.Game.Inner.Top
import Pingo.Scores.Main
import JointTest.Main
import JointTest.Nonce.Main
import Pingo.Game.Sized
import Pingo.Scores.Twist.Main
import Pingo.Game.Looped
import Pingo.Game.Honest.All
import Pingo.Game.Honest.Exact
import Pingo.Game.Engine.Run
import Pingo.Game.Written
import Pingo.Game.Contents.Top
import Pingo.Game.Engine.RunRoots
import Pingo.Game.Honest.Refusals
/-! # Pingo: the theorems on the whole game -/
namespace Pingo
theorem stockKey : StockKey := Game.stockKey
theorem twoParts : TwoParts := Game.twoParts
theorem freePart : FreePart := Game.freePart
theorem rowLoss : RowLoss := Game.rowLoss
theorem wholeBound : WholeBound := Game.wholeBound
theorem noAdvantage : NoAdvantage := Game.noAdvantage
theorem wideBound : WideBound := Game.wideBound

theorem hiddenSum : HiddenSum := Game.Ramp.hiddenSum
theorem rampRows : RampRows := Game.Ramp.rampRows
theorem rampKey : RampKey := Game.Ramp.rampKey
theorem rampKeyContinuous : RampKeyContinuous := Game.Ramp.rampKeyContinuous
theorem middle : Middle := Game.middle_of Game.wireHop Game.wireCounts Game.innerHops
theorem exactDrawn : ExactDrawn := Game.exactDrawn
theorem middleDrawn : MiddleDrawn := Game.middleDrawn_of Game.wireHop Game.wireCounts Game.innerHops
theorem reductionCalls : ReductionCalls := Game.reductionCalls
theorem toKeyOnly : ToKeyOnly := Game.toKeyOnly_of middle reductionCalls Scores.meets JointTest.forges JointTest.goodMatrices
theorem unforgeable : Unforgeable := Game.unforgeable_of toKeyOnly JointTest.ends
theorem unforgeableStock : UnforgeableStock := Game.unforgeableStock_of unforgeable JointTest.ends
theorem unforgeableRamp : UnforgeableRamp := Game.Ramp.unforgeableRamp toKeyOnly
theorem unforgeableContinuous : UnforgeableContinuous := Game.Ramp.unforgeableContinuous toKeyOnly
theorem forgeryInNumbers : ForgeryInNumbers := Game.forgeryInNumbers_of unforgeable
theorem keyOnlyInNumbers : KeyOnlyInNumbers := Game.keyOnlyInNumbers_of toKeyOnly
theorem withEngine : WithEngine := Game.Engine.withEngine
theorem relayCounts : RelayCounts := Game.Engine.relayCounts
theorem engineFigure : EngineFigure := Game.Engine.engineFigure
theorem engineAtCaps : EngineAtCaps := Game.Engine.engineAtCaps
theorem wholeToKeyOnly : WholeToKeyOnly := Game.Engine.wholeToKeyOnly_of toKeyOnly
theorem wholeStock : WholeStock := Game.Engine.wholeStock_of unforgeableStock
theorem wholeInNumbers : WholeInNumbers := Game.Engine.wholeInNumbers_of keyOnlyInNumbers
theorem sized : Sized := Game.sized_of keyOnlyInNumbers
theorem rampSized : RampSized := Game.rampSized_of sized Scores.printedHolds
theorem stockSized : StockSized := Game.stockSized_of sized Scores.printedHolds
theorem closedEnds : ClosedEnds := Game.Looped.closedEnds
theorem covers : Covers := Game.Looped.covers
theorem depthsHold : Depths := Game.Looped.depthsHold
theorem loopedMeets : LoopedMeets := Game.Looped.loopedMeets
theorem recast : Recast := Game.Looped.recast
theorem loopedCalls : LoopedCalls := Game.Looped.loopedCalls_of reductionCalls
theorem toKeyOnlyLooped : ToKeyOnlyLooped := Game.Looped.toKeyOnlyLooped_of middle reductionCalls
theorem stockLooped : StockLooped := Game.Looped.stockLooped_of toKeyOnlyLooped
theorem loopedInNumbers : LoopedInNumbers := Game.Looped.loopedInNumbers_of toKeyOnlyLooped
theorem honestCompletes : Honest.Completes := Honest.completes
theorem honestRefuses : Honest.Refuses := Honest.refuses
theorem honestTables : Honest.Tables := Honest.tables
theorem honestUnbroken : Honest.Unbroken := Honest.unbroken
theorem honestRowsRoomy : Honest.RowsRoomy := Honest.rowsRoomy
theorem honestExactDraws : Honest.ExactDraws := Honest.exactDraws
theorem honestProperDeals : Honest.ProperDeals := Honest.properDeals
theorem honestStockDeals : Honest.StockDeals := Honest.stockDeals
theorem honestStockUnbroken : Honest.StockUnbroken := Honest.stockUnbroken
theorem enginePasses : EnginePasses := Game.Engine.enginePasses
theorem arithExists : ArithExists := Game.Engine.arithExists
theorem loopedLack : LoopedLack := Game.Written.loopedLack
theorem keptRate : KeptRate := Game.Written.keptRate
theorem sizedLooped : SizedLooped := Game.Written.sizedLooped_of toKeyOnlyLooped
theorem wholeLooped : WholeLooped := Game.Written.wholeLooped_of sizedLooped
theorem rampLooped : RampLooped := Game.Written.rampLooped_of wholeLooped Scores.printedHolds
theorem continuousLooped : ContinuousLooped := Game.Written.continuousLooped_of wholeLooped Scores.printedHolds
theorem stockLoopedSized : StockLoopedSized := Game.Written.stockLoopedSized_of wholeLooped Scores.printedHolds
namespace Contents
theorem stronger : Stronger := Game.Contents.stronger
theorem middle : Middle := Game.Contents.middle
theorem toKeyOnly : ToKeyOnly := Game.Contents.toKeyOnly
theorem withEngine : WithEngine := Game.Contents.withEngine
theorem wholeToKeyOnly : WholeToKeyOnly := Game.Contents.wholeToKeyOnly
theorem sized : Sized := Game.Contents.sized
theorem rampSized : RampSized := Game.Contents.rampSized
theorem stockSized : StockSized := Game.Contents.stockSized
theorem toKeyOnlyLooped : ToKeyOnlyLooped := Game.Contents.toKeyOnlyLooped
theorem sizedLooped : SizedLooped := Game.Contents.sizedLooped
theorem wholeLooped : WholeLooped := Game.Contents.wholeLooped
theorem rampLooped : RampLooped := Game.Contents.rampLooped
theorem continuousLooped : ContinuousLooped := Game.Contents.continuousLooped
theorem stockLoopedSized : StockLoopedSized := Game.Contents.stockLoopedSized
end Contents
theorem engineChance : EngineChance := Game.Engine.engineChance
theorem engineRoots : EngineRoots := Game.Engine.engineRoots
theorem coinsAgree : CoinsAgree := Game.Engine.coinsAgree
theorem solverCalls : SolverCalls :=
  ⟨fun Γ κ C h _ _ N row c => JointTest.forgerCalls _ ⟨N.a, N.r, 2 ^ 18⟩ _ _ _
    (reductionCalls Γ C h _ _ _ row (relayCounts Γ κ C _ N c)), fun N _ _ _ => by
    simp only [Budget.calls, Budget.relayed]; omega⟩
theorem solverCallsLooped : SolverCallsLooped := fun Γ κ C h some A N k n row c =>
  ⟨Game.counted (solverCalls.1 Γ κ C h some A N row c),
    Game.counted (loopedCalls Γ C h some _ N.relayed _ k n row (relayCounts Γ κ C A N c))⟩
theorem publishedPrice : PublishedPrice := Game.publishedPrice
theorem honestEntriesFail : Honest.EntriesFail := Honest.entriesFail
theorem honestVaultRefuses : Honest.VaultRefuses := Honest.vaultRefuses
theorem honestOverlong : Honest.Overlong := Honest.overlong
theorem honestAllWindows : Honest.AllWindows := Honest.allWindows
theorem honestFirstWindow : Honest.FirstWindow := Honest.firstWindow
end Pingo
