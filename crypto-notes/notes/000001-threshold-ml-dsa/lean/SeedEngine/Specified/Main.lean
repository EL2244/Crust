import SeedEngine.Specified.Statement
import SeedEngine.Specified.Proof.RealClosed
import SeedEngine.Specified.Proof.JoinClosed
import SeedEngine.Specified.Proof.JoinCalls
import SeedEngine.Specified.Proof.JoinCallsSet
import SeedEngine.Specified.Proof.JoinUse
import SeedEngine.Specified.Proof.JoinPrice
import SeedEngine.Specified.Proof.JoinSize
import SeedEngine.Specified.Proof.CipherSizedClosed
import SeedEngine.Specified.Proof.CipherSizedFigures
import SeedEngine.Specified.Proof.CipherSpares
import SeedEngine.Specified.Proof.RealCounts
import SeedEngine.Specified.Proof.RealCountsLayer
import SeedEngine.Specified.Proof.Dealer
import SeedEngine.Specified.Proof.DealerCalls
import SeedEngine.Specified.Proof.Strings
import SeedEngine.Specified.Proof.StringsTimed
import SeedEngine.Specified.Proof.ClockCovers
import SeedEngine.Specified.Proof.WorkReads
import SeedEngine.Specified.Proof.WorkCountsGap
import SeedEngine.Specified.Proof.WorkCountsActs
import SeedEngine.Specified.Proof.WorkCountsSide
import SeedEngine.Specified.Proof.WorkBlind
import SeedEngine.Specified.Proof.Carry

/-! # The engine on seeds as specified: the theorems -/
namespace SeedEngine.Specified

theorem realizes : Realizes := Proof.realizes
theorem realizesUnkeyed : RealizesUnkeyed := Proof.realizesUnkeyed
theorem queries : Queries := Proof.queries
theorem timeCovers : TimeCovers := Proof.timeCovers
theorem toPlain : ToPlain := Proof.toPlain
theorem fromPlain : FromPlain := Proof.fromPlain
theorem layerKeeps : LayerKeeps := Proof.layerKeeps
theorem dealerFresh : DealtFresh := Proof.dealtFresh
theorem dealtCalls : DealtCalls := Proof.dealtCalls
theorem onStep : OnStep := Proof.onStep
theorem byUse : ByUse := Proof.byUse
theorem whole : Whole := Proof.whole
theorem wholeOracle : WholeOracle := Proof.wholeOracle
theorem priceAtSize : PriceAtSize := Proof.priceAtSize
theorem wholeAtSize : WholeAtSize := Proof.wholeAtSize
theorem setCalls : SetCalls := Proof.setCalls
theorem formCalls : FormCalls := Proof.formCalls
theorem aboveCalls : AboveCalls := Proof.aboveCalls
theorem beneathKeeps : BeneathKeeps := Proof.beneathKeeps
theorem goalPlain : GoalPlain := Proof.goalPlain Proof.fromPlain
theorem layerPrice : LayerPrice := Proof.layerPrice
theorem handsOn : HandsOn := Proof.handsOn
theorem inBlocksRead : InBlocksRead := Proof.inBlocksRead
theorem capKept : CapKept := Proof.capKept
theorem byBlocks : ByBlocks := Proof.byBlocks
theorem wholeBlocks : WholeBlocks := Proof.wholeBlocks
theorem blockCalls : BlockCalls := Proof.blockCalls
theorem refusedFew : Refusals := Proof.refusals
theorem spareBlocks : SpareBlocks := Proof.spareBlocks
theorem joinedRules : JoinedRules := Proof.joinedRules
theorem namePriced : NamePriced := Proof.namePriced
theorem blockFigures : BlockFigures := Proof.blockFigures
theorem bySize : BySize := Proof.bySize
theorem wholeSize : WholeSize := Proof.wholeSize
theorem sizeCalls : SizeCalls := Proof.sizeCalls
theorem sizePriced : SizePriced := Proof.sizePriced
theorem squaresSum : SquaresSum := Proof.squaresSum
theorem sizeFigures : SizeFigures := Proof.sizeFigures
theorem seedFigures : SeedFigures := Proof.seedFigures
theorem sizeAtSize : SizeAtSize := Proof.sizeAtSize
theorem even : Even := Proof.even
theorem nearly : Nearly := Proof.nearly
theorem runsOut : RunsOut := Proof.runsOut
theorem followed : Followed := Proof.followed
theorem sparedOne : Spared := Proof.spared'
theorem sparedAll : SparedAll := Proof.sparedAll
theorem nearlyTimed : NearlyTimed := Proof.nearlyTimed
theorem sparedTimed : SparedTimed := Proof.sparedTimed
theorem coded : Coded := Proof.coded
theorem stringFigures : StringFigures := Proof.stringFigures
theorem tableReads : TableReads := Proof.tableReads
theorem streamReads : StreamReads := Proof.streamReads
theorem gapOnce : GapOnce := Proof.gapOnce
theorem fewActs : FewActs := Proof.fewActs
theorem simulatedCalls : SimulatedCalls := Proof.simulatedCalls
theorem ownSide : OwnSide := Proof.ownSide
theorem blind : Blind := Proof.blind

end SeedEngine.Specified
