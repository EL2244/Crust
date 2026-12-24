import KeyMoves.Proof.Top
import KeyMoves.Proof.Kept
import KeyMoves.Proof.Picks
import KeyMoves.Proof.Sizes
import KeyMoves.Proof.Lead
import KeyMoves.Proof.ProgressFirst
import KeyMoves.Proof.ProgressRepair
import KeyMoves.Proof.ProgressLoad
import KeyMoves.Proof.Blame
import KeyMoves.Proof.Signer
import KeyMoves.Proof.Hide
import KeyMoves.Proof.Engine
import KeyMoves.Proof.EngineThrough

/-! # Moves of a key on rows: the theorems -/
namespace KeyMoves.Main

theorem coinsStay : CoinsStay := KeyMoves.coinsStay
theorem runKeys : RunKeys := KeyMoves.runKeys
theorem claimsTrue : ClaimsTrue := KeyMoves.claimsTrue
theorem setupAgrees : SetupAgrees := KeyMoves.setupAgrees
theorem setupHides : SetupHides := KeyMoves.setupHides
theorem worksAgree : WorksAgree := KeyMoves.worksAgree
theorem truePoints : TruePoints := KeyMoves.truePoints
theorem trueShifts : TrueShifts := KeyMoves.trueShifts
theorem movesHide : MovesHide := KeyMoves.movesHide
theorem realizes : Realizes := KeyMoves.realizes
theorem picksExist : PicksExist := KeyMoves.picksExist
theorem notLost : NotLost := KeyMoves.notLost
theorem namesInSetup : NamesInSetup := KeyMoves.namesInSetup
theorem recordComes : RecordComes := KeyMoves.recordComes
theorem firstHeld : FirstHeld := KeyMoves.firstHeld
theorem repairsEnd : RepairsEnd := KeyMoves.repairsEnd
theorem loadEnds : LoadEnds := KeyMoves.loadEnds
theorem nobodyFramed : NobodyFramed := KeyMoves.nobodyFramed
theorem namesInRows : NamesInRows := KeyMoves.namesInRows
theorem rowsCome : RowsCome := KeyMoves.rowsCome
theorem unforgeableMany : UnforgeableMany := KeyMoves.unforgeableMany
theorem unforgeableMoved : UnforgeableMoved := KeyMoves.unforgeableMoved
theorem forgerAllCalls : ForgerAllCalls := KeyMoves.forgerAllCalls
theorem unforgeableServed : OnEngine.UnforgeableServed := OnEngine.unforgeableServed
theorem reductionCalls : OnEngine.ReductionCalls := OnEngine.reductionCalls
theorem gatesOpen : OnEngine.GatesOpen := OnEngine.gatesOpen
theorem namesExist : NamesExist := KeyMoves.namesExist
theorem combSound : CombSound := KeyMoves.combSound
theorem ringsExist : RingsExist := KeyMoves.ringsExist
theorem sizeFigures : SizeFigures := KeyMoves.sizeFigures
theorem designExists : DesignExists := KeyMoves.designExists
theorem layoutFigure : LayoutFigure := KeyMoves.layoutFigure

end KeyMoves.Main
