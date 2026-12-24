import Ml87.Pingo.Statement
import Ml87.Pingo.Proof.Core.Forges
import Ml87.Pingo.Proof.Core.Ends
import Ml87.Pingo.Proof.Core.Cells
import Ml87.Pingo.Proof.Games
import Ml87.Pingo.Proof.Size
import Ml87.Pingo.Proof.Lifted
import Ml87.Pingo.Proof.Numbers
import Ml87.Pingo.Proof.Rules
import Ml87.Pingo.Proof.LiftSize.Rows
import Ml87.Pingo.Proof.Lists.Teams
import Ml87.Pingo.Proof.Lists.Turns
/-! # Pingo on ML-DSA-87's verifier: the theorems

Names under `_root_.Pingo` and `Common` are those of the copies in `Ml87`, not of their sources. -/
namespace Ml87.Pingo

theorem cellsUniform : CellsUniform := Proof.cellsUniform
theorem cellsMeet : CellsMeet := Proof.cellsMeet
theorem rare : Rare := Proof.rare
theorem startPhase : StartPhase := Proof.startPhase
theorem forges : Forges := Proof.forges
theorem forgerCalls : ForgerCalls := Proof.forgerCalls
theorem rowValues : RowValues := Proof.rowValues
theorem rowWindow : RowWindow := Proof.rowWindow
theorem rowLack : RowLack := Proof.rowLack
theorem rowTail : RowTail := Proof.rowTail
theorem printed : _root_.Pingo.Scores.Printed := _root_.Pingo.Scores.printedHolds
theorem meets : Meets := Proof.meets
theorem fromRotations : FromRotations := Proof.fromRotations
theorem core : Core := Proof.core_of forges rowLack rowTail
theorem inNumbers : InNumbers := Proof.inNumbers
theorem teams : Lists.Teams := Lists.Proof.teams
theorem counts : Lists.Counts := Lists.Proof.counts
theorem pairs : Lists.Pairs := Lists.Proof.pairs
theorem seeds : Lists.Seeds := Lists.Proof.seeds
theorem turns : Lists.Turns := Lists.Proof.turns
theorem onPieces : OnPieces := Proof.onPieces_of core
theorem onTeams : OnTeams := Proof.onTeams_of core teams
theorem onPairs : OnPairs := Proof.onPairs_of core pairs
theorem onPlanes : OnPlanes := Proof.onPlanes_of core
theorem onCover : OnCover := Proof.onCover_of core
theorem onCoverings : OnCoverings := Proof.onCoverings_of core
theorem lifts : Lift.Lifts := Lift.Proof.lifts
theorem liftCalls : Lift.Calls := Lift.Proof.calls
theorem liftTable : Lift.Table := Lift.Size.table
theorem liftKeys : Lift.Keys := Lift.Size.keys
theorem liftShape : Lift.Shape := Lift.Size.shape
theorem liftBest : Lift.Best := Lift.Size.best
theorem hiddenSum : _root_.Pingo.HiddenSum := _root_.Pingo.Game.Ramp.hiddenSum
theorem rampNumbers : RampRows := Proof.rampRows'
theorem lifted : Lifted := Proof.lifted
theorem sameProblem : _root_.Pingo.Ramp.SameProblem := _root_.Pingo.Ramp.Proof.sameProblem
theorem embeds : _root_.Pingo.Ramp.Embeds := Hidden.embeds
theorem onRamp : OnRamp := Proof.onRamp_of core
theorem onLift : OnLift := Proof.onLift_of core

end Ml87.Pingo
