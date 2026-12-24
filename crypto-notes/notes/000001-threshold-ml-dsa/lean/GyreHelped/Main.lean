import GyreHelped.Proof.Wrapped
import GyreHelped.Proof.View
import GyreHelped.Proof.Count
import GyreHelped.Proof.Rare
import GyreHelped.Proof.Widens
import GyreHelped.Proof.Handoff
import GyreHelped.Proof.HandoffPrivate
import GyreHelped.Proof.AheadRange
import GyreHelped.Proof.AheadRounding
import GyreHelped.Proof.Asks
import GyreHelped.Proof.AheadShift
import GyreHelped.Proof.Blame.Sure
import GyreHelped.Proof.Blame.Top
import GyreHelped.Proof.Blame.LazyFinal
import GyreHelped.Proof.Blame.Certifies
import GyreHelped.Proof.Blame.Caught
import GyreHelped.Proof.Blame.SimDone
import GyreHelped.Engine.Proof.CorrectJoin
import GyreHelped.Engine.Proof.Check.Natural
import GyreHelped.Engine.Proof.Check.Sound
import GyreHelped.Engine.Proof.Circuit.Natural
import GyreHelped.Engine.Proof.Key.Counts
import GyreHelped.Engine.Proof.Luck.Holds
import GyreHelped.Engine.Proof.OneLabel
import GyreHelped.Engine.Proof.Joins
import GyreHelped.Engine.Proof.Joined
import GyreHelped.Engine.Proof.Carry.Final
import GyreHelped.Engine.Proof.Carry.Counts
import GyreHelped.Engine.Proof.Invariant
import GyreHelped.Engine.Proof.Bare.Path
import GyreHelped.Engine.Proof.Lazy.Local
import GyreHelped.Engine.Proof.Lazy.Solvers
import GyreHelped.Links.Proof.All
import GyreHelped.Links.Proof.Lazy.Top
import GyreHelped.Links.Proof.Places.Top
import GyreHelped.Links.Proof.Stored
import GyreHelped.Proof.Layer.Reduces
import GyreHelped.Proof.Layer.Closed
import GyreHelped.Proof.Layer.Starts
import GyreHelped.Proof.Layer.Asks
import GyreHelped.Proof.Online.Closed
import GyreHelped.Proof.Layer.Locks
/-! # helped Gyre: the theorems -/
namespace GyreHelped

theorem signs' : Signs := signs
theorem oneLaw' : OneLaw := oneLaw
theorem uniformView' : UniformView := uniformView
theorem rare' : Rare := rare
theorem widens' : Widens := widens
theorem unforgeable' : Unforgeable := unforgeable
theorem unforgeable65' : Unforgeable65 := unforgeable65
theorem handoffPacked' : Handoff.Packed := Handoff.packed_law
theorem handoffCorrect' : Handoff.Correct := Handoff.correct
theorem handoffPrivate' : Handoff.Private := Handoff.private_law
theorem handoffLevels' : Handoff.Levels := Handoff.levels
theorem aheadRange' : Ahead.Range := Ahead.range_holds
theorem handoffLevelsAll' : Handoff.LevelsAll := Handoff.levels_all
theorem handoffOverlap' : Handoff.Overlap := Handoff.overlap
theorem onlineLies' : Online.Lies := Online.lies
theorem onlineStartsFew' : Online.StartsFew := Online.startsFew
theorem onlineUnforgeable' : Online.Unforgeable := Online.unforgeable
theorem lockSum' : Layer.LockSum := Layer.lockSum
theorem aheadRounding' : Ahead.Rounding := Ahead.rounding_holds
theorem asks' : Asks := asks
theorem ahead' : Ahead.Claim := Ahead.claim_holds
theorem blameOneBinding' : Blame.OneBinding := Blame.oneBinding
theorem blameStartsFew' : Blame.StartsFew := Blame.startsFew
theorem blameAsks' : Blame.Asks := Blame.asks
theorem layerReduces' (H : Common.Bytes → Common.Out) (expandA : Common.Rho → Common.Mat) : Layer.Reduces H expandA :=
  Layer.reduces H expandA
theorem layerStartsFew' (H : Common.Bytes → Common.Out) (expandA : Common.Rho → Common.Mat) : Layer.StartsFew H expandA :=
  Layer.startsFew H expandA
theorem layerUnforgeable' : Layer.Unforgeable := Layer.unforgeable
theorem layerUnforgeable65' : Layer.Unforgeable65 := Layer.unforgeable65
theorem blameSoundness' : Blame.Soundness := Blame.soundness
theorem blameCompleteness' : Blame.Completeness := Blame.completeness
theorem layerAsks' (H : Common.Bytes → Common.Out) (expandA : Common.Rho → Common.Mat) : Layer.Asks H expandA :=
  Layer.asks H expandA
theorem blameFalseSumCertifies' : Blame.FalseSumCertifies := Blame.falseSumCertifies
theorem blameFalseShareCertifies' : Blame.FalseShareCertifies := Blame.falseShareCertifies
theorem blameSameRun' : Blame.SameRun := Blame.sameRun
theorem blameFalseSumCaught' : Blame.FalseSumCaught := Blame.falseSumCaught
theorem blameFalseShareCaught' : Blame.FalseShareCaught := Blame.falseShareCaught
theorem blameSimulation' : Blame.Simulation := Blame.simulation
theorem blameUnforgeable' : Blame.Unforgeable := Blame.unforgeable
theorem blameUnforgeable65' : Blame.Unforgeable65 := Blame.unforgeable65
theorem engineCorrect' : Engine.Correct :=
  Engine.correct_of Engine.Check.natural Engine.Circuit.natural Engine.Key.natural Engine.Check.sound
    Engine.Luck.luckBound_holds
theorem engineOneLabel' : Engine.OneLabel := Engine.oneLabel
theorem engineRealizes' : Engine.Realizes :=
  Engine.realizes_of Engine.Luck.luckBound_holds Engine.perRun_holds Engine.counts
theorem engineUnforgeable' : Engine.Unforgeable := Engine.unforgeable_of_realizes engineRealizes'
theorem engineUnforgeable65' : Engine.Unforgeable65 := Engine.unforgeable65_of_realizes engineRealizes'
theorem engineAsks' : Engine.Asks := Engine.asks_of engineRealizes' Engine.Bare.bounded Layer.asks
theorem engineKeyOpened' : Engine.KeyOpened := Engine.keyOpened
theorem cellsSame' : Engine.Lazy.Same := Engine.Lazy.same
theorem cellsReads' : Engine.Lazy.Reads := Engine.Lazy.reads
theorem cellsStarted' : Engine.Lazy.Started := Engine.Lazy.started
theorem cellsSmall' : Engine.Lazy.Small := Engine.Lazy.small
theorem cellsCounted' : Engine.Lazy.Counted := @Engine.Lazy.counted_of cellsSmall'
theorem cellsWhole' : Engine.Lazy.Whole := Engine.Lazy.wholeTable
theorem cellsFigures' : Engine.Lazy.Figures := Engine.Lazy.figures
theorem cellsSolvers' : Engine.Lazy.Solvers := @Engine.Lazy.solvers_of cellsSmall'
theorem cellsShort' : Engine.Lazy.Short := Engine.Lazy.short
theorem cellsSolverFigures' : Engine.Lazy.SolverFigures := Engine.Lazy.solverFigures
theorem cellsUnforgeable' : Engine.Lazy.Unforgeable := Engine.Lazy.unforgeable_of cellsSame' engineRealizes'
theorem cellsUnforgeable65' : Engine.Lazy.Unforgeable65 := Engine.Lazy.unforgeable65_of cellsSame' engineRealizes'
theorem cellsAsks' : Engine.Lazy.Asks := Engine.Lazy.asks_of Layer.asks
theorem linksUnforgeable' : Links.Unforgeable := Links.unforgeable_of Links.linked engineUnforgeable'
theorem linksUnforgeable65' : Links.Unforgeable65 := Links.unforgeable65_of Links.linked engineUnforgeable65'
theorem linksAsks' : Links.Asks := @Links.asks_of Links.keeps' engineAsks'
theorem linksLinked' : Links.Linked := Links.linked
theorem linksDecapsulates' : Links.Decapsulates := Links.decapsulates
theorem linksLazySeeds' : Links.Lazy.SameSeeds := Links.Lazy.sameSeeds
theorem linksLazySeedReads' : Links.Lazy.Seeds := Links.Lazy.seeds
theorem linksLazyNames' : Links.Lazy.SameNames := Links.Lazy.sameNames
theorem linksLazyFewNames' : Links.Lazy.Names := Links.Lazy.names
theorem linksLazyMoves' : Links.Lazy.Moves := Links.Lazy.moves
theorem linksLazyCells' : Links.Lazy.Cells := @Links.Lazy.cells_of cellsReads'
theorem linksLazyStarted' : Links.Lazy.Started := @Links.Lazy.started_of cellsStarted'
theorem linksLazyUnforgeable' : Links.Lazy.Unforgeable := Links.Lazy.unforgeable_of cellsUnforgeable'
theorem linksLazyUnforgeable65' : Links.Lazy.Unforgeable65 := Links.Lazy.unforgeable65_of cellsUnforgeable65'
theorem linksLazyAsks' : Links.Lazy.Asks := @Links.Lazy.asks_of cellsAsks'
theorem linksLazyDecapsulates' : Links.Lazy.Decapsulates := Links.Lazy.decapsulates
theorem linksLazyHeld' : Links.Lazy.Held := Links.Lazy.held
theorem placesSame' : Links.Places.SameKem := Links.Places.sameKem
theorem placesFollows' : Links.Places.Follows := Links.Places.follows
theorem placesCells' : Links.Places.Cells := Links.Places.cells
theorem placesFigures' : Links.Places.Figures := Links.Places.figures
theorem placesStarted' : Links.Places.Started := @Links.Places.started_of cellsStarted'
theorem placesUnforgeable' : Links.Places.Unforgeable := Links.Places.unforgeable_of placesSame' placesFollows' cellsUnforgeable'
theorem placesUnforgeable65' : Links.Places.Unforgeable65 :=
  Links.Places.unforgeable65_of placesSame' placesFollows' cellsUnforgeable65'
theorem placesOneKey' : Links.Places.OneKey := Links.Places.oneKey_of placesSame'
theorem placesEntries' : Links.Places.Entries := Links.Places.entries
theorem placesMoves' : Links.Places.Moves := Links.Places.moves
theorem placesAsks' : Links.Places.Asks := @Links.Places.asks_of cellsAsks'
theorem placesDecapsulates' : Links.Places.Decapsulates := Links.Places.decapsulates
theorem linksWider' : Links.Wider := Links.wider
theorem linksOneKey' : Links.OneKey := Links.oneKey
theorem linksHeldLinked' : Links.HeldLinked := Links.heldLinked
theorem linksHeldUnforgeable' : Links.HeldUnforgeable := Links.heldUnforgeable_of engineUnforgeable'
theorem linksHeldUnforgeable65' : Links.HeldUnforgeable65 := Links.heldUnforgeable65_of engineUnforgeable65'
theorem linksEndsDecapsulate' : Links.EndsDecapsulate := Links.endsDecapsulate
end GyreHelped
