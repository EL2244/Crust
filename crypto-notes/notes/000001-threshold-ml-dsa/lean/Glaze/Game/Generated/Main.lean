import Glaze.Game.Proof.Generated.ShiftTop
import Glaze.Game.Proof.Generated.ShiftArgues
import Glaze.Game.Proof.Generated.ShiftRealizes
import Glaze.Game.Proof.Generated.ShiftSessions
import Glaze.Game.Proof.Generated.ShiftCore
import Glaze.Game.Proof.Generated.ShiftEnds
import Glaze.Game.Proof.Generated.ShiftContinuous
import Glaze.Game.Proof.Generated.PickTop
import Glaze.Game.Proof.Generated.PlantAgrees
import Glaze.Game.Proof.Generated.PlantCommits
import Glaze.Game.Proof.Generated.PlantHides
import Glaze.Game.Proof.Generated.PlantWrites
import Glaze.Game.Proof.Generated.PlantMasks
import Glaze.Game.Proof.Generated.PlantSimulated
import Glaze.Game.Proof.Generated.AllViews
import Glaze.Game.Proof.Generated.Top
import Glaze.Game.Proof.Generated.Runs
import Glaze.Game.Proof.Generated.SignsAfter
import Glaze.Game.Proof.Generated.WireService
import Glaze.Game.Proof.Generated.WireClosed
import Glaze.Game.Proof.Generated.WireRuns
import Glaze.Game.Proof.Generated.EngineTop
import Glaze.Game.Proof.Generated.EngineWitness
import Glaze.Game.Proof.Generated.WireSeals
import Glaze.Game.Proof.Generated.WireTop
/-! # Glaze with key generation: the theorems -/
namespace Glaze.Game.Generated.Main

theorem shifted : Shifted := shiftJoin arguesLate realizesLate filledLate callingLate sessionsLate forgesLate failsLate endsLate
theorem shiftedContinuous : ShiftedContinuous :=
  shiftedContinuous_of arguesLate realizesLate filledLate callingLate sessionsLate forgesLate failsLate
theorem picks : Picks := Generated.picks
theorem plants : Plants := plants_of Plant.costs Plant.agrees Plant.commits Plant.hides Plant.writes Plant.masks Plant.simulated
theorem unforged : Unforged := unforged_of plants picks shifted
theorem unforgedContinuous : UnforgedContinuous := unforgedContinuous_of plants picks shiftedContinuous
theorem closedKeys : ClosedKeys := closedKeys_of unforged
theorem closedKeysContinuous : ClosedKeysContinuous := closedKeysContinuous_of unforgedContinuous
theorem allViews : AllViews := Generated.allViews
theorem generationFigure : GenerationFigure := Generated.generationFigure
theorem viewsFigure : ViewsFigure := Generated.viewsFigure
theorem completes : Completes := Generated.completes
theorem signsAfter : SignsAfter := Generated.signsAfter
theorem rushes : Rushes := Generated.rushes
theorem usurps : Usurps := Generated.usurps
theorem served : Served := served_eq
theorem provides : Provides := Generated.provides
theorem clientCalls : ClientCalls := Generated.clientCalls
theorem solverCalls : SolverCalls := solverCalls_of clientCalls
theorem wiredFigure : WiredFigure := Generated.wiredFigure
theorem coded : Coded := Generated.coded
theorem completesWired : CompletesWired := Generated.completesWired
theorem needsSignatures : NeedsSignatures := Generated.needsSignatures
theorem engineToCoins : Engined.ToCoins :=
  Engined.toCoins_of OnEngine.Main.layoutFits OnEngine.Main.redrawGives OnEngine.Main.hasRoom
theorem wireToCoins : Engined.ToCoinsW :=
  Engined.toCoinsW_of OnEngine.Main.layoutFits OnEngine.Main.redrawGives OnEngine.Main.hasRoom
theorem seals : Seals := Generated.seals
theorem unforgedWired : UnforgedWired := unforgedWired_of served provides seals unforged
theorem closedWired : ClosedWired := closedWired_of served provides seals unforged unforgedContinuous
theorem onRealMessages : Engined.OnRealMessages := Engined.onRealMessages_of wireToCoins unforgedWired
theorem closedEngine : Engined.ClosedEngine := Engined.closedEngine_of wireToCoins closedWired
theorem engineFigure : Engined.Figure := Engined.figure_of wiredFigure
theorem engineNeedsSignatures : Engined.NeedsSignatures := Engined.needsSignatures_of needsSignatures
theorem readyMet : ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L,
    Ready (ρ.written L) (tried ρ) (guessed { Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 128) (2 ^ 80) with R := 1 }) := ready_met

end Glaze.Game.Generated.Main
