import Glaze.Finer.Game.Proof.Generated.ShiftTop
import Glaze.Finer.Game.Proof.Generated.ShiftArgues
import Glaze.Finer.Game.Proof.Generated.ShiftRealizes
import Glaze.Finer.Game.Proof.Generated.ShiftSessions
import Glaze.Finer.Game.Proof.Generated.ShiftCore
import Glaze.Finer.Game.Proof.Generated.ShiftEnds
import Glaze.Finer.Game.Proof.Generated.PickTop
import Glaze.Finer.Game.Proof.Generated.PlantAgrees
import Glaze.Finer.Game.Proof.Generated.PlantCommits
import Glaze.Finer.Game.Proof.Generated.PlantHides
import Glaze.Finer.Game.Proof.Generated.PlantWrites
import Glaze.Finer.Game.Proof.Generated.PlantMasks
import Glaze.Finer.Game.Proof.Generated.PlantSimulated
import Glaze.Finer.Game.Proof.Generated.AllViews
import Glaze.Finer.Game.Proof.Generated.Top
import Glaze.Finer.Game.Proof.Generated.Factor
import Glaze.Finer.Game.Grid.Main
import Glaze.Finer.Game.Proof.Generated.Runs
import Glaze.Finer.Game.Proof.Generated.SignsAfter
import Glaze.Finer.Game.Proof.Generated.WireService
import Glaze.Finer.Game.Proof.Generated.WireClosed
import Glaze.Finer.Game.Proof.Generated.WireRuns
import Glaze.Finer.Game.Proof.Generated.EngineTop
import Glaze.Finer.Game.Proof.Generated.EngineWitness
import Glaze.Finer.Game.Proof.Generated.WireSeals
import Glaze.Finer.Game.Proof.Generated.WireTop
-- A copy of `Glaze.Game.Generated.Main` for cells of 11 bits and more signers.
/-! # Glaze with key generation: the theorems -/
namespace Glaze.Game.Generated.Main

theorem shifted : Shifted := shiftJoin arguesLate realizesLate filledLate callingLate sessionsLate forgesLate failsLate endsLate
theorem picks : Picks := Generated.picks
theorem plants : Plants := plants_of Plant.costs Plant.agrees Plant.commits Plant.hides Plant.writes Plant.masks Plant.simulated
theorem unforged : Unforged := unforged_of plants picks shifted
theorem closedKeys : ClosedKeys := closedKeys_of unforged
theorem priced : Priced := priced_of gridCost
theorem factorKeys : FactorKeys := factorKeys_of priced closedKeys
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
theorem closedWired : ClosedWired := closedWired_of served provides seals unforged
theorem onRealMessages : Engined.OnRealMessages := Engined.onRealMessages_of wireToCoins unforgedWired
theorem closedEngine : Engined.ClosedEngine := Engined.closedEngine_of wireToCoins closedWired
theorem engineFigure : Engined.Figure := Engined.figure_of wiredFigure
theorem engineNeedsSignatures : Engined.NeedsSignatures := Engined.needsSignatures_of needsSignatures
theorem readyMet : ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L,
    Ready (ρ.written L) (tried ρ) (guessed { Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 128) (2 ^ 80) with R := 1 }) := ready_met

end Glaze.Game.Generated.Main
