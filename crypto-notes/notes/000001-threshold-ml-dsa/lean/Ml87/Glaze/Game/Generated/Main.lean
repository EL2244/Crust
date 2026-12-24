import Ml87.Glaze.Game.Proof.Generated.ShiftTop
import Ml87.Glaze.Game.Proof.Generated.ShiftArgues
import Ml87.Glaze.Game.Proof.Generated.ShiftRealizes
import Ml87.Glaze.Game.Proof.Generated.ShiftSessions
import Ml87.Glaze.Game.Proof.Generated.ShiftCore
import Ml87.Glaze.Game.Proof.Generated.ShiftEnds
import Ml87.Glaze.Game.Proof.Generated.PickTop
import Ml87.Glaze.Game.Proof.Generated.PlantAgrees
import Ml87.Glaze.Game.Proof.Generated.PlantCommits
import Ml87.Glaze.Game.Proof.Generated.PlantHides
import Ml87.Glaze.Game.Proof.Generated.PlantWrites
import Ml87.Glaze.Game.Proof.Generated.PlantMasks
import Ml87.Glaze.Game.Proof.Generated.PlantSimulated
import Ml87.Glaze.Game.Proof.Generated.AllViews
import Ml87.Glaze.Game.Proof.Generated.Top
import Ml87.Glaze.Game.Proof.Generated.Factor
import Ml87.Glaze.Game.Grid.Main
import Ml87.Glaze.Game.Proof.Generated.Runs
import Ml87.Glaze.Game.Proof.Generated.SignsAfter
import Ml87.Glaze.Game.Proof.Generated.WireService
import Ml87.Glaze.Game.Proof.Generated.WireClosed
import Ml87.Glaze.Game.Proof.Generated.WireRuns
import Ml87.Glaze.Game.Proof.Generated.EngineTop
import Ml87.Glaze.Game.Proof.Generated.EngineWitness
import Ml87.Glaze.Game.Proof.Generated.WireSeals
import Ml87.Glaze.Game.Proof.Generated.WireTop
-- A copy of `Glaze.Game.Generated.Main` at the constants of ML-DSA-87.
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
