import Ml87.Glaze.Game.Generated.Main
/-! # Glaze at ML-DSA-87: key generation in place of the dealer -/
namespace Ml87.Glaze
open _root_.Glaze

theorem Generated.shifted : Game.Generated.Shifted := Game.Generated.Main.shifted
theorem Generated.picks : Game.Generated.Picks := Game.Generated.Main.picks
theorem Generated.plants : Game.Generated.Plants := Game.Generated.Main.plants
theorem Generated.unforged : Game.Generated.Unforged := Game.Generated.Main.unforged
theorem Generated.closedKeys : Game.Generated.ClosedKeys := Game.Generated.Main.closedKeys
theorem Generated.priced : Game.Generated.Priced := Game.Generated.Main.priced
theorem Generated.factorKeys : Game.Generated.FactorKeys := Game.Generated.Main.factorKeys
theorem Generated.allViews : Game.Generated.AllViews := Game.Generated.Main.allViews
theorem Generated.generationFigure : Game.Generated.GenerationFigure := Game.Generated.Main.generationFigure
theorem Generated.viewsFigure : Game.Generated.ViewsFigure := Game.Generated.Main.viewsFigure
theorem Generated.completes : Game.Generated.Completes := Game.Generated.Main.completes
theorem Generated.signsAfter : Game.Generated.SignsAfter := Game.Generated.Main.signsAfter
theorem Generated.rushes : Game.Generated.Rushes := Game.Generated.Main.rushes
theorem Generated.usurps : Game.Generated.Usurps := Game.Generated.Main.usurps
theorem Generated.served : Game.Generated.Served := Game.Generated.Main.served
theorem Generated.provides : Game.Generated.Provides := Game.Generated.Main.provides
theorem Generated.clientCalls : Game.Generated.ClientCalls := Game.Generated.Main.clientCalls
theorem Generated.solverCalls : Game.Generated.SolverCalls := Game.Generated.Main.solverCalls
theorem Generated.wiredFigure : Game.Generated.WiredFigure := Game.Generated.Main.wiredFigure
theorem Generated.coded : Game.Generated.Coded := Game.Generated.Main.coded
theorem Generated.completesWired : Game.Generated.CompletesWired := Game.Generated.Main.completesWired
theorem Generated.needsSignatures : Game.Generated.NeedsSignatures := Game.Generated.Main.needsSignatures
theorem Generated.engineToCoins : Game.Generated.Engined.ToCoins := Game.Generated.Main.engineToCoins
theorem Generated.wireToCoins : Game.Generated.Engined.ToCoinsW := Game.Generated.Main.wireToCoins
theorem Generated.seals : Game.Generated.Seals := Game.Generated.Main.seals
theorem Generated.unforgedWired : Game.Generated.UnforgedWired := Game.Generated.Main.unforgedWired
theorem Generated.closedWired : Game.Generated.ClosedWired := Game.Generated.Main.closedWired
theorem Generated.onRealMessages : Game.Generated.Engined.OnRealMessages := Game.Generated.Main.onRealMessages
theorem Generated.closedEngine : Game.Generated.Engined.ClosedEngine := Game.Generated.Main.closedEngine
theorem Generated.engineFigure : Game.Generated.Engined.Figure := Game.Generated.Main.engineFigure
theorem Generated.engineNeedsSignatures : Game.Generated.Engined.NeedsSignatures := Game.Generated.Main.engineNeedsSignatures
theorem Generated.readyMet : ∀ ρ ∈ Game.rows, ρ.T < ρ.N → ∀ L, Game.Generated.Ready (ρ.written L) (Game.Generated.tried ρ)
    (Game.Generated.guessed { Game.Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 128) (2 ^ 80) with R := 1 }) := Game.Generated.Main.readyMet

end Ml87.Glaze
