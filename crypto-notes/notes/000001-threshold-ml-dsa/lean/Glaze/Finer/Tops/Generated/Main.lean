import Glaze.Finer.Game.Generated.Main
/-! # Glaze at ML-DSA-65 with cells of 11 bits: key generation in place of the dealer -/
namespace Glaze.Finer
open _root_.Glaze

theorem Generated.shifted : _root_.Glaze.Game.Generated.Shifted := _root_.Glaze.Game.Generated.Main.shifted
theorem Generated.picks : _root_.Glaze.Game.Generated.Picks := _root_.Glaze.Game.Generated.Main.picks
theorem Generated.plants : _root_.Glaze.Game.Generated.Plants := _root_.Glaze.Game.Generated.Main.plants
theorem Generated.unforged : _root_.Glaze.Game.Generated.Unforged := _root_.Glaze.Game.Generated.Main.unforged
theorem Generated.closedKeys : _root_.Glaze.Game.Generated.ClosedKeys := _root_.Glaze.Game.Generated.Main.closedKeys
theorem Generated.priced : _root_.Glaze.Game.Generated.Priced := _root_.Glaze.Game.Generated.Main.priced
theorem Generated.factorKeys : _root_.Glaze.Game.Generated.FactorKeys := _root_.Glaze.Game.Generated.Main.factorKeys
theorem Generated.allViews : _root_.Glaze.Game.Generated.AllViews := _root_.Glaze.Game.Generated.Main.allViews
theorem Generated.generationFigure : _root_.Glaze.Game.Generated.GenerationFigure := _root_.Glaze.Game.Generated.Main.generationFigure
theorem Generated.viewsFigure : _root_.Glaze.Game.Generated.ViewsFigure := _root_.Glaze.Game.Generated.Main.viewsFigure
theorem Generated.completes : _root_.Glaze.Game.Generated.Completes := _root_.Glaze.Game.Generated.Main.completes
theorem Generated.signsAfter : _root_.Glaze.Game.Generated.SignsAfter := _root_.Glaze.Game.Generated.Main.signsAfter
theorem Generated.rushes : _root_.Glaze.Game.Generated.Rushes := _root_.Glaze.Game.Generated.Main.rushes
theorem Generated.usurps : _root_.Glaze.Game.Generated.Usurps := _root_.Glaze.Game.Generated.Main.usurps
theorem Generated.served : _root_.Glaze.Game.Generated.Served := _root_.Glaze.Game.Generated.Main.served
theorem Generated.provides : _root_.Glaze.Game.Generated.Provides := _root_.Glaze.Game.Generated.Main.provides
theorem Generated.clientCalls : _root_.Glaze.Game.Generated.ClientCalls := _root_.Glaze.Game.Generated.Main.clientCalls
theorem Generated.solverCalls : _root_.Glaze.Game.Generated.SolverCalls := _root_.Glaze.Game.Generated.Main.solverCalls
theorem Generated.wiredFigure : _root_.Glaze.Game.Generated.WiredFigure := _root_.Glaze.Game.Generated.Main.wiredFigure
theorem Generated.coded : _root_.Glaze.Game.Generated.Coded := _root_.Glaze.Game.Generated.Main.coded
theorem Generated.completesWired : _root_.Glaze.Game.Generated.CompletesWired := _root_.Glaze.Game.Generated.Main.completesWired
theorem Generated.needsSignatures : _root_.Glaze.Game.Generated.NeedsSignatures := _root_.Glaze.Game.Generated.Main.needsSignatures
theorem Generated.engineToCoins : _root_.Glaze.Game.Generated.Engined.ToCoins := _root_.Glaze.Game.Generated.Main.engineToCoins
theorem Generated.wireToCoins : _root_.Glaze.Game.Generated.Engined.ToCoinsW := _root_.Glaze.Game.Generated.Main.wireToCoins
theorem Generated.seals : _root_.Glaze.Game.Generated.Seals := _root_.Glaze.Game.Generated.Main.seals
theorem Generated.unforgedWired : _root_.Glaze.Game.Generated.UnforgedWired := _root_.Glaze.Game.Generated.Main.unforgedWired
theorem Generated.closedWired : _root_.Glaze.Game.Generated.ClosedWired := _root_.Glaze.Game.Generated.Main.closedWired
theorem Generated.onRealMessages : _root_.Glaze.Game.Generated.Engined.OnRealMessages := _root_.Glaze.Game.Generated.Main.onRealMessages
theorem Generated.closedEngine : _root_.Glaze.Game.Generated.Engined.ClosedEngine := _root_.Glaze.Game.Generated.Main.closedEngine
theorem Generated.engineFigure : _root_.Glaze.Game.Generated.Engined.Figure := _root_.Glaze.Game.Generated.Main.engineFigure
theorem Generated.engineNeedsSignatures : _root_.Glaze.Game.Generated.Engined.NeedsSignatures := _root_.Glaze.Game.Generated.Main.engineNeedsSignatures
theorem Generated.readyMet : ∀ ρ ∈ _root_.Glaze.Game.rows, ρ.T < ρ.N → ∀ L, _root_.Glaze.Game.Generated.Ready (ρ.written L) (_root_.Glaze.Game.Generated.tried ρ)
    (_root_.Glaze.Game.Generated.guessed { _root_.Glaze.Game.Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 128) (2 ^ 80) with R := 1 }) := _root_.Glaze.Game.Generated.Main.readyMet

end Glaze.Finer
