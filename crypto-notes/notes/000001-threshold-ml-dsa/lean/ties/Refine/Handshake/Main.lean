import Refine.Handshake.Proof.Game
/-! The tie of the crate chain-handshake. -/
namespace Refine.Handshake

theorem compositeRefines : CompositeRefines := refines_composite
theorem refines : Refines := refines_steps
theorem stockRefines : StockRefines := refines_stock
theorem noEasier : NoEasier := no_easier
theorem codeRunsGame : CodeRunsGame := code_runs_game

end Refine.Handshake
