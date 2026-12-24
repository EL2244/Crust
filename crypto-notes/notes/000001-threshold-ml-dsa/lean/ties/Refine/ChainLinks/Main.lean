import Refine.ChainLinks.Proof.Game
/-! The tie of the crate chain-links. -/
namespace Refine.ChainLinks

theorem refines : Claim := claim
theorem frames : Frames := frames_hold
theorem wraps : Wraps := wraps_hold
theorem isGame : IsGame := is_game
theorem codeRunsGame : CodeRunsGame := code_runs

end Refine.ChainLinks
