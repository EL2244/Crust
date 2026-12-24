import Refine.GlazeKeygen.Proof.Plays
import Refine.GlazeKeygen.Proof.Reloads
import Refine.GlazeKeygen.Proof.Joined
import Refine.GlazeKeygen.Proof.Game
/-! # The tops of the tie of glaze-keygen -/
namespace Refine.GlazeKeygen.Main
theorem rests : Programs ∧ Bounds := ⟨programs, bounds⟩
theorem rounds : Generates ∧ Relays := ⟨generates, relays⟩
theorem stores : Describes ∧ Loads ∧ Takes := ⟨describes, loads, takes⟩
theorem keys : Feeds := feeds
theorem honest : GoesOn ∧ Ends ∧ Adds := ⟨goesOn, ends, adds⟩
theorem reloading : Reloads := reloads
theorem ready : Plays ∧ Joined := ⟨plays, joined⟩
theorem besideGame : InGame := inGame
end Refine.GlazeKeygen.Main
