import Graupel.Turns.Whole.Proof.MirSignAll
import Graupel.Turns.Whole.Proof.MirTop
/-! Graupel with tokens: the ideal game gives no more than the game on single attempts, but for long rows. -/
namespace Graupel.Turns.Whole
theorem mirrors : Mirrors := Mirror.mirrors_of_keeps fun _ _ _ _ G => G.keeps
end Graupel.Turns.Whole
