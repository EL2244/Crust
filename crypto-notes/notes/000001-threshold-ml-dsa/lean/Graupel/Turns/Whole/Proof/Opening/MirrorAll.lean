import Graupel.Turns.Whole.Proof.MirSignAll
import Graupel.Turns.Whole.Proof.Opening.Mirror
/-! Graupel with tokens, the count at the opening: the ideal game gives no more than the game on single attempts. -/
namespace Graupel.Turns.Whole.Opening
theorem mirrors : Mirrors := Mirror.opening_of_keeps fun _ _ _ _ G => G.keeps
end Graupel.Turns.Whole.Opening
