import Graupel.Adaptive.Keygen.Proof.Plays.Sum
import Graupel.Adaptive.Keygen.Proof.Plays.Others
import Graupel.Adaptive.Keygen.Proof.Plays.Own
/-! # A win in Game is a win in one of the games with one party -/
namespace Graupel.Adaptive.Keygen
/-- Each call keeps the relation between the two games until h falls. -/
theorem Plays.keeps_all {T N h loads D} {E : Evaluator} {F : Primitives E} {c} (fit : Plays.Fit T N h) :
    ∀ x, Plays.Keeps T N h loads D F c x := Plays.keeps Plays.others Plays.own fit
theorem splits : Splits := Plays.splits_of Plays.others Plays.own
end Graupel.Adaptive.Keygen
