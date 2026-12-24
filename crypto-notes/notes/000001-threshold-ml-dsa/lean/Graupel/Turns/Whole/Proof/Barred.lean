import Graupel.Turns.Crew.Proof.BoxTop
import Graupel.Turns.Whole.Proof.BarredMasksExit
import Graupel.Turns.Whole.Proof.BarredNever
import Graupel.Turns.Whole.Proof.BarredOpeners
import Graupel.Turns.Whole.Proof.BarredRandom
/-! # Graupel with tokens: no member goes on with an approval missing -/
namespace Graupel.Turns.Whole.Barred
theorem approvals : Approvals := approvals_of Crew.Sealed.near random_functions by_name masks openers never
end Graupel.Turns.Whole.Barred
