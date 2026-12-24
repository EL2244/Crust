import Graupel.Keygen.Whole.Proof.Laws.Chains
import Graupel.Keygen.Whole.Proof.Laws.Errors
import Graupel.Keygen.Whole.Proof.Laws.Join
import Graupel.Keygen.Whole.Proof.Laws.Masks
import Graupel.Keygen.Whole.Proof.Laws.Moves
import Graupel.Keygen.Whole.Proof.Laws.Regroup
import Graupel.Keygen.Whole.Proof.Laws.Shifts
import Graupel.Keygen.Whole.Proof.Laws.Spread
import Graupel.Keygen.Whole.Proof.Laws.TailKey
import Graupel.Keygen.Whole.Proof.Laws.TailMatrix
import Graupel.Keygen.Whole.Proof.Laws.TailProducts
import Graupel.Keygen.Whole.Proof.Laws.Tails
import Graupel.Keygen.Whole.Proof.Laws.Tie
import Graupel.Keygen.Whole.Proof.Laws.Valid
/-! # Key generation: the two laws and the tails, with no hypothesis -/
namespace Graupel.Keygen.Whole
theorem all_laws : Laws :=
  laws chains parts3 rounding (onMasks hints splits) (onErrors hints splits splitsSeeds) (shifts moves) (onTie hints splits)
theorem all_tails : Tails := tails (tailSquare spreadSk) (tailProduct spreadOk) tailKey
end Graupel.Keygen.Whole
