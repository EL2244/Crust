import Graupel.Turns.Whole.Proof.Pass.Agrees
import Graupel.Turns.Whole.Proof.Pass.Join
import Graupel.Turns.Whole.Proof.Pass.Known
import Graupel.Turns.Whole.Proof.Pass.Mirror
import Graupel.Turns.Whole.Proof.Pass.Mus
import Graupel.Turns.Whole.Proof.Pass.Outer
import Graupel.Turns.Whole.Proof.Pass.SignLabel
import Graupel.Turns.Whole.Proof.Pass.SignLock
import Graupel.Turns.Whole.Proof.Pass.SignRows
import Graupel.Turns.Whole.Proof.Pass.SignSet
import Graupel.Turns.Whole.Proof.Pass.SignTokens
import Graupel.Turns.Whole.Proof.Pass.Sums
import Graupel.Turns.Whole.Proof.Pass.Upward
import Graupel.Turns.Whole.Proof.Pass.Waits
/-! # Graupel with tokens: all hops of the proof for the count at a pass -/
namespace Graupel.Turns.Whole.Pass
theorem hops : Hops := ⟨split_holds, outer_holds, mus_holds, mirrors_holds, upward_holds, waits_holds, agrees_holds, fresh_holds,
  relayed_holds, hop5_holds, known_holds, masked_holds, carried_holds, rows_holds, hop12_holds, hop7_holds, hop8_holds,
  hop9_holds, raised_holds, hidden_holds, capped_holds⟩
end Graupel.Turns.Whole.Pass
