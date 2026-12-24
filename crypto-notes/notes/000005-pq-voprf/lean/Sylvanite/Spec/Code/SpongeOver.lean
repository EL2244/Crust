import Sylvanite.Spec.Lemmas.Code.SpongeOver
/-!
The states of the code of `sponge.rs` over any function on states: `Absorbing` a message and `Squeezing` its first
block.
-/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.SpongeOver
open Over
open Fips202 hiding mid mid_nil absorb absorbed mid_snoc absorbed_eq
open Hash hiding midW midW_len midW_nil midW_snoc padW padW_short
variable {f : KState → KState}
section
open Shake (set_xorByte cast_up cast_down wordsV_getD rate_words)

/-- `h` has absorbed the message `m`. -/
def Absorbing (f : KState → KState) (h : sponge.Shake256) (m : List Byte) : Prop :=
  wordsV h.s.val = mid f 136 m ∧ h.n.val = m.length % 136

/-- `r` has handed out the first `i` bytes of the first block for `m`. -/
def Squeezing (f : KState → KState) (r : sponge.Shake256Reader) (m : List Byte) (i : ℕ) : Prop :=
  r.n.val = i ∧ wordsV r.s.val = absorbed f 136 0x1f#8 m

end

end Sylvanite.Impl.SpongeOver
