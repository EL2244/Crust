import Graupel.Turns.Whole.Proof.Join
import Graupel.Turns.Whole.Proof.Opening.Later
import Graupel.Turns.Whole.Proof.Opening.NumJoin
import Graupel.Turns.Whole.Proof.Opening.Outer
import Graupel.Turns.Whole.Proof.Opening.Tokens
/-! # Graupel with tokens, the count at the opening: all hops -/
namespace Graupel.Turns.Whole.Opening
open Graupel.Proof Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
theorem hops_of (m : Mirrors) : Hops :=
  ⟨outer_holds, mus, m, through, simulated, Tokens.through, Up.Tokens.Held.relayed, Up.Tokens.Held.simulated,
    Up.Tokens.Held.through, Sign.Tokens.Listed.carried, Sign.Tokens.Listed.flagged, Sign.Tokens.through⟩
theorem unforgeable_of_mirrors (m : Mirrors) : Unforgeable := unforgeable_of (hops_of m)
end Graupel.Turns.Whole.Opening
