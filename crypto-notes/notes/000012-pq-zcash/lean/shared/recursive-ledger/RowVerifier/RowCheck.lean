import RowVerifier.Blake3Verifier
import LedgerRules.WholeCircuitCheck
/-! The check of the row inside bytes b. ch, vx, p, L are advice; pc = columns of (label, u) of each row. -/
namespace CompiledCircuits.BlakeRowVerifier
def vars (vx : Nat → Nat → Nat → Nat) (g j i : Nat) : Tm := ap (.var (vx g j i)) []
def check (c : Par) (b : ByteArray) (cap : Nat) (pc : List Nat) (ch : Tm → Bool) (vx : Nat → Nat → Nat → Nat) (p : CompiledCircuits.Prog) (L : Lay) : Bool :=
  let T := tableC b; p.port.map (·.2) == pc && CompiledCircuits.check T cap (stm ch c (vars vx)) (index T).find p L
end CompiledCircuits.BlakeRowVerifier
