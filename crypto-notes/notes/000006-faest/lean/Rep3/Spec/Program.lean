import Faest.Spec.GF
import Faest.Spec.Prob
/-! # Programs of the box -/
namespace Faest.Rep3

abbrev Party := Fin 3

structure Output where
  /-- the values opened to all members, one after the other -/
  opened : Bits
  /-- the values opened to single members -/
  given : Party → Bits

/-- What one member learns: the opened values and its private output. -/
abbrev Result := Bits × Bits

def Output.to (o : Output) (i : Party) : Result := (o.opened, o.given i)

/-- The box shows the adversary all stages at once, so only the function that a program computes matters. -/
structure Program where
  inputs : Party → Nat
  coins : Nat
  run : ((i : Party) → BitVec (inputs i)) → BitVec coins → Output

end Faest.Rep3
