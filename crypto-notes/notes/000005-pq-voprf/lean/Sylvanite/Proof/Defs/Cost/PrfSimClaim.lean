import Sylvanite.Spec.Cost.LayerForger
import Sylvanite.Spec.Uc.Claims
import Sylvanite.Spec.Cost.Claims
import Sylvanite.Spec.Final.Data
/-!
Weights for the cost of the Rust simulator of the POPRF game: a step, a hash, a byte hashed and a call for a value.
`prfWeight` gives time, hashes, bytes hashed and calls for values.
-/
namespace Sylvanite.Cost
open Final Model sylvanite_core sylvanite_reduce

/-- The weights of a step, a hash, a byte hashed and a call for a value. -/
structure Weights where (step hash byte value : ℕ)

def Weights.own (k : Weights) : timed.E ⊕ Bytes → ℕ
  | .inl n => k.step * (show ℕ from n)
  | .inr b => k.hash + k.byte * b.length

/-- Time, hashes, bytes hashed, and calls for values. -/
def prfWeight : Fin 4 → Weights := ![⟨1, 1, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

end Sylvanite.Cost
