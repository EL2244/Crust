import Meta.Num
import Sylvanite.Gen.T.Fp
/-!
Vocabulary for erase.rs: `each`, which applies a function to every entry of a vector, and `zeroF`, the field element
whose words are all zero.
-/
open Aeneas Aeneas.Std sylvanite_core Result

namespace Sylvanite.Impl.Api

/-- `f` applied to every entry. -/
def each {α β} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β := .from (v.val.map f) (by simp)

/-- The field element whose words are all zero. -/
def zeroF : fp.Fp num(limbs)#usize := ⟨Array.repeat num(limbs)#usize 0#u32⟩

end Sylvanite.Impl.Api
