import Sylvanite.Spec.Code.Tokens.View
/-! How the token games pass values to and from the Rust functions. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Tok

abbrev Str := Slice U8

/-- The result of a call; `none` if it panics or does not terminate. -/
def val {α : Type} (x : Result α) : Option α :=
  match x.match with
  | .ok a => some a
  | _ => none

/-- `none` if the list is too long for the machine. -/
def toSlice {α : Type} (l : List α) : Option (Slice α) := if h : l.length ≤ Usize.max then some (.from l h) else none

def toVec (b : Bytes) : Option (alloc.vec.Vec U8) :=
  if h : b.length ≤ Usize.max then some (.from (b.map fun x => ⟨x⟩) (by simpa using h)) else none

/-- Outputs of `digestBytes` bytes each. -/
def toOutputs (l : List Bytes) : Option (alloc.vec.Vec (Array U8 num(digestBytes)#usize)) :=
  (l.mapM fun b : Bytes => if h : b.length = num(digestBytes) then
      some (Array.make num(digestBytes)#usize (b.map fun x => (⟨x⟩ : U8)) (by simpa using h)) else none).bind fun l =>
    if h : l.length ≤ Usize.max then some (.from l h) else none

end Sylvanite.Tok
