import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Funs
/-! # The hashes of bound sessions, as calls that leave the translated code

The class adds the five functions of labels/bound.rs to the outside calls of the first translation. Rust.RimeWiderBoundHash holds
their bodies. -/
open Aeneas Aeneas.Std Result
namespace rime_wider

/-- The calls that leave the translated code. -/
class Bound extends Ext where
  bound_offer : Array U8 64#usize → U16 → Array U8 32#usize → Array U8 16#usize → Array U8 48#usize →
    Result (wipe.Wiped (Array U8 112#usize))
  bound_token : Array U8 64#usize → U16 → Array U8 64#usize → U64 → Slice U8 → Array U8 48#usize →
    Result (wipe.Wiped (Array U8 64#usize))
  bound_session : Array U8 64#usize → Array U8 64#usize → U64 → Slice U8 → Slice U8 → Slice U8 → Result (Array U8 64#usize)
  bound_gate : Array U8 32#usize → Array U8 64#usize → U16 → U16 → Result (wipe.Wiped (Array U8 32#usize))
  bound_cover : Array U8 64#usize → U16 → U16 → Slice U8 → Result (wipe.Wiped (Array U8 48#usize))

variable [X : Bound]
def labels.bound.offer := X.bound_offer
def labels.bound.token := X.bound_token
def labels.bound.session := X.bound_session
def labels.bound.gate := X.bound_gate
def labels.bound.cover := X.bound_cover
end rime_wider
