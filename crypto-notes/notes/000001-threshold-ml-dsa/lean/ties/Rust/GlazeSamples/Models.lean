import Rust.Std.Funs
/-! # Vec::reserve_exact -/
open Aeneas Aeneas.Std Result
namespace glaze_lasting_samples

/-- reserve_exact changes no item. It fails where reserve fails. -/
def alloc.vec.Vec.reserve_exact {T : Type} (A : Type) (v : _root_.Aeneas.Std.alloc.vec.Vec T) (n : Usize) : Result (_root_.Aeneas.Std.alloc.vec.Vec T) :=
  _root_.alloc.vec.Vec.reserve A v n

end glaze_lasting_samples
