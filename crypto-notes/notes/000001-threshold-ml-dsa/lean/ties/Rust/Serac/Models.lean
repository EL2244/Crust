import Rust.Std.Funs
import Rust.Std.Extra.SpareRoom
import Rust.SeedEngineRun.Funs
import Rust.SeedEngineProgram.Funs
/-! # Calls of the standard library and of the crate zeroize that serac makes -/
open Aeneas Aeneas.Std Result

/-- zeroize on a pair clears both parts. -/
def Pair.Insts.ZeroizeZeroize.zeroize {A B : Type} (a : zeroize.Zeroize A) (b : zeroize.Zeroize B) (p : A × B) : Result (A × B) := do
  let x ← a.zeroize p.1
  let y ← b.zeroize p.2
  ok (x, y)
/-- The same on four parts. -/
def TupleABCD.Insts.ZeroizeZeroize.zeroize {A B C D : Type} (a : zeroize.Zeroize A) (b : zeroize.Zeroize B) (c : zeroize.Zeroize C)
    (d : zeroize.Zeroize D) (p : A × B × C × D) : Result (A × B × C × D) := do
  let w ← a.zeroize p.1
  let x ← b.zeroize p.2.1
  let y ← c.zeroize p.2.2.1
  let z ← d.zeroize p.2.2.2
  ok (w, x, y, z)
/-- The room past the end of a vector, at each capacity: writing there leaves the vector as it is. The room is not a Slice, so a call that reads a slice's length or items does not type-check on it. -/
def alloc.vec.Vec.spare_capacity_mut {T : Type} (_ : Type) (v : alloc.vec.Vec T) :
    Result (Rust.SpareRoom T × (Rust.SpareRoom T → alloc.vec.Vec T)) :=
  ok (⟨⟩, fun _ => v)
/-- zeroize on that room returns. It writes zero bytes that no value here shows, so no claim speaks of this wipe. -/
def SliceMaybeUninit.Insts.ZeroizeZeroize.zeroize {Z : Type} (s : Rust.SpareRoom Z) : Result (Rust.SpareRoom Z) := ok s
