import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Funs
/-! # Models by hand for the batches and the key generation of the crate gyre-helped

The class `Streams` holds the calls that leave the translated code beside those of `Ext`: the streams of `hash.rs`, whose type it
leaves open, and ML-KEM. The other definitions move a buffer, clear memory or follow a box. They are trusted as those of `Rust.Std`
are, and all but the two library calls have no test beside Rust. -/
open Aeneas Aeneas.Std Result
namespace gyre_helped

/-- The calls that leave the translated code. -/
class Streams extends Ext where
  Stream : Type
  hash_stream : Slice U8 → Slice (Slice U8) → Result Stream
  hash_uniform : Stream → Result (U32 × Stream)
  hash_squeeze : Stream → Slice U8 → Result (Stream × Slice U8)
  kem_key : Std.Array U8 64#usize → Result (alloc.vec.Vec U8)
  encapsulate : Slice U8 → Std.Array U8 32#usize → Result (Option (alloc.vec.Vec U8 × Std.Array U8 32#usize))
  decapsulate : Std.Array U8 64#usize → Slice U8 → Result (Option (Std.Array U8 32#usize))

section
variable [X : Streams]
abbrev hash.Stream : Type := X.Stream
def hash.stream := X.hash_stream
def hash.uniform := X.hash_uniform
def hash.Stream.squeeze := X.hash_squeeze
def ext.kem_key := X.kem_key
def ext.encapsulate := X.encapsulate
def ext.decapsulate := X.decapsulate
end

/-- make_room moves the entries to a larger buffer and changes none. It panics if the new length overflows. Allocation succeeds. -/
def shows.make_room {T : Type} (_ : core.marker.Copy T) (_ : zeroize.Zeroize T) (v : alloc.vec.Vec T) (more _ : Usize) :
    Result (alloc.vec.Vec T) := do
  let _ ← v.len + more
  ok v

/-- wipe_whole leaves the list empty. -/
def shows.wipe_whole {T : Type} (_ : alloc.vec.Vec T) : Result (alloc.vec.Vec T) := ok (alloc.vec.Vec.new T)

/-- zeroize on a pair clears both parts. -/
def Pair.Insts.ZeroizeZeroize.zeroize {A B : Type} (a : zeroize.Zeroize A) (b : zeroize.Zeroize B) (p : A × B) : Result (A × B) := do
  let x ← a.zeroize p.1
  let y ← b.zeroize p.2
  ok (x, y)

/-- Option::as_deref follows the content. -/
def core.option.Option.as_deref {T U : Type} (inst : core.ops.deref.Deref T U) : Option T → Result (Option U)
  | some x => do let y ← inst.deref x; ok (some y)
  | none => ok none
end gyre_helped
