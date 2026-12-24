import Sylvanite.Spec.Leak.Trace
/-!
The events of the library functions. `Prim.f` takes the arguments of `f`; `sz` is a bound on
the bytes of one element and `cl` the trace of cloning one. A function with no entry here is
refused, unless `instrument` lists it as one step of fixed time (`+`, `*`, `&`, `<`, casts, lengths, and the barriers
and the selection `if_top_bit64` of code/ct).
-/
open Aeneas Aeneas.Std
set_option linter.unusedVariables false
set_option linter.dupNamespace false

namespace Sylvanite.Leak

/-- The numbers that an operand shows. -/
class Obs (α : Type) where obs : α → List ℤ
open Obs
instance {t} : Obs (UScalar t) := ⟨fun x => [x.val]⟩
instance {t} : Obs (IScalar t) := ⟨fun x => [x.val]⟩
instance : Obs (core.ops.range.Range Usize) := ⟨fun r => [r.start.val, r.end.val]⟩
instance : Obs (core.ops.range.RangeTo Usize) := ⟨fun r => [r.end.val]⟩
instance : Obs (core.ops.range.RangeFrom Usize) := ⟨fun r => [r.start.val]⟩

/-- `vec![x; n]` tests whether `x` is zero if its type is built from scalars, arrays and tuples. The model shows all of
such an `x`. -/
class Filler (α : Type) where shows : α → List ℤ
instance {t} : Filler (UScalar t) := ⟨obs⟩
instance {t} : Filler (IScalar t) := ⟨obs⟩
instance : Filler Bool := ⟨fun b => [b.toNat]⟩
instance {α n} [Filler α] : Filler (Array α n) := ⟨fun a => a.val.flatMap Filler.shows⟩
instance {α β} [Filler α] [Filler β] : Filler (α × β) := ⟨fun p => Filler.shows p.1 ++ Filler.shows p.2⟩
instance {α} : Filler (alloc.vec.Vec α) := ⟨fun _ => []⟩
/-- For the types that the crates define. -/
@[reducible] def Filler.own (α : Type) : Filler α := ⟨fun _ => []⟩

/-- A declassified entry of a slice. -/
class Word (α : Type) where
  word : α → ℕ
  inj : Function.Injective word
instance {t} : Word (UScalar t) := ⟨UScalar.val, fun _ _ => UScalar.eq_of_val_eq⟩

namespace Prim
def ops (n : ℕ) : Trace := List.replicate n .op

/-! Declassification -/
def sylvanite_ct.public64 (x : U64) : Trace := [.pub [x.val]]
def sylvanite_ct.public_bool (x : Bool) : Trace := [.pub [x.toNat]]
def sylvanite_ct.public_slice {T : Type} [Word T] (x : Slice T) : Trace := [.pub (x.val.map Word.word)]

/-! Operations whose time may depend on operands -/
section
variable {α β γ : Type}
def HDiv.hDiv [HDiv α β γ] [Obs α] [Obs β] (a : α) (b : β) : Trace := [.see (obs a ++ obs b)]
def HMod.hMod [HMod α β γ] [Obs α] [Obs β] (a : α) (b : β) : Trace := [.see (obs a ++ obs b)]
def HShiftLeft.hShiftLeft [HShiftLeft α β γ] [Obs β] (a : α) (b : β) : Trace := [.see (obs b)]
def HShiftRight.hShiftRight [HShiftRight α β γ] [Obs β] (a : α) (b : β) : Trace := [.see (obs b)]
def core.num.U64.rotate_left (x : U64) (s : U32) : Trace := [.see (obs s)]
def core.num.U64.rotate_right (x : U64) (s : U32) : Trace := [.see (obs s)]
def core.num.U32.rotate_left (x : U32) (s : U32) : Trace := [.see (obs s)]
def core.num.U32.rotate_right (x : U32) (s : U32) : Trace := [.see (obs s)]
def U64.checked_mul (a b : U64) : Trace := [.see (obs a ++ obs b)]
def core.num.U64.saturating_add (a b : U64) : Trace := [.see (obs a ++ obs b)]
def core.num.U64.saturating_sub (a b : U64) : Trace := [.see (obs a ++ obs b)]
def core.num.Usize.saturating_sub (a b : Usize) : Trace := [.see (obs a ++ obs b)]
end

/-! The operator `?`. `instrument` (Meta/Instrument.lean) refuses it unless the error keeps its type. -/
def core.result.Result.Insts.CoreOpsTry.branch {T E : Type} : core.result.Result T E → Trace
  | .Ok _ => [.arm 0]
  | .Err _ => [.arm 1]
def core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (T : Type) {E F : Type}
  (inst : core.convert.From F E) (r : core.result.Result core.convert.Infallible E) : Trace := [.op]

/-! Indexing -/
section
variable {T I O : Type}
def Slice.index_usize (v : Slice T) (i : Usize) : Trace := [.see (obs i)]
def Slice.index_mut_usize (v : Slice T) (i : Usize) : Trace := [.see (obs i)]
def Slice.update (v : Slice T) (i : Usize) (x : T) : Trace := [.see (obs i)]
def Array.index_usize {n : Usize} (v : Array T n) (i : Usize) : Trace := [.see (obs i)]
def Array.index_mut_usize {n : Usize} (v : Array T n) (i : Usize) : Trace := [.see (obs i)]
def Array.update {n : Usize} (v : Array T n) (i : Usize) (x : T) : Trace := [.see (obs i)]
def core.slice.Slice.split_at (s : Slice T) (n : Usize) : Trace := [.see (obs n)]
def core.slice.Slice.split_at_mut (s : Slice T) (n : Usize) : Trace := [.see (obs n)]
end
def alloc.vec.Vec.index {T I O : Type} (inst : core.slice.index.SliceIndex I (Slice T) O) [Obs I]
  (v : alloc.vec.Vec T) (i : I) : Trace := [.see (obs i)]
def alloc.vec.Vec.index_mut {T I O : Type} (inst : core.slice.index.SliceIndex I (Slice T) O) [Obs I]
  (v : alloc.vec.Vec T) (i : I) : Trace := [.see (obs i)]
def core.slice.index.Slice.index {T I O : Type} (inst : core.slice.index.SliceIndex I (Slice T) O)
  [Obs I] (v : Slice T) (i : I) : Trace := [.see (obs i)]
def core.slice.index.Slice.index_mut {T I O : Type} (inst : core.slice.index.SliceIndex I (Slice T) O)
  [Obs I] (v : Slice T) (i : I) : Trace := [.see (obs i)]
def core.array.Array.index {T I O : Type} {N : Usize} (inst : core.ops.index.Index (Slice T) I O)
  [Obs I] (a : Array T N) (i : I) : Trace := [.see (obs i)]
def core.array.Array.index_mut {T I O : Type} {N : Usize} (inst : core.ops.index.IndexMut (Slice T) I O)
  [Obs I] (a : Array T N) (i : I) : Trace := [.see (obs i)]

/-! Filling, copying and allocating -/
def Array.repeat {T : Type} (n : Usize) (x : T) : Trace := ops n.val
def core.slice.Slice.copy_from_slice {T : Type} (c : core.marker.Copy T) (s src : Slice T) : Trace :=
  .see [src.val.length] :: ops src.val.length
def core.slice.Slice.reverse {T : Type} (s : Slice T) : Trace := .see [s.val.length] :: ops s.val.length
def core.slice.Slice.fill {T : Type} (c : core.clone.Clone T) (cl : T → Trace) (s : Slice T) (x : T) :
  Trace := (List.replicate s.val.length x).flatMap cl
def core.array.CloneArray.clone {T : Type} {N : Usize} (c : core.clone.Clone T) (cl : T → Trace)
  (a : Array T N) : Trace := a.val.flatMap cl
def alloc.vec.Vec.with_capacity (T : Type) (sz : ℕ) (n : Usize) : Trace := [.alloc (n.val * sz)]
def alloc.vec.Vec.push {T : Type} (sz : ℕ) (v : alloc.vec.Vec T) (x : T) : Trace :=
  [.alloc ((v.val.length + 1) * sz)]
def alloc.vec.from_elem {T : Type} [Filler T] (sz : ℕ) (c : core.clone.Clone T) (cl : T → Trace) (x : T)
  (n : Usize) : Trace := .see (Filler.shows x) :: .alloc (n.val * sz) :: (List.replicate n.val x).flatMap cl
def alloc.vec.Vec.extend_from_slice {T : Type} (sz : ℕ) (c : core.clone.Clone T) (cl : T → Trace)
  (v : alloc.vec.Vec T) (s : Slice T) : Trace :=
  .alloc ((v.val.length + s.val.length) * sz) :: s.val.flatMap cl
def alloc.vec.Vec.resize {T : Type} (sz : ℕ) (c : core.clone.Clone T) (cl : T → Trace)
  (v : alloc.vec.Vec T) (n : Usize) (x : T) : Trace :=
  .see [v.val.length] :: .alloc (n.val * sz) :: (List.replicate (n.val - v.val.length) x).flatMap cl
def alloc.slice.Slice.to_vec {T : Type} (sz : ℕ) (c : core.clone.Clone T) (cl : T → Trace)
  (s : Slice T) : Trace := .alloc (s.val.length * sz) :: s.val.flatMap cl
def alloc.vec.CloneVec.clone {T : Type} (sz : ℕ) (c : core.clone.Clone T) (cl : T → Trace)
  (v : alloc.vec.Vec T) : Trace := .alloc (v.val.length * sz) :: v.val.flatMap cl

end Prim
end Sylvanite.Leak
