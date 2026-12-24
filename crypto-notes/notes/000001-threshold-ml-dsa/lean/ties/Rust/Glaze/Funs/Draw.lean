-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::draw::absorb_inputs]:
    Source: 'glaze/core/src/draw.rs' -/
def _root_.glaze.draw.absorb_inputs
  (x : mldsa.keccak.Xof) (inputs : Slice (Slice Std.U8)) («from» : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let i := Slice.len inputs
  if «from» < i
  then
    let s ← Slice.index_usize inputs «from»
    let _ ← Slice.index_usize inputs «from»
    let x1 ← mldsa.keccak.Xof.absorb_string x s
    let i1 ← «from» + 1#usize
    draw.absorb_inputs x1 inputs i1
  else ok x
partial_fixpoint

/-- [glaze::draw::labelled]:
    Source: 'glaze/core/src/draw.rs' -/
def _root_.glaze.draw.labelled
  (label : Str) (inputs : Slice (Slice Std.U8)) : Result mldsa.keccak.Xof := do
  let s ← core.str.Str.as_bytes label
  let x ← mldsa.keccak.Xof.labelled s
  draw.absorb_inputs x inputs 0#usize

/-- [glaze::draw::{glaze::draw::Draw}::u64]:
    Source: 'glaze/core/src/draw.rs' -/
def _root_.glaze.draw.Draw.u64 (self : draw.Draw) : Result (Std.U64 × draw.Draw) := do
  let b := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (s1, s2) ← mldsa.keccak.Stream.squeeze self s
  let b1 := to_slice_mut_back s2
  let i ← lift (core.num.U64.from_le_bytes b1)
  ok (i, s1)

/-- [glaze::draw::{glaze::draw::Draw}::fill]:
    Source: 'glaze/core/src/draw.rs' -/
def _root_.glaze.draw.Draw.fill
  (self : draw.Draw) (out : Slice Std.U8) :
  Result (draw.Draw × (Slice Std.U8))
  := do
  let (s, out1) ← mldsa.keccak.Stream.squeeze self out
  ok (s, out1)

/-- [glaze::draw::{glaze::draw::Draw}::new]:
    Source: 'glaze/core/src/draw.rs' -/
def _root_.glaze.draw.Draw.new
  (label : Str) (inputs : Slice (Slice Std.U8)) : Result draw.Draw := do
  let x ← draw.labelled label inputs
  let s ← mldsa.keccak.Xof.finish x
  ok s

/-- [glaze::draw::{glaze::draw::Draw}::below]: loop body 0:
    Source: 'glaze/core/src/draw.rs' -/
@[rust_loop_body]
def _root_.glaze.draw.Draw.below_loop.body
  (n : Std.U64) (m : Std.U128) (self : draw.Draw) :
  Result (ControlFlow draw.Draw (draw.Draw × Std.U64))
  := do
  let (x, self1) ← draw.Draw.u64 self
  let i ← lift (UScalar.cast .U128 x)
  let i1 ← lift (UScalar.cast .U128 n)
  let i2 ← m * i1
  let b ← ct.open core.core.marker.CopyBool (i < i2)
  if b
  then ok (done (self1, x))
  else ok (cont self1)

/-- [glaze::draw::{glaze::draw::Draw}::below]: loop 0:
    Source: 'glaze/core/src/draw.rs' -/
@[rust_loop]
def _root_.glaze.draw.Draw.below_loop
  (self : draw.Draw) (n : Std.U64) (m : Std.U128) :
  Result (draw.Draw × Std.U64)
  := do
  loop
    (fun self1 => draw.Draw.below_loop.body n m self1)
    self

/-- [glaze::draw::{glaze::draw::Draw}::below]:
    Source: 'glaze/core/src/draw.rs' -/
def _root_.glaze.draw.Draw.below
  (self : draw.Draw) (n : Std.U64) : Result (Std.U64 × draw.Draw) := do
  let i ← 1#u128 <<< 64#i32
  let i1 ← lift (UScalar.cast .U128 n)
  let m ← i / i1
  let (self1, x) ← draw.Draw.below_loop self n m
  let i2 ← lift (UScalar.cast .U128 x)
  let i3 ← lift (core.num.U128.wrapping_mul i2 m)
  let i4 ← i3 >>> 64#i32
  let i5 ← lift (UScalar.cast .U64 i4)
  let i6 ← lift (core.num.U64.wrapping_mul i5 n)
  let r ← lift (core.num.U64.wrapping_sub x i6)
  let (less, borrow) ← lift (core.num.U64.overflowing_sub r n)
  let i7 ← lift (UScalar.cast_fromBool .U64 borrow)
  let i8 ← core.hint.black_box i7
  let i9 ← core.num.U64.wrapping_neg i8
  let i10 ← lift (n &&& i9)
  let i11 ← lift (core.num.U64.wrapping_add less i10)
  ok (i11, self1)

/-- [glaze::draw::{glaze::draw::Draw}::key]:
    Source: 'glaze/core/src/draw.rs' -/
def _root_.glaze.draw.Draw.key
  (self : draw.Draw) : Result ((Array Std.U8 32#usize) × draw.Draw) := do
  let b := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (s1, s2) ← mldsa.keccak.Stream.squeeze self s
  let b1 := to_slice_mut_back s2
  ok (b1, s1)

end glaze
