-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProver.Types
import Rust.GlazeProver.Funs.AllocSrcVecMod
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

/-- [glaze_proof::pack::{impl core::default::Default for glaze_proof::pack::Writer}::default]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Writer.Insts.CoreDefaultDefault.default : Result pack.Writer := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  ok
    {
      out := v,
      acc := (core.default.DefaultU128.default),
      held := (core.default.DefaultU32.default)
    }

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::new]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Writer.new : Result pack.Writer := do
  pack.Writer.Insts.CoreDefaultDefault.default

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::bits]: loop body 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pack.Writer.bits_loop.body
  (v : alloc.vec.Vec Std.U8) (i : Std.U128) (i1 : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
    ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32))
  := do
  if i1 >= 8#u32
  then
    let i2 ← lift (UScalar.cast .U8 i)
    let v1 ← alloc.vec.Vec.push v i2
    let i3 ← i >>> 8#i32
    let i4 ← i1 - 8#u32
    ok (cont (v1, i3, i4))
  else ok (done (v, i, i1))

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::bits]: loop 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop]
def _root_.glaze_proof.pack.Writer.bits_loop
  (v : alloc.vec.Vec Std.U8) (i : Std.U128) (i1 : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
  := do
  loop
    (fun (v1, i2, i3) => pack.Writer.bits_loop.body v1 i2 i3)
    (v, i, i1)

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::bits]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Writer.bits
  (self : pack.Writer) (v : Std.U64) (n : Std.U32) : Result pack.Writer := do
  let v1 ←
    if n = 64#u32
    then ok v
    else do
         let i ← 1#u64 <<< n
         let i1 ← i - 1#u64
         ok (v &&& i1)
  let i ← lift (UScalar.cast .U128 v1)
  let i1 ← i <<< self.held
  let i2 ← lift (self.acc ||| i1)
  let i3 ← self.held + n
  let (v2, i4, i5) ← pack.Writer.bits_loop self.out i2 i3
  ok { out := v2, acc := i4, held := i5 }

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::fp]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Writer.fp
  (self : pack.Writer) (x : field.Fp) : Result pack.Writer := do
  let i ← field.Fp.to_u64 x
  pack.Writer.bits self i field.BITS

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::fps]: loop body 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pack.Writer.fps_loop.body
  (v : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (self : pack.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Writer)
    pack.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let f ← Slice.index_usize v i
    let self1 ← pack.Writer.fp self f
    ok (cont (iter1, self1))

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::fps]: loop 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop]
def _root_.glaze_proof.pack.Writer.fps_loop
  (iter : core.ops.range.Range Std.Usize) (self : pack.Writer)
  (v : Slice field.Fp) :
  Result pack.Writer
  := do
  loop
    (fun (iter1, self1) => pack.Writer.fps_loop.body v iter1 self1)
    (iter, self)

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::fps]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Writer.fps
  (self : pack.Writer) (v : Slice field.Fp) : Result pack.Writer := do
  let i := Slice.len v
  pack.Writer.fps_loop { start := 0#usize, «end» := i } self v

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::rows]: loop body 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pack.Writer.rows_loop.body
  (v : Slice (alloc.vec.Vec field.Fp)) (iter : core.ops.range.Range Std.Usize)
  (self : pack.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Writer)
    pack.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let v1 ← Slice.index_usize v i
    let s := alloc.vec.Vec.deref v1
    let self1 ← pack.Writer.fps self s
    ok (cont (iter1, self1))

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::rows]: loop 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop]
def _root_.glaze_proof.pack.Writer.rows_loop
  (iter : core.ops.range.Range Std.Usize) (self : pack.Writer)
  (v : Slice (alloc.vec.Vec field.Fp)) :
  Result pack.Writer
  := do
  loop
    (fun (iter1, self1) => pack.Writer.rows_loop.body v iter1 self1)
    (iter, self)

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::rows]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Writer.rows
  (self : pack.Writer) (v : Slice (alloc.vec.Vec field.Fp)) :
  Result pack.Writer
  := do
  let i := Slice.len v
  pack.Writer.rows_loop { start := 0#usize, «end» := i } self v

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::bytes]: loop body 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pack.Writer.bytes_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : pack.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Writer)
    pack.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let self1 ← pack.Writer.bits self i2 8#u32
    ok (cont (iter1, self1))

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::bytes]: loop 0:
    Source: 'glaze/proof/src/pack.rs' -/
@[rust_loop]
def _root_.glaze_proof.pack.Writer.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (self : pack.Writer)
  (b : Slice Std.U8) :
  Result pack.Writer
  := do
  loop
    (fun (iter1, self1) => pack.Writer.bytes_loop.body b iter1 self1)
    (iter, self)

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::bytes]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Writer.bytes
  (self : pack.Writer) (b : Slice Std.U8) : Result pack.Writer := do
  let i := Slice.len b
  pack.Writer.bytes_loop { start := 0#usize, «end» := i } self b

/-- [glaze_proof::pack::{glaze_proof::pack::Writer}::finish]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_proof.pack.Writer.finish
  (self : pack.Writer) : Result (alloc.vec.Vec Std.U8) := do
  if self.held > 0#u32
  then let i ← lift (UScalar.cast .U8 self.acc)
       alloc.vec.Vec.push self.out i
  else ok self.out

end glaze_proof
