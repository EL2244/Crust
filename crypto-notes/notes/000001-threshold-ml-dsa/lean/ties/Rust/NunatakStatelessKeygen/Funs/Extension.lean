-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
import Rust.NunatakStatelessKeygen.Funs.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::extension::DEGREE]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.extension.DEGREE : Std.Usize := 16#usize

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::draw]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.draw
  (stream : mldsa.keccak.Stream) :
  Result (extension.Fq16 × mldsa.keccak.Stream)
  := do
  let c := Array.repeat 16#usize 0#u32
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut c)
  let (stream1, s1) ← nunatak.hash.uniform stream s
  let c1 := to_slice_mut_back s1
  ok (c1, stream1)

/-- [nunatak_stateless::extension::{impl core::clone::Clone for nunatak_stateless::extension::Fq16}::clone]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.Insts.CoreCloneClone.clone
  (self : extension.Fq16) : Result extension.Fq16 := do
  ok self

/-- Trait implementation: [nunatak_stateless::extension::{impl core::clone::Clone for nunatak_stateless::extension::Fq16}]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[reducible]
def _root_.nunatak_stateless.extension.Fq16.Insts.CoreCloneClone : core.clone.Clone extension.Fq16 := {
  clone := extension.Fq16.Insts.CoreCloneClone.clone
}

/-- [nunatak_stateless::extension::{impl core::cmp::PartialEq<nunatak_stateless::extension::Fq16> for nunatak_stateless::extension::Fq16}::eq]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.Insts.CoreCmpPartialEqFq16.eq
  (self : extension.Fq16) (other : extension.Fq16) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 self other

/-- Trait implementation: [nunatak_stateless::extension::{impl core::cmp::PartialEq<nunatak_stateless::extension::Fq16> for nunatak_stateless::extension::Fq16}]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[reducible]
impl_def extension.Fq16.Insts.CoreCmpPartialEqFq16 : core.cmp.PartialEq
  extension.Fq16 extension.Fq16 := {
  eq := extension.Fq16.Insts.CoreCmpPartialEqFq16.eq
  ne := core.cmp.PartialEq.ne.trait_default
    extension.Fq16.Insts.CoreCmpPartialEqFq16
}

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::put]: loop body 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.extension.Fq16.put_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 3#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, self, out1))

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::put]: loop 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.extension.Fq16.put_loop
  (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, self1, out1) => extension.Fq16.put_loop.body iter1 self1 out1)
    (iter, self, out)

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::put]:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[reducible]
def _root_.nunatak_stateless.extension.Fq16.put
  (self : extension.Fq16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  extension.Fq16.put_loop { start := 0#usize, «end» := extension.DEGREE } self
    out

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::BYTES]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.extension.Fq16.BYTES : Result Std.Usize := 3#usize * extension.DEGREE

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::read]: loop body 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.extension.Fq16.read_loop.body
  (r : bytes.Reader) (bytes1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 16#usize)
  (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize) × Bool) ((Slice Std.U8) × Std.Usize × (Array Std.U32 16#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, c, fits))
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Slice.index_usize bytes1 i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 3#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize bytes1 i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< 8#i32
    let i9 ← lift (i3 ||| i8)
    let i10 ← 3#usize * i
    let i11 ← i10 + 2#usize
    let i12 ← Slice.index_usize bytes1 i11
    let i13 ← lift (UScalar.cast .U32 i12)
    let i14 ← i13 <<< 16#i32
    let (_, index_mut_back) ← Array.index_mut_usize c i
    let i15 ← lift (i9 ||| i14)
    if fits
    then
      let c1 := index_mut_back i15
      let i16 ← Array.index_usize c1 i
      ok (cont (iter1, c1, i16 < mldsa.ring.Q))
    else let a := index_mut_back i15
         ok (cont (iter1, a, false))

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::read]: loop 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.extension.Fq16.read_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (bytes1 : Slice Std.U8) (c : Array Std.U32 16#usize) (fits : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (Array Std.U32 16#usize) × Bool)
  := do
  loop
    (fun (iter1, c1, fits1) => extension.Fq16.read_loop.body r bytes1 iter1 c1
      fits1)
    (iter, c, fits)

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::read]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.read
  (r : bytes.Reader) :
  Result ((core.result.Result extension.Fq16 Abort) × bytes.Reader)
  := do
  let i ← extension.Fq16.BYTES
  let (r1, r2) ← bytes.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let c := Array.repeat 16#usize 0#u32
    let (s, i1, c1, fits) ←
      extension.Fq16.read_loop { start := 0#usize, «end» := extension.DEGREE }
        r2 val c true
    if fits
    then ok (core.result.Result.Ok c1, { bytes := s, «at» := i1 })
    else
      ok (core.result.Result.Err Abort.Malformed, { bytes := s, «at» := i1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        extension.Fq16 (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::extension::{impl core::default::Default for nunatak_stateless::extension::Fq16}::default]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.Insts.CoreDefaultDefault.default
  : Result extension.Fq16 := do
  let a ← core.default.DefaultArray.default 16#usize core.default.DefaultU32
  ok a

/-- Trait implementation: [nunatak_stateless::extension::{impl core::default::Default for nunatak_stateless::extension::Fq16}]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[reducible]
def _root_.nunatak_stateless.extension.Fq16.Insts.CoreDefaultDefault : core.default.Default
  extension.Fq16 := {
  default := extension.Fq16.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak_stateless::extension::{impl core::marker::Copy for nunatak_stateless::extension::Fq16}]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[reducible]
def _root_.nunatak_stateless.extension.Fq16.Insts.CoreMarkerCopy : core.marker.Copy extension.Fq16 := {
  cloneInst := extension.Fq16.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::extension::{impl zeroize::DefaultIsZeroes for nunatak_stateless::extension::Fq16}]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[reducible]
def _root_.nunatak_stateless.extension.Fq16.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  extension.Fq16 := {
  coremarkerCopyInst := extension.Fq16.Insts.CoreMarkerCopy
  coredefaultDefaultInst := extension.Fq16.Insts.CoreDefaultDefault
}

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::ONE]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.extension.Fq16.ONE : extension.Fq16 :=
  Array.make 16#usize [
    1#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32,
    0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32
    ]

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::ZERO]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.extension.Fq16.ZERO : extension.Fq16 :=
  let a := Array.repeat 16#usize 0#u32
  a

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::scale]: loop body 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.extension.Fq16.scale_loop.body
  (x : Std.U32) (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16)
  (c : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    (Array Std.U32 16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← mldsa.ring.mul i1 x
    let a ← Array.update c i i2
    ok (cont (iter1, self, a))

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::scale]: loop 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.extension.Fq16.scale_loop
  (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16) (x : Std.U32)
  (c : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, self1, c1) => extension.Fq16.scale_loop.body x iter1 self1 c1)
    (iter, self, c)

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::scale]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.scale
  (self : extension.Fq16) (x : Std.U32) : Result extension.Fq16 := do
  let c := Array.repeat 16#usize 0#u32
  let c1 ←
    extension.Fq16.scale_loop { start := 0#usize, «end» := extension.DEGREE }
      self x c
  ok c1

/-- [nunatak_stateless::extension::ROOT]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.extension.ROOT : Std.U32 := 10#u32

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::mul]: loop body 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.extension.Fq16.mul_loop0.body
  (iter : core.ops.range.Range Std.Usize) (o : extension.Fq16)
  (wide : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    (Array Std.U64 32#usize)) (Array Std.U64 32#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done wide)
  | some i =>
    let i1 ← Array.index_usize o i
    let i2 ← mldsa.ring.mul extension.ROOT i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let wide1 ← Array.update wide i i3
    let i4 ← Array.index_usize o i
    let i5 ← extension.DEGREE + i
    let i6 ← lift (UScalar.cast .U64 i4)
    let a ← Array.update wide1 i5 i6
    ok (cont (iter1, o, a))

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::mul]: loop 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.extension.Fq16.mul_loop0
  (iter : core.ops.range.Range Std.Usize) (o : extension.Fq16)
  (wide : Array Std.U64 32#usize) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, o1, wide1) => extension.Fq16.mul_loop0.body iter1 o1 wide1)
    (iter, o, wide)

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::mul]: loop body 2:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.extension.Fq16.mul_loop1_loop0.body
  (wide : Array Std.U64 32#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16) (s : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    Std.U64) (extension.Fq16 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, s))
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← extension.DEGREE + k
    let i4 ← i3 - i
    let i5 ← Array.index_usize wide i4
    let i6 ← lift (core.num.U64.wrapping_mul i2 i5)
    let s1 ← lift (core.num.U64.wrapping_add s i6)
    ok (cont (iter1, self, s1))

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::mul]: loop 2:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.extension.Fq16.mul_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16)
  (wide : Array Std.U64 32#usize) (k : Std.Usize) (s : Std.U64) :
  Result (extension.Fq16 × Std.U64)
  := do
  loop
    (fun (iter1, self1, s1) => extension.Fq16.mul_loop1_loop0.body wide k iter1
      self1 s1)
    (iter, self, s)

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::mul]: loop body 1:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.extension.Fq16.mul_loop1.body
  (wide : Array Std.U64 32#usize) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Fq16) (c : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    (Array Std.U32 16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some k =>
    let (self1, s) ←
      extension.Fq16.mul_loop1_loop0
        { start := 0#usize, «end» := extension.DEGREE } self wide k 0#u64
    let i ← mldsa.ring.reduce s
    let a ← Array.update c k i
    ok (cont (iter1, self1, a))

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::mul]: loop 1:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.extension.Fq16.mul_loop1
  (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16)
  (wide : Array Std.U64 32#usize) (c : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, self1, c1) => extension.Fq16.mul_loop1.body wide iter1 self1
      c1)
    (iter, self, c)

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::mul]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.mul
  (self : extension.Fq16) (o : extension.Fq16) : Result extension.Fq16 := do
  let wide := Array.repeat 32#usize 0#u64
  let wide1 ←
    extension.Fq16.mul_loop0 { start := 0#usize, «end» := extension.DEGREE } o
      wide
  let c := Array.repeat 16#usize 0#u32
  let c1 ←
    extension.Fq16.mul_loop1 { start := 0#usize, «end» := extension.DEGREE }
      self wide1 c
  ok c1

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::add]: loop body 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.extension.Fq16.add_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16)
  (o : extension.Fq16) (c : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    extension.Fq16 × (Array Std.U32 16#usize)) (Array Std.U32 16#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize o i
    let i3 ← mldsa.ring.add i1 i2
    let a ← Array.update c i i3
    ok (cont (iter1, self, o, a))

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::add]: loop 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.extension.Fq16.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16)
  (o : extension.Fq16) (c : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, self1, o1, c1) => extension.Fq16.add_loop.body iter1 self1 o1
      c1)
    (iter, self, o, c)

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::add]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.add
  (self : extension.Fq16) (o : extension.Fq16) : Result extension.Fq16 := do
  let c := Array.repeat 16#usize 0#u32
  let c1 ←
    extension.Fq16.add_loop { start := 0#usize, «end» := extension.DEGREE }
      self o c
  ok c1

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::base]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.base (x : Std.U32) : Result extension.Fq16 := do
  let c := Array.repeat 16#usize 0#u32
  let c1 ← Array.update c 0#usize x
  ok c1

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::sub]: loop body 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.extension.Fq16.sub_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16)
  (o : extension.Fq16) (c : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × extension.Fq16 ×
    extension.Fq16 × (Array Std.U32 16#usize)) (Array Std.U32 16#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize o i
    let i3 ← mldsa.ring.sub i1 i2
    let a ← Array.update c i i3
    ok (cont (iter1, self, o, a))

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::sub]: loop 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.extension.Fq16.sub_loop
  (iter : core.ops.range.Range Std.Usize) (self : extension.Fq16)
  (o : extension.Fq16) (c : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, self1, o1, c1) => extension.Fq16.sub_loop.body iter1 self1 o1
      c1)
    (iter, self, o, c)

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::sub]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.sub
  (self : extension.Fq16) (o : extension.Fq16) : Result extension.Fq16 := do
  let c := Array.repeat 16#usize 0#u32
  let c1 ←
    extension.Fq16.sub_loop { start := 0#usize, «end» := extension.DEGREE }
      self o c
  ok c1

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::from_values]: loop body 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.extension.Fq16.from_values_loop.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 := Slice.len v
    if i < i1
    then
      let i2 ← Slice.index_usize v i
      let a ← Array.update c i i2
      ok (cont (iter1, a))
    else ok (cont (iter1, c))

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::from_values]: loop 0:
    Source: 'nunatak-stateless/src/extension.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.extension.Fq16.from_values_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (c : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, c1) => extension.Fq16.from_values_loop.body v iter1 c1)
    (iter, c)

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::from_values]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.from_values
  (v : Slice Std.U32) : Result extension.Fq16 := do
  let c := Array.repeat 16#usize 0#u32
  let c1 ←
    extension.Fq16.from_values_loop
      { start := 0#usize, «end» := extension.DEGREE } v c
  ok c1

/-- Trait implementation: [nunatak_stateless::extension::{impl core::marker::StructuralPartialEq for nunatak_stateless::extension::Fq16}]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[reducible]
def _root_.nunatak_stateless.extension.Fq16.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq extension.Fq16 := {
}

/-- [nunatak_stateless::extension::{impl core::cmp::Eq for nunatak_stateless::extension::Fq16}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.Insts.CoreCmpEq.assert_fields_are_eq
  (self : extension.Fq16) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::extension::{impl core::cmp::Eq for nunatak_stateless::extension::Fq16}]
    Source: 'nunatak-stateless/src/extension.rs' -/
@[reducible]
def _root_.nunatak_stateless.extension.Fq16.Insts.CoreCmpEq : core.cmp.Eq extension.Fq16 := {
  partialEqInst := extension.Fq16.Insts.CoreCmpPartialEqFq16
  assert_fields_are_eq := extension.Fq16.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::neg]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.neg (self : extension.Fq16) : Result extension.Fq16 := do
  extension.Fq16.sub extension.Fq16.ZERO self

/-- [nunatak_stateless::extension::{nunatak_stateless::extension::Fq16}::to_values]:
    Source: 'nunatak-stateless/src/extension.rs' -/
def _root_.nunatak_stateless.extension.Fq16.to_values
  (self : extension.Fq16) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lift (Array.to_slice self)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s

end nunatak_stateless
