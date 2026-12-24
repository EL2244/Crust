-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
import Rust.NunatakStatelessKeygen.Funs.Bytes
import Rust.NunatakStatelessKeygen.Funs.Engine
import Rust.NunatakStatelessKeygen.Funs.KeygenSeeds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::keygen::wire::put_values]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.put_values_loop.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize v i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 3#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::wire::put_values]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.put_values_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.put_values_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::put_values]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_values
  (v : Slice Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len v
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i2 := Slice.len v
  keygen.wire.put_values_loop { start := 0#usize, «end» := i2 } v out1

/-- [nunatak_stateless::keygen::wire::read_values]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_values_loop.body
  (r : bytes.Reader) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec Std.U32) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, out, fits))
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Slice.index_usize b i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 3#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize b i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< 8#i32
    let i9 ← lift (i3 ||| i8)
    let i10 ← 3#usize * i
    let i11 ← i10 + 2#usize
    let i12 ← Slice.index_usize b i11
    let i13 ← lift (UScalar.cast .U32 i12)
    let i14 ← i13 <<< 16#i32
    let x ← lift (i9 ||| i14)
    let fits1 ← if fits
                then ok (x < mldsa.ring.Q)
                else ok false
    let out1 ← alloc.vec.Vec.push out x
    ok (cont (iter1, out1, fits1))

/-- [nunatak_stateless::keygen::wire::read_values]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_values_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U32) (fits : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, out1, fits1) => keygen.wire.read_values_loop.body r b iter1
      out1 fits1)
    (iter, out, fits)

/-- [nunatak_stateless::keygen::wire::read_values]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_values
  (r : bytes.Reader) (cap : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U32) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.number r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    if n > cap
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let i ← 3#usize * n
      let (r3, r4) ← bytes.Reader.take r2 i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let out := alloc.vec.Vec.with_capacity Std.U32 n
        let (s, i1, out1, fits) ←
          keygen.wire.read_values_loop { start := 0#usize, «end» := n } r4 val1
            out true
        if fits
        then ok (core.result.Result.Ok out1, { bytes := s, «at» := i1 })
        else
          ok (core.result.Result.Err Abort.Malformed,
            { bytes := s, «at» := i1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual
        ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::VALUES_CAP]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.wire.VALUES_CAP : Result Std.Usize := 1#usize <<< 14#i32

/-- [nunatak_stateless::keygen::wire::read_replies]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_replies_loop.body
  (iter : core.ops.range.Range Std.I32) (r : bytes.Reader)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × bytes.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ((core.result.Result
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done (core.result.Result.Ok replies, r))
  | some _ =>
    let i ← keygen.wire.VALUES_CAP
    let (r1, r2) ← keygen.wire.read_values r i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let replies1 ← alloc.vec.Vec.push replies val
      ok (cont (iter1, r2, replies1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U32)) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_replies]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_replies_loop
  (iter : core.ops.range.Range Std.I32) (r : bytes.Reader)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32)) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, replies1) => keygen.wire.read_replies_loop.body iter1 r1
      replies1)
    (iter, r, replies)

/-- [nunatak_stateless::keygen::wire::read_replies]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_replies
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32)) Abort) ×
    bytes.Reader)
  := do
  let replies := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) 4#usize
  keygen.wire.read_replies_loop { start := 0#i32, «end» := 4#i32 } r replies

/-- [nunatak_stateless::keygen::wire::TAG]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.wire.TAG : Std.Usize := 32#usize

/-- [nunatak_stateless::keygen::wire::STAMP]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.wire.STAMP : Std.Usize := 32#usize

/-- [nunatak_stateless::keygen::wire::STAMPED]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.wire.STAMPED : Std.U8 := 17#u8

/-- [nunatak_stateless::keygen::wire::WINDOWS_CAP]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.wire.WINDOWS_CAP : Std.Usize := 64#usize

/-- [nunatak_stateless::keygen::wire::LEVELS_CAP]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.wire.LEVELS_CAP : Std.Usize := 24#usize

/-- [nunatak_stateless::keygen::wire::GIVEN_CAP]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.wire.GIVEN_CAP : Result Std.Usize := 1#usize <<< 17#i32

/-- [nunatak_stateless::keygen::wire::DEALS_CAP]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.wire.DEALS_CAP : Result Std.Usize := do
  let i ← params.PARTIES - 1#usize
  2#usize * i

/-- [nunatak_stateless::keygen::wire::STEPS_CAP]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.wire.STEPS_CAP : Std.Usize := 7#usize

/-- [nunatak_stateless::keygen::wire::STEP_CAP]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.wire.STEP_CAP : Result Std.Usize := 1#usize <<< 18#i32

/-- [nunatak_stateless::keygen::wire::{impl core::clone::Clone for nunatak_stateless::keygen::wire::Given}::clone]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Given.Insts.CoreCloneClone.clone
  (self : keygen.wire.Given) : Result keygen.wire.Given := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.from)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.to)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.about)
  let b ← lift (core.clone.impls.CloneBool.clone self.full)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.body
  ok { «from» := i, «to» := i1, about := i2, full := b, body := v }

/-- Trait implementation: [nunatak_stateless::keygen::wire::{impl core::clone::Clone for nunatak_stateless::keygen::wire::Given}]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.wire.Given.Insts.CoreCloneClone : core.clone.Clone keygen.wire.Given
  := {
  clone := keygen.wire.Given.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::wire::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::wire::Given}]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.wire.Given.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.wire.Given := {
}

/-- [nunatak_stateless::keygen::wire::{impl core::cmp::PartialEq<nunatak_stateless::keygen::wire::Given> for nunatak_stateless::keygen::wire::Given}::eq]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Given.Insts.CoreCmpPartialEqGiven.eq
  (self : keygen.wire.Given) (other : keygen.wire.Given) : Result Bool := do
  if self.full = other.full
  then
    if self.from = other.from
    then
      if self.to = other.to
      then
        if self.about = other.about
        then
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.body
            other.body
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::wire::{impl core::cmp::PartialEq<nunatak_stateless::keygen::wire::Given> for nunatak_stateless::keygen::wire::Given}]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[reducible]
impl_def keygen.wire.Given.Insts.CoreCmpPartialEqGiven : core.cmp.PartialEq
  keygen.wire.Given keygen.wire.Given := {
  eq := keygen.wire.Given.Insts.CoreCmpPartialEqGiven.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.wire.Given.Insts.CoreCmpPartialEqGiven
}

/-- [nunatak_stateless::keygen::wire::{impl core::cmp::Eq for nunatak_stateless::keygen::wire::Given}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Given.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.wire.Given) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::wire::{impl core::cmp::Eq for nunatak_stateless::keygen::wire::Given}]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.wire.Given.Insts.CoreCmpEq : core.cmp.Eq keygen.wire.Given := {
  partialEqInst := keygen.wire.Given.Insts.CoreCmpPartialEqGiven
  assert_fields_are_eq :=
    keygen.wire.Given.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::wire::put_tags]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.put_tags_loop.body
  (t : Array (Array Std.U8 32#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize t i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::wire::put_tags]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.put_tags_loop
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U8 32#usize) 4#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.put_tags_loop.body t iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::put_tags]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.wire.put_tags
  (t : Array (Array Std.U8 32#usize) 4#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  keygen.wire.put_tags_loop { start := 0#usize, «end» := params.PARTIES } t out

/-- [nunatak_stateless::keygen::wire::read_tags]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_tags_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (t : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader × (Array
    (Array Std.U8 32#usize) 4#usize)) ((core.result.Result (Array (Array Std.U8
    32#usize) 4#usize) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok t, r))
  | some i =>
    let (r1, r2) ← bytes.Reader.key r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.update t i val
      ok (cont (iter1, r2, a))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array (Array Std.U8 32#usize) 4#usize) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_tags]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_tags_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (t : Array (Array Std.U8 32#usize) 4#usize) :
  Result ((core.result.Result (Array (Array Std.U8 32#usize) 4#usize) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, t1) => keygen.wire.read_tags_loop.body iter1 r1 t1)
    (iter, r, t)

/-- [nunatak_stateless::keygen::wire::read_tags]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_tags
  (r : bytes.Reader) :
  Result ((core.result.Result (Array (Array Std.U8 32#usize) 4#usize) Abort) ×
    bytes.Reader)
  := do
  let a := Array.repeat 32#usize 0#u8
  let t := Array.repeat 4#usize a
  keygen.wire.read_tags_loop { start := 0#usize, «end» := params.PARTIES } r t

/-- [nunatak_stateless::keygen::wire::put_points]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.put_points_loop.body
  (p : Slice (alloc.vec.Vec Std.U32)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ← Slice.index_usize p k
    let s := alloc.vec.Vec.deref v
    let out1 ← keygen.wire.put_values s out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::wire::put_points]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.put_points_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice (alloc.vec.Vec Std.U32))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.put_points_loop.body p iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::put_points]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_points
  (p : Slice (alloc.vec.Vec Std.U32)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len p
  let i1 ← lift (UScalar.cast .U8 i)
  let out1 ← alloc.vec.Vec.push out i1
  let i2 := Slice.len p
  keygen.wire.put_points_loop { start := 0#usize, «end» := i2 } p out1

/-- [nunatak_stateless::keygen::wire::read_points]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_points_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ((core.result.Result
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, r))
  | some _ =>
    let i ← keygen.wire.VALUES_CAP
    let (r1, r2) ← keygen.wire.read_values r i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U32)) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_points]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_points_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32)) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => keygen.wire.read_points_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [nunatak_stateless::keygen::wire::read_points]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_points
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U32)) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    if n > keygen.wire.WINDOWS_CAP
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) n
      keygen.wire.read_points_loop { start := 0#usize, «end» := n } r2 out
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U32)) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Given}::put]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Given.put
  (self : keygen.wire.Given) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 self.from)
  let out1 ← alloc.vec.Vec.push out i
  let i1 ← lift (UScalar.cast .U8 self.to)
  let out2 ← alloc.vec.Vec.push out1 i1
  let i2 ← lift (UScalar.cast .U8 self.about)
  let out3 ← alloc.vec.Vec.push out2 i2
  let i3 ← lift (UScalar.cast_fromBool .U8 self.full)
  let out4 ← alloc.vec.Vec.push out3 i3
  let s := alloc.vec.Vec.deref self.body
  link.put_string out4 s

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Given}::read]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Given.read
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.wire.Given Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← keygen.seeds.read_party r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← keygen.seeds.read_party r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← bytes.Reader.byte r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          match val3 with
          | 0#uscalar =>
            let i ← keygen.wire.GIVEN_CAP
            let (r9, r10) ← bytes.Reader.string r8 i
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 val4
              ok (core.result.Result.Ok
                {
                  «from» := val,
                  «to» := val1,
                  about := val2,
                  full := false,
                  body
                }, r10)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r11 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  keygen.wire.Given (core.convert.FromSame Abort) residual
              ok (r11, r10)
          | 1#uscalar =>
            let i ← keygen.wire.GIVEN_CAP
            let (r9, r10) ← bytes.Reader.string r8 i
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 val4
              ok (core.result.Result.Ok
                {
                  «from» := val,
                  «to» := val1,
                  about := val2,
                  full := true,
                  body
                }, r10)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r11 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  keygen.wire.Given (core.convert.FromSame Abort) residual
              ok (r11, r10)
          | _ => ok (core.result.Result.Err Abort.Malformed, r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.wire.Given (core.convert.FromSame Abort) residual
          ok (r9, r8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Given (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Given (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Given (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::put_given]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.put_given_loop.body
  (g : Slice keygen.wire.Given) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let g1 ← Slice.index_usize g k
    let out1 ← keygen.wire.Given.put g1 out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::wire::put_given]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.put_given_loop
  (iter : core.ops.range.Range Std.Usize) (g : Slice keygen.wire.Given)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.put_given_loop.body g iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::put_given]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_given
  (g : Slice keygen.wire.Given) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len g
  let i1 ← lift (UScalar.cast .U8 i)
  let out1 ← alloc.vec.Vec.push out i1
  let i2 := Slice.len g
  keygen.wire.put_given_loop { start := 0#usize, «end» := i2 } g out1

/-- [nunatak_stateless::keygen::wire::read_given]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_given_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec keygen.wire.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec keygen.wire.Given)) ((core.result.Result (alloc.vec.Vec
    keygen.wire.Given) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, r))
  | some _ =>
    let (r1, r2) ← keygen.wire.Given.read r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec keygen.wire.Given) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_given]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_given_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec keygen.wire.Given) :
  Result ((core.result.Result (alloc.vec.Vec keygen.wire.Given) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => keygen.wire.read_given_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [nunatak_stateless::keygen::wire::read_given]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_given
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec keygen.wire.Given) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    let i ← 3#usize * params.PARTIES
    if n > i
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let out := alloc.vec.Vec.with_capacity keygen.wire.Given n
      keygen.wire.read_given_loop { start := 0#usize, «end» := n } r2 out
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec keygen.wire.Given) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::encode_opening]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.encode_opening
  (kind : Std.U8) (vector : (Std.Usize × (alloc.vec.Vec Std.U32)))
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out kind
  let (i, v) := vector
  let i1 ← lift (UScalar.cast .U8 i)
  let out2 ← alloc.vec.Vec.push out1 i1
  let s := alloc.vec.Vec.deref v
  let out3 ← keygen.wire.put_values s out2
  keygen.wire.put_tags tags1 out3

/-- [nunatak_stateless::keygen::wire::encode_ends]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.encode_ends_loop.body
  (proofs : Slice (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (i, _, _, _) ← Slice.index_usize proofs k
    let i1 ← lift (UScalar.cast .U8 i)
    let out1 ← alloc.vec.Vec.push out i1
    let (_, p, _, _) ← Slice.index_usize proofs k
    let out2 ← engine.Proof.put p out1
    let (_, _, a, _) ← Slice.index_usize proofs k
    let s ← lift (Array.to_slice a)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s
    let (_, _, _, o1) ← Slice.index_usize proofs k
    match o1 with
    | none => let out4 ← alloc.vec.Vec.push out3 0#u8
              ok (cont (iter1, out4))
    | some sig =>
      let out4 ← alloc.vec.Vec.push out3 1#u8
      let s1 := alloc.vec.Vec.deref sig
      let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s1
      ok (cont (iter1, out5))

/-- [nunatak_stateless::keygen::wire::encode_ends]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.encode_ends_loop
  (iter : core.ops.range.Range Std.Usize)
  (proofs : Slice (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.encode_ends_loop.body proofs iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::encode_ends]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.encode_ends
  (proofs : Slice (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
  (alloc.vec.Vec Std.U8)))) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out 6#u8
  let i := Slice.len proofs
  let i1 ← lift (UScalar.cast .U8 i)
  let out2 ← alloc.vec.Vec.push out1 i1
  let i2 := Slice.len proofs
  keygen.wire.encode_ends_loop { start := 0#usize, «end» := i2 } proofs out2

/-- [nunatak_stateless::keygen::wire::encode_cubes]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.encode_cubes_loop.body
  (ends : Slice (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
  32#usize))) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (i, _, _) ← Slice.index_usize ends k
    let i1 ← lift (UScalar.cast .U8 i)
    let out1 ← alloc.vec.Vec.push out i1
    let (_, v, _) ← Slice.index_usize ends k
    let s := alloc.vec.Vec.deref v
    let out2 ← keygen.wire.put_values s out1
    let (_, _, a) ← Slice.index_usize ends k
    let s1 ← lift (Array.to_slice a)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
    ok (cont (iter1, out3))

/-- [nunatak_stateless::keygen::wire::encode_cubes]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.encode_cubes_loop
  (iter : core.ops.range.Range Std.Usize)
  (ends : Slice (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
  32#usize))) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.encode_cubes_loop.body ends iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::encode_cubes]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.encode_cubes
  (commits : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (ends : Slice (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
  32#usize))) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out 8#u8
  let out2 ← keygen.wire.put_sigs commits out1
  let i := Slice.len ends
  let i1 ← lift (UScalar.cast .U8 i)
  let out3 ← alloc.vec.Vec.push out2 i1
  let i2 := Slice.len ends
  keygen.wire.encode_cubes_loop { start := 0#usize, «end» := i2 } ends out3

/-- [nunatak_stateless::keygen::wire::encode_list]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.encode_list_loop0.body
  (deals : Slice (keygen.seeds.Header × keygen.seeds.Item))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (h, _) ← Slice.index_usize deals k
    let out1 ← keygen.seeds.Header.put h out
    let (_, i) ← Slice.index_usize deals k
    let out2 ← keygen.seeds.Item.put i out1
    ok (cont (iter1, out2))

/-- [nunatak_stateless::keygen::wire::encode_list]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.encode_list_loop0
  (iter : core.ops.range.Range Std.Usize)
  (deals : Slice (keygen.seeds.Header × keygen.seeds.Item))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.encode_list_loop0.body deals iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::encode_list]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.encode_list_loop1.body
  (forwards : Slice keygen.seeds.Forward)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let f ← Slice.index_usize forwards k
    let out1 ← keygen.seeds.Forward.put f out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::wire::encode_list]: loop 1:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.encode_list_loop1
  (iter : core.ops.range.Range Std.Usize)
  (forwards : Slice keygen.seeds.Forward) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.encode_list_loop1.body forwards iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::encode_list]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.encode_list
  (kind : Std.U8) (list : alloc.vec.Vec keygen.seeds.Header)
  (deals : Slice (keygen.seeds.Header × keygen.seeds.Item))
  (forwards : Slice keygen.seeds.Forward) (windows : Slice engine.Window)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out kind
  let out2 ← keygen.seeds.put_list list out1
  let i := Slice.len deals
  let i1 ← lift (UScalar.cast .U8 i)
  let out3 ← alloc.vec.Vec.push out2 i1
  let i2 := Slice.len deals
  let out4 ←
    keygen.wire.encode_list_loop0 { start := 0#usize, «end» := i2 } deals out3
  let i3 := Slice.len forwards
  let i4 ← lift (UScalar.cast .U8 i3)
  let out5 ← alloc.vec.Vec.push out4 i4
  let i5 := Slice.len forwards
  let out6 ←
    keygen.wire.encode_list_loop1 { start := 0#usize, «end» := i5 } forwards
      out5
  engine.put_windows windows out6

/-- [nunatak_stateless::keygen::wire::put_certificate]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_certificate
  (c : Option keygen.seeds.Certificate) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match c with
  | none => alloc.vec.Vec.push out 0#u8
  | some c1 =>
    let out1 ← alloc.vec.Vec.push out 1#u8
    keygen.seeds.Certificate.put c1 out1

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Request}::encode]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.Request.encode_loop0.body
  (h : alloc.vec.Vec keygen.seeds.Hello)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let h1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Hello) h k
    let out1 ← keygen.seeds.Hello.put h1 out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Request}::encode]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.Request.encode_loop0
  (iter : core.ops.range.Range Std.Usize)
  (h : alloc.vec.Vec keygen.seeds.Hello) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.Request.encode_loop0.body h iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Request}::encode]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.Request.encode_loop1.body
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) replies k
    let s := alloc.vec.Vec.deref v
    let out1 ← keygen.wire.put_values s out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Request}::encode]: loop 1:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.Request.encode_loop1
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.Request.encode_loop1.body replies iter1
      out1)
    (iter, out)

mutual
/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Request}::encode]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Request.encode
  (self : keygen.wire.Request) : Result (alloc.vec.Vec Std.U8) := do
  match self with
  | keygen.wire.Request.Start =>
    alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 0#u8
  | keygen.wire.Request.Hellos h =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 1#u8
    let i := alloc.vec.Vec.len h
    let i1 ← lift (UScalar.cast .U8 i)
    let out1 ← alloc.vec.Vec.push out i1
    let i2 := alloc.vec.Vec.len h
    keygen.wire.Request.encode_loop0 { start := 0#usize, «end» := i2 } h out1
  | keygen.wire.Request.List list deals forwards windows =>
    let s := alloc.vec.Vec.deref deals
    let s1 := alloc.vec.Vec.deref forwards
    let s2 := alloc.vec.Vec.deref windows
    keygen.wire.encode_list 2#u8 list s s1 s2 (alloc.vec.Vec.new Std.U8)
  | keygen.wire.Request.Forward list hello =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 3#u8
    let out1 ← keygen.seeds.put_list list out
    keygen.seeds.Hello.put hello out1
  | keygen.wire.Request.Commit certificate opened windows =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 4#u8
    let out1 ← keygen.wire.put_certificate certificate out
    let s := alloc.vec.Vec.deref opened
    let out2 ← keygen.wire.put_values s out1
    let s1 := alloc.vec.Vec.deref windows
    engine.put_windows s1 out2
  | keygen.wire.Request.Prove opened windows =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 5#u8
    let s := alloc.vec.Vec.deref opened
    let out1 ← keygen.wire.put_values s out
    let s1 := alloc.vec.Vec.deref windows
    engine.put_windows s1 out1
  | keygen.wire.Request.Ends proofs =>
    let s := alloc.vec.Vec.deref proofs
    keygen.wire.encode_ends s (alloc.vec.Vec.new Std.U8)
  | keygen.wire.Request.SignProof =>
    alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 7#u8
  | keygen.wire.Request.Cubes commits ends =>
    let s := alloc.vec.Vec.deref ends
    keygen.wire.encode_cubes commits s (alloc.vec.Vec.new Std.U8)
  | keygen.wire.Request.Key vector tags1 =>
    keygen.wire.encode_opening 9#u8 vector tags1 (alloc.vec.Vec.new Std.U8)
  | keygen.wire.Request.Final vector tags1 =>
    keygen.wire.encode_opening 10#u8 vector tags1 (alloc.vec.Vec.new Std.U8)
  | keygen.wire.Request.Tags «to» about =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 11#u8
    let i ← lift (UScalar.cast .U8 «to»)
    let out1 ← alloc.vec.Vec.push out i
    let i1 ← lift (UScalar.cast .U8 about)
    alloc.vec.Vec.push out1 i1
  | keygen.wire.Request.Repair list deals forwards replies finals commits =>
    let s := alloc.vec.Vec.deref deals
    let s1 := alloc.vec.Vec.deref forwards
    let s2 ← lift (Array.to_slice (Std.Array.empty engine.Window))
    let out ←
      keygen.wire.encode_list 12#u8 list s s1 s2 (alloc.vec.Vec.new Std.U8)
    let i := alloc.vec.Vec.len replies
    let i1 ← lift (UScalar.cast .U8 i)
    let out1 ← alloc.vec.Vec.push out i1
    let i2 := alloc.vec.Vec.len replies
    let out2 ←
      keygen.wire.Request.encode_loop1 { start := 0#usize, «end» := i2 }
        replies out1
    let out3 ← keygen.wire.put_sigs finals out2
    keygen.wire.put_sigs commits out3
  | keygen.wire.Request.PairWith header item =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 13#u8
    let out1 ← keygen.seeds.Header.put header out
    keygen.seeds.Item.put item out1
  | keygen.wire.Request.Marks =>
    alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 14#u8
  | keygen.wire.Request.At «at» request =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 15#u8
    let s ← lift (Array.to_slice «at»)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let v ← keygen.wire.Request.encode request
    let s1 := alloc.vec.Vec.deref v
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  | keygen.wire.Request.Whole steps =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 16#u8
    let i := alloc.vec.Vec.len steps
    let i1 ← lift (UScalar.cast .U8 i)
    let out1 ← alloc.vec.Vec.push out i1
    let s := alloc.vec.Vec.deref steps
    keygen.wire.put_steps s 0#usize out1
partial_fixpoint

/-- [nunatak_stateless::keygen::wire::put_steps]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_steps
  (steps : Slice keygen.wire.Request) (k : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len steps
  if k < i
  then
    let r ← Slice.index_usize steps k
    let v ← keygen.wire.Request.encode r
    let s := alloc.vec.Vec.deref v
    let out1 ← link.put_string out s
    let i1 ← k + 1#usize
    keygen.wire.put_steps steps i1 out1
  else ok out
partial_fixpoint
end

/-- [nunatak_stateless::keygen::wire::unstamped]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.unstamped (bytes1 : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len bytes1
  if i > keygen.wire.STAMP
  then
    let i1 ← Slice.index_usize bytes1 0#usize
    if i1 = keygen.wire.STAMPED
    then
      let i2 ← 1#usize + keygen.wire.STAMP
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
        { start := i2 }
    else ok bytes1
  else ok bytes1

/-- [nunatak_stateless::keygen::wire::in_order::KINDS]
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.wire.in_order.KINDS : Array Std.U8 7#usize :=
  Array.make 7#usize [ 2#u8, 4#u8, 5#u8, 6#u8, 8#u8, 9#u8, 10#u8 ]

/-- [nunatak_stateless::keygen::wire::in_order]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.in_order
  (kind : Std.U8) (k : Std.Usize) (n : Std.Usize) : Result Bool := do
  let i ← k + 1#usize
  let i1 ← Array.index_usize keygen.wire.in_order.KINDS k
  if kind = i1
  then ok true
  else
    if i = n
    then
      if k = 1#usize
      then
        if kind = 3#u8
        then ok true
        else if k = 3#usize
             then ok (kind = 7#u8)
             else ok false
      else if k = 3#usize
           then ok (kind = 7#u8)
           else ok false
    else ok false

/-- [nunatak_stateless::keygen::wire::decode_opening]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.decode_opening
  (r : bytes.Reader) :
  Result ((core.result.Result ((Std.Usize × (alloc.vec.Vec Std.U32)) × (Array
    (Array Std.U8 32#usize) 4#usize)) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← keygen.wire.VALUES_CAP
    let (r3, r4) ← keygen.wire.read_values r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← keygen.wire.read_tags r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok ((val, val1), val2), r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Std.Usize × (alloc.vec.Vec Std.U32)) × (Array (Array Std.U8
            32#usize) 4#usize)) (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Std.Usize × (alloc.vec.Vec Std.U32)) × (Array (Array Std.U8
          32#usize) 4#usize)) (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Std.Usize × (alloc.vec.Vec Std.U32)) × (Array (Array Std.U8 32#usize)
        4#usize)) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_ends]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_ends
  (r : bytes.Reader) :
  Result ((core.result.Result (Std.Usize × (alloc.vec.Vec Std.U32) × (Array
    Std.U8 32#usize)) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← keygen.wire.VALUES_CAP
    let (r3, r4) ← keygen.wire.read_values r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← bytes.Reader.key r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok (val, val1, val2), r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize))
            (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize))
          (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8 32#usize))
        (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_cubes]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_cubes_loop.body
  (commits : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (ends : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
  32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
    32#usize)))) ((core.result.Result keygen.wire.Request Abort) ×
    bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (core.result.Result.Ok (keygen.wire.Request.Cubes commits ends),
      r))
  | some _ =>
    let (r1, r2) ← keygen.wire.read_ends r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let ends1 ← alloc.vec.Vec.push ends val
      ok (cont (iter1, r2, ends1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_cubes]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_cubes_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (commits : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (ends : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U32) × (Array Std.U8
  32#usize))) :
  Result ((core.result.Result keygen.wire.Request Abort) × bytes.Reader)
  := do
  loop
    (fun (iter1, r1, ends1) => keygen.wire.read_cubes_loop.body commits iter1
      r1 ends1)
    (iter, r, ends)

/-- [nunatak_stateless::keygen::wire::read_cubes]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_cubes
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.wire.Request Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.wire.read_sigs r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← bytes.Reader.byte r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let n ← lift (UScalar.cast .Usize val1)
      if n > params.PARTIES
      then ok (core.result.Result.Err Abort.Malformed, r4)
      else
        let ends :=
          alloc.vec.Vec.with_capacity (Std.Usize × (alloc.vec.Vec Std.U32) ×
            (Array Std.U8 32#usize)) n
        keygen.wire.read_cubes_loop { start := 0#usize, «end» := n } r4 val
          ends
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Request (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_optional_sig]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_optional_sig
  (r : bytes.Reader) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar => ok (core.result.Result.Ok none, r2)
    | 1#uscalar =>
      let (r3, r4) ← keygen.seeds.read_sig r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (some val1), r4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r5, r4)
    | _ => ok (core.result.Result.Err Abort.Malformed, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_shown]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_shown
  (r : bytes.Reader) :
  Result ((core.result.Result (Std.Usize × engine.Proof × (Array Std.U8
    32#usize) × (Option (alloc.vec.Vec Std.U8))) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← engine.Proof.read r2 keygen.wire.LEVELS_CAP
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← bytes.Reader.key r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← keygen.wire.read_optional_sig r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          ok (core.result.Result.Ok (val, val1, val2, val3), r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
              (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual
          ok (r9, r8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
            (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
          (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × engine.Proof × (Array Std.U8 32#usize) × (Option
        (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::decode_ends]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.decode_ends_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (proofs : alloc.vec.Vec (Std.Usize × engine.Proof × (Array Std.U8 32#usize) ×
  (Option (alloc.vec.Vec Std.U8)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec (Std.Usize × engine.Proof × (Array Std.U8 32#usize) ×
    (Option (alloc.vec.Vec Std.U8))))) ((core.result.Result keygen.wire.Request
    Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (core.result.Result.Ok (keygen.wire.Request.Ends proofs), r))
  | some _ =>
    let (r1, r2) ← keygen.wire.read_shown r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let proofs1 ← alloc.vec.Vec.push proofs val
      ok (cont (iter1, r2, proofs1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::decode_ends]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.decode_ends_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (proofs : alloc.vec.Vec (Std.Usize × engine.Proof × (Array Std.U8 32#usize) ×
  (Option (alloc.vec.Vec Std.U8)))) :
  Result ((core.result.Result keygen.wire.Request Abort) × bytes.Reader)
  := do
  loop
    (fun (iter1, r1, proofs1) => keygen.wire.decode_ends_loop.body iter1 r1
      proofs1)
    (iter, r, proofs)

/-- [nunatak_stateless::keygen::wire::decode_ends]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.decode_ends
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.wire.Request Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    if n > params.PARTIES
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let proofs :=
        alloc.vec.Vec.with_capacity (Std.Usize × engine.Proof × (Array Std.U8
          32#usize) × (Option (alloc.vec.Vec Std.U8))) n
      keygen.wire.decode_ends_loop { start := 0#usize, «end» := n } r2 proofs
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Request (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_forwards]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_forwards_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (forwards : alloc.vec.Vec keygen.seeds.Forward) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec keygen.seeds.Forward)) ((core.result.Result (alloc.vec.Vec
    keygen.seeds.Forward) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok forwards, r))
  | some _ =>
    let (r1, r2) ← keygen.seeds.Forward.read r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let forwards1 ← alloc.vec.Vec.push forwards val
      ok (cont (iter1, r2, forwards1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec keygen.seeds.Forward) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_forwards]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_forwards_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (forwards : alloc.vec.Vec keygen.seeds.Forward) :
  Result ((core.result.Result (alloc.vec.Vec keygen.seeds.Forward) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, forwards1) => keygen.wire.read_forwards_loop.body iter1 r1
      forwards1)
    (iter, r, forwards)

/-- [nunatak_stateless::keygen::wire::read_forwards]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_forwards
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec keygen.seeds.Forward) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let m ← lift (UScalar.cast .Usize val)
    if m > params.PARTIES
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let forwards := alloc.vec.Vec.with_capacity keygen.seeds.Forward m
      keygen.wire.read_forwards_loop { start := 0#usize, «end» := m } r2
        forwards
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec keygen.seeds.Forward) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_deal]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_deal
  (r : bytes.Reader) :
  Result ((core.result.Result (keygen.seeds.Header × keygen.seeds.Item) Abort)
    × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.Header.read r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← keygen.seeds.Item.read r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (val, val1), r4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.seeds.Header × keygen.seeds.Item) (core.convert.FromSame
          Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.seeds.Header × keygen.seeds.Item) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_deals]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_deals_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (deals : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)))
    ((core.result.Result (alloc.vec.Vec (keygen.seeds.Header ×
    keygen.seeds.Item)) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok deals, r))
  | some _ =>
    let (r1, r2) ← keygen.wire.read_deal r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let deals1 ← alloc.vec.Vec.push deals val
      ok (cont (iter1, r2, deals1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
          (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_deals]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_deals_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (deals : alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) :
  Result ((core.result.Result (alloc.vec.Vec (keygen.seeds.Header ×
    keygen.seeds.Item)) Abort) × bytes.Reader)
  := do
  loop
    (fun (iter1, r1, deals1) => keygen.wire.read_deals_loop.body iter1 r1
      deals1)
    (iter, r, deals)

/-- [nunatak_stateless::keygen::wire::read_deals]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_deals
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (keygen.seeds.Header ×
    keygen.seeds.Item)) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    let i ← keygen.wire.DEALS_CAP
    if n > i
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let deals :=
        alloc.vec.Vec.with_capacity (keygen.seeds.Header × keygen.seeds.Item) n
      keygen.wire.read_deals_loop { start := 0#usize, «end» := n } r2 deals
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item))
        (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_list_request]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_list_request
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.wire.Request Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_list r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← keygen.wire.read_deals r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← keygen.wire.read_forwards r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← engine.read_windows r6 keygen.wire.WINDOWS_CAP
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          ok (core.result.Result.Ok (keygen.wire.Request.List val val1 val2
            val3), r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.wire.Request (core.convert.FromSame Abort) residual
          ok (r9, r8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Request (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Request (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_repair]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_repair
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.wire.Request Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.wire.read_list_request r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | keygen.wire.Request.Start =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Hellos _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.List list deals forwards windows =>
      let (r3, r4) ← bytes.Reader.byte r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let n ← lift (UScalar.cast .Usize val1)
        let b ← alloc.vec.Vec.is_empty Global windows
        if b
        then
          if n != 4#usize
          then ok (core.result.Result.Err Abort.Malformed, r4)
          else
            let (r5, r6) ← keygen.wire.read_replies r4
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (r7, r8) ← keygen.wire.read_sigs r6
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (r9, r10) ← keygen.wire.read_sigs r8
                let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf4 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  ok (core.result.Result.Ok (keygen.wire.Request.Repair list
                    deals forwards val2 val3 val4), r10)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r11 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      keygen.wire.Request (core.convert.FromSame Abort)
                      residual
                  ok (r11, r10)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    keygen.wire.Request (core.convert.FromSame Abort) residual
                ok (r9, r8)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  keygen.wire.Request (core.convert.FromSame Abort) residual
              ok (r7, r6)
        else ok (core.result.Result.Err Abort.Malformed, r4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Request (core.convert.FromSame Abort) residual
        ok (r5, r4)
    | keygen.wire.Request.Forward _ _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Commit _ _ _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Prove _ _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Ends _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.SignProof =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Cubes _ _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Key _ _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Final _ _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Tags _ _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Repair _ _ _ _ _ _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.PairWith _ _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Marks =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.At _ _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
    | keygen.wire.Request.Whole _ =>
      ok (core.result.Result.Err Abort.Malformed, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Request (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_hellos]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_hellos_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec keygen.seeds.Hello) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec keygen.seeds.Hello)) ((core.result.Result (alloc.vec.Vec
    keygen.seeds.Hello) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, r))
  | some _ =>
    let (r1, r2) ← keygen.seeds.Hello.read r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec keygen.seeds.Hello) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_hellos]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_hellos_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec keygen.seeds.Hello) :
  Result ((core.result.Result (alloc.vec.Vec keygen.seeds.Hello) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => keygen.wire.read_hellos_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [nunatak_stateless::keygen::wire::read_hellos]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_hellos
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec keygen.seeds.Hello) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    if n > params.PARTIES
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let out := alloc.vec.Vec.with_capacity keygen.seeds.Hello n
      keygen.wire.read_hellos_loop { start := 0#usize, «end» := n } r2 out
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec keygen.seeds.Hello) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_certificate]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_certificate
  (r : bytes.Reader) :
  Result ((core.result.Result (Option keygen.seeds.Certificate) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar => ok (core.result.Result.Ok none, r2)
    | 1#uscalar =>
      let (r3, r4) ← keygen.seeds.Certificate.read r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (some val1), r4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option keygen.seeds.Certificate) (core.convert.FromSame Abort)
            residual
        ok (r5, r4)
    | _ => ok (core.result.Result.Err Abort.Malformed, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option keygen.seeds.Certificate) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Request}::step]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Request.step
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result keygen.wire.Request Abort)
  := do
  let r ← bytes.Reader.new bytes1
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar =>
      let b ← bytes.Reader.done r2
      if b
      then ok (core.result.Result.Ok keygen.wire.Request.Start)
      else ok (core.result.Result.Err Abort.Malformed)
    | 1#uscalar =>
      let (r3, r4) ← keygen.wire.read_hellos r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok (keygen.wire.Request.Hellos val1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 2#uscalar =>
      let (r3, r4) ← keygen.wire.read_list_request r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok val1)
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 3#uscalar =>
      let (r3, r4) ← keygen.seeds.read_list r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.seeds.Hello.read r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b ← bytes.Reader.done r6
          if b
          then
            ok (core.result.Result.Ok (keygen.wire.Request.Forward val1 val2))
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Request (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 4#uscalar =>
      let (r3, r4) ← keygen.wire.read_certificate r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i ← keygen.wire.VALUES_CAP
        let (r5, r6) ← keygen.wire.read_values r4 i
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r7, r8) ← engine.read_windows r6 keygen.wire.WINDOWS_CAP
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let b ← bytes.Reader.done r8
            if b
            then
              ok (core.result.Result.Ok (keygen.wire.Request.Commit val1 val2
                val3))
            else ok (core.result.Result.Err Abort.Malformed)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.wire.Request (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Request (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 5#uscalar =>
      let i ← keygen.wire.VALUES_CAP
      let (r3, r4) ← keygen.wire.read_values r2 i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← engine.read_windows r4 keygen.wire.WINDOWS_CAP
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b ← bytes.Reader.done r6
          if b
          then ok (core.result.Result.Ok (keygen.wire.Request.Prove val1 val2))
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Request (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 6#uscalar =>
      let (r3, r4) ← keygen.wire.decode_ends r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok val1)
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 7#uscalar =>
      let b ← bytes.Reader.done r2
      if b
      then ok (core.result.Result.Ok keygen.wire.Request.SignProof)
      else ok (core.result.Result.Err Abort.Malformed)
    | 8#uscalar =>
      let (r3, r4) ← keygen.wire.read_cubes r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok val1)
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 9#uscalar =>
      let (r3, r4) ← keygen.wire.decode_opening r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (vector, tags1) := val1
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok (keygen.wire.Request.Key vector tags1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 10#uscalar =>
      let (r3, r4) ← keygen.wire.decode_opening r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (vector, tags1) := val1
        let b ← bytes.Reader.done r4
        if b
        then
          ok (core.result.Result.Ok (keygen.wire.Request.Final vector tags1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 11#uscalar =>
      let (r3, r4) ← keygen.seeds.read_party r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.seeds.read_party r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b ← bytes.Reader.done r6
          if b
          then ok (core.result.Result.Ok (keygen.wire.Request.Tags val1 val2))
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Request (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 12#uscalar =>
      let (r3, r4) ← keygen.wire.read_repair r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok val1)
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 13#uscalar =>
      let (r3, r4) ← keygen.seeds.Header.read r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.seeds.Item.read r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b ← bytes.Reader.done r6
          if b
          then
            ok (core.result.Result.Ok (keygen.wire.Request.PairWith val1 val2))
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Request (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 14#uscalar =>
      let b ← bytes.Reader.done r2
      if b
      then ok (core.result.Result.Ok keygen.wire.Request.Marks)
      else ok (core.result.Result.Err Abort.Malformed)
    | _ => ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.wire.Request (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::wire::read_step]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_step
  (r : bytes.Reader) (k : Std.Usize) (n : Std.Usize) :
  Result ((core.result.Result keygen.wire.Request Abort) × bytes.Reader)
  := do
  let i ← keygen.wire.STEP_CAP
  let (r1, r2) ← bytes.Reader.string r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← core.slice.Slice.is_empty val
    if b
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let i1 ← Slice.index_usize val 0#usize
      let b1 ← keygen.wire.in_order i1 k n
      if b1
      then let r3 ← keygen.wire.Request.step val
           ok (r3, r2)
      else ok (core.result.Result.Err Abort.Malformed, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Request (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_steps]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_steps_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (steps : alloc.vec.Vec keygen.wire.Request) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec keygen.wire.Request)) ((core.result.Result (alloc.vec.Vec
    keygen.wire.Request) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok steps, r))
  | some k =>
    let (r1, r2) ← keygen.wire.read_step r k n
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let steps1 ← alloc.vec.Vec.push steps val
      ok (cont (iter1, r2, steps1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec keygen.wire.Request) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_steps]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_steps_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader) (n : Std.Usize)
  (steps : alloc.vec.Vec keygen.wire.Request) :
  Result ((core.result.Result (alloc.vec.Vec keygen.wire.Request) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, steps1) => keygen.wire.read_steps_loop.body n iter1 r1
      steps1)
    (iter, r, steps)

/-- [nunatak_stateless::keygen::wire::read_steps]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_steps
  (r : bytes.Reader) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec keygen.wire.Request) Abort) ×
    bytes.Reader)
  := do
  let steps := alloc.vec.Vec.with_capacity keygen.wire.Request n
  keygen.wire.read_steps_loop { start := 0#usize, «end» := n } r n steps

/-- [nunatak_stateless::keygen::wire::read_whole]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_whole
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.wire.Request Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ri ← core.ops.range.RangeInclusive.new 2#usize keygen.wire.STEPS_CAP
    let n ← lift (UScalar.cast .Usize val)
    let b ←
      core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
        core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri n
    if b
    then
      let (r3, r4) ← keygen.wire.read_steps r2 n
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b1 ← bytes.Reader.done r4
        if b1
        then ok (core.result.Result.Ok (keygen.wire.Request.Whole val1), r4)
        else ok (core.result.Result.Err Abort.Malformed, r4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Request (core.convert.FromSame Abort) residual
        ok (r5, r4)
    else ok (core.result.Result.Err Abort.Malformed, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Request (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Request}::bare]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Request.bare
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result keygen.wire.Request Abort)
  := do
  let r ← bytes.Reader.new bytes1
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 15#uscalar =>
      let (r3, _) ← bytes.Reader.view r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s ← lift (Array.to_slice val1)
        let i := Slice.len s
        let i1 ← 1#usize + i
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
            { start := i1 }
        let r4 ← keygen.wire.Request.step s1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (keygen.wire.Request.At val1 val2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Request (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Request (core.convert.FromSame Abort) residual
    | 16#uscalar => let (r3, _) ← keygen.wire.read_whole r2
                    ok r3
    | _ => keygen.wire.Request.step bytes1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.wire.Request (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Request}::decode]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Request.decode
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result keygen.wire.Request Abort)
  := do
  let s ← keygen.wire.unstamped bytes1
  keygen.wire.Request.bare s

/-- [nunatak_stateless::keygen::wire::stamped]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.stamped
  (stamp : Array Std.U8 32#usize) (message : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ keygen.wire.STAMPED ] :
      Array Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s ← lift (Array.to_slice stamp)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 message

/-- [nunatak_stateless::keygen::wire::answers]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.answers
  (purpose : Array Std.U8 64#usize) (party1 : Std.Usize)
  (request : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 97#u8, 110#u8,
        115#u8, 119#u8, 101#u8, 114#u8, 115#u8
        ]))
  let c ← bytes.Code.new
  let s1 ← lift (Array.to_slice purpose)
  let c1 ← bytes.Code.fixed c s1
  let i ← lift (UScalar.cast .U32 party1)
  let c2 ← bytes.Code.number c1 i
  let c3 ← bytes.Code.string c2 request
  let s2 := alloc.vec.Vec.deref c3.bytes
  oracle.view s s2

/-- [nunatak_stateless::keygen::wire::put_vector]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_vector
  (kind : Std.U8) (values : Slice Std.U32)
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out kind
  let out2 ← keygen.wire.put_values values out1
  keygen.wire.put_tags tags1 out2

/-- [nunatak_stateless::keygen::wire::put_provers]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.put_provers_loop.body
  (p : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize p k
    let i1 ← lift (UScalar.cast .U8 i)
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::wire::put_provers]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.put_provers_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.put_provers_loop.body p iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::put_provers]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_provers
  (p : Slice Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out 8#u8
  let i := Slice.len p
  let i1 ← lift (UScalar.cast .U8 i)
  let out2 ← alloc.vec.Vec.push out1 i1
  let i2 := Slice.len p
  keygen.wire.put_provers_loop { start := 0#usize, «end» := i2 } p out2

/-- [nunatak_stateless::keygen::wire::put_pairs]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.put_pairs_loop.body
  (m : Slice (Std.Usize × Std.Usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (i, _) ← Slice.index_usize m k
    let i1 ← lift (UScalar.cast .U8 i)
    let out1 ← alloc.vec.Vec.push out i1
    let (_, i2) ← Slice.index_usize m k
    let i3 ← lift (UScalar.cast .U8 i2)
    let out2 ← alloc.vec.Vec.push out1 i3
    ok (cont (iter1, out2))

/-- [nunatak_stateless::keygen::wire::put_pairs]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.put_pairs_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.put_pairs_loop.body m iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::put_pairs]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_pairs
  (kind : Std.U8) (m : Slice (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out kind
  let i := Slice.len m
  let i1 ← lift (UScalar.cast .U8 i)
  let out2 ← alloc.vec.Vec.push out1 i1
  let i2 := Slice.len m
  keygen.wire.put_pairs_loop { start := 0#usize, «end» := i2 } m out2

/-- [nunatak_stateless::keygen::wire::put_last]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.put_last_loop.body
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) replies k
    let s := alloc.vec.Vec.deref v
    let out1 ← keygen.wire.put_values s out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::wire::put_last]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.put_last_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.put_last_loop.body replies iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::put_last]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_last
  (x : Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
  (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
  Std.U8))))) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match x with
  | none => alloc.vec.Vec.push out 0#u8
  | some t =>
    let (list, replies, finals) := t
    let out1 ← alloc.vec.Vec.push out 1#u8
    let out2 ← keygen.seeds.put_list list out1
    let i := alloc.vec.Vec.len replies
    let i1 ← lift (UScalar.cast .U8 i)
    let out3 ← alloc.vec.Vec.push out2 i1
    let i2 := alloc.vec.Vec.len replies
    let out4 ←
      keygen.wire.put_last_loop { start := 0#usize, «end» := i2 } replies out3
    keygen.wire.put_sigs finals out4

/-- [nunatak_stateless::keygen::wire::put_shown_list]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_shown_list
  (x : Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec (Std.Usize
  × (alloc.vec.Vec Std.U8))))) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match x with
  | none => alloc.vec.Vec.push out 0#u8
  | some p =>
    let (list, sigs) := p
    let out1 ← alloc.vec.Vec.push out 1#u8
    let out2 ← keygen.seeds.put_list list out1
    keygen.wire.put_sigs sigs out2

/-- [nunatak_stateless::keygen::wire::put_mark]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_mark
  (x : Option ((alloc.vec.Vec keygen.seeds.Header) × keygen.seeds.Certificate))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match x with
  | none => alloc.vec.Vec.push out 0#u8
  | some p =>
    let (list, certificate) := p
    let out1 ← alloc.vec.Vec.push out 1#u8
    let out2 ← keygen.seeds.put_list list out1
    keygen.seeds.Certificate.put certificate out2

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Reply}::encode]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Reply.encode
  (self : keygen.wire.Reply) : Result (alloc.vec.Vec Std.U8) := do
  match self with
  | keygen.wire.Reply.Hello h =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 0#u8
    keygen.seeds.Hello.put h out
  | keygen.wire.Reply.Deal d =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 1#u8
    keygen.seeds.Dealing.put d out
  | keygen.wire.Reply.Accept sig points =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 2#u8
    let s := alloc.vec.Vec.deref sig
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let s1 := alloc.vec.Vec.deref points
    keygen.wire.put_points s1 out1
  | keygen.wire.Reply.Complaint c =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 3#u8
    keygen.seeds.Complaint.put c out
  | keygen.wire.Reply.Missing m =>
    let s := alloc.vec.Vec.deref m
    keygen.wire.put_pairs 4#u8 s (alloc.vec.Vec.new Std.U8)
  | keygen.wire.Reply.Forward f =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 5#u8
    keygen.seeds.Forward.put f out
  | keygen.wire.Reply.Commit sig points =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 6#u8
    let out1 ←
      match sig with
      | none => alloc.vec.Vec.push out 0#u8
      | some s =>
        do
        let out2 ← alloc.vec.Vec.push out 1#u8
        let s1 := alloc.vec.Vec.deref s
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
    let s := alloc.vec.Vec.deref points
    keygen.wire.put_points s out1
  | keygen.wire.Reply.Proof proof tags1 =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 7#u8
    let out1 ← engine.Proof.put proof out
    keygen.wire.put_tags tags1 out1
  | keygen.wire.Reply.Complain p =>
    let s := alloc.vec.Vec.deref p
    keygen.wire.put_provers s (alloc.vec.Vec.new Std.U8)
  | keygen.wire.Reply.ProofSig s =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 9#u8
    let s1 := alloc.vec.Vec.deref s
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  | keygen.wire.Reply.Ends ends tags1 =>
    let s := alloc.vec.Vec.deref ends
    keygen.wire.put_vector 10#u8 s tags1 (alloc.vec.Vec.new Std.U8)
  | keygen.wire.Reply.Vector values tags1 =>
    let s := alloc.vec.Vec.deref values
    keygen.wire.put_vector 11#u8 s tags1 (alloc.vec.Vec.new Std.U8)
  | keygen.wire.Reply.Final sig given =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 12#u8
    let s := alloc.vec.Vec.deref sig
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let s1 := alloc.vec.Vec.deref given
    keygen.wire.put_given s1 out1
  | keygen.wire.Reply.Given g =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 13#u8
    keygen.wire.Given.put g out
  | keygen.wire.Reply.Marks mark commits last =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 14#u8
    let out1 ← keygen.wire.put_mark mark out
    let out2 ← keygen.wire.put_shown_list commits out1
    keygen.wire.put_last last out2

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Reply}::named]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Reply.named
  (self : keygen.wire.Reply) (answers : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice answers)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let v ← keygen.wire.Reply.encode self
  let s1 := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [nunatak_stateless::keygen::wire::read_provers]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_provers_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec Std.Usize)) ((core.result.Result (alloc.vec.Vec Std.Usize)
    Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, r))
  | some _ =>
    let (r1, r2) ← keygen.seeds.read_party r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.Usize) (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_provers]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_provers_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.Usize) Abort) × bytes.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => keygen.wire.read_provers_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [nunatak_stateless::keygen::wire::read_provers]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_provers
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec Std.Usize) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    if n > params.PARTIES
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let out := alloc.vec.Vec.with_capacity Std.Usize n
      keygen.wire.read_provers_loop { start := 0#usize, «end» := n } r2 out
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.Usize) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_pair]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_pair
  (r : bytes.Reader) :
  Result ((core.result.Result (Std.Usize × Std.Usize) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← keygen.seeds.read_party r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (val, val1), r4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.Usize × Std.Usize) (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × Std.Usize) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_missing]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_missing_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec (Std.Usize × Std.Usize))) ((core.result.Result
    (alloc.vec.Vec (Std.Usize × Std.Usize)) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, r))
  | some _ =>
    let (r1, r2) ← keygen.wire.read_pair r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Std.Usize × Std.Usize)) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_missing]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_missing_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result ((core.result.Result (alloc.vec.Vec (Std.Usize × Std.Usize)) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => keygen.wire.read_missing_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [nunatak_stateless::keygen::wire::read_missing]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_missing
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (Std.Usize × Std.Usize)) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    let i ← 3#usize * params.PARTIES
    if n > i
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let out := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) n
      keygen.wire.read_missing_loop { start := 0#usize, «end» := n } r2 out
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Std.Usize × Std.Usize)) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_last]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_last
  (r : bytes.Reader) :
  Result ((core.result.Result (Option ((alloc.vec.Vec keygen.seeds.Header) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8))))) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar => ok (core.result.Result.Ok none, r2)
    | 1#uscalar =>
      let (r3, r4) ← keygen.seeds.read_list r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← bytes.Reader.byte r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let n ← lift (UScalar.cast .Usize val2)
          if n != 4#usize
          then ok (core.result.Result.Err Abort.Malformed, r6)
          else
            let (r7, r8) ← keygen.wire.read_replies r6
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let (r9, r10) ← keygen.wire.read_sigs r8
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                ok (core.result.Result.Ok (some (val1, val3, val4)), r10)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r11 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (Option ((alloc.vec.Vec keygen.seeds.Header) ×
                    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
                    (Std.Usize × (alloc.vec.Vec Std.U8)))))
                    (core.convert.FromSame Abort) residual
                ok (r11, r10)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
                  (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Std.Usize ×
                  (alloc.vec.Vec Std.U8))))) (core.convert.FromSame Abort)
                  residual
              ok (r9, r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
              (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Std.Usize ×
              (alloc.vec.Vec Std.U8))))) (core.convert.FromSame Abort) residual
          ok (r7, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
            (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Std.Usize ×
            (alloc.vec.Vec Std.U8))))) (core.convert.FromSame Abort) residual
        ok (r5, r4)
    | _ => ok (core.result.Result.Err Abort.Malformed, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
        (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
        Std.U8))))) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_shown_list]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_shown_list
  (r : bytes.Reader) :
  Result ((core.result.Result (Option ((alloc.vec.Vec keygen.seeds.Header) ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar => ok (core.result.Result.Ok none, r2)
    | 1#uscalar =>
      let (r3, r4) ← keygen.seeds.read_list r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.wire.read_sigs r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (some (val1, val2)), r6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
              (Std.Usize × (alloc.vec.Vec Std.U8))))) (core.convert.FromSame
              Abort) residual
          ok (r7, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
            (Std.Usize × (alloc.vec.Vec Std.U8))))) (core.convert.FromSame
            Abort) residual
        ok (r5, r4)
    | _ => ok (core.result.Result.Err Abort.Malformed, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option ((alloc.vec.Vec keygen.seeds.Header) × (alloc.vec.Vec
        (Std.Usize × (alloc.vec.Vec Std.U8))))) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_mark]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_mark
  (r : bytes.Reader) :
  Result ((core.result.Result (Option ((alloc.vec.Vec keygen.seeds.Header) ×
    keygen.seeds.Certificate)) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar => ok (core.result.Result.Ok none, r2)
    | 1#uscalar =>
      let (r3, r4) ← keygen.seeds.read_list r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.seeds.Certificate.read r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (some (val1, val2)), r6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option ((alloc.vec.Vec keygen.seeds.Header) ×
              keygen.seeds.Certificate)) (core.convert.FromSame Abort) residual
          ok (r7, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option ((alloc.vec.Vec keygen.seeds.Header) ×
            keygen.seeds.Certificate)) (core.convert.FromSame Abort) residual
        ok (r5, r4)
    | _ => ok (core.result.Result.Err Abort.Malformed, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option ((alloc.vec.Vec keygen.seeds.Header) ×
        keygen.seeds.Certificate)) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Reply}::decode]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Reply.decode
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result keygen.wire.Reply Abort)
  := do
  let r ← bytes.Reader.new bytes1
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar =>
      let (r3, r4) ← keygen.seeds.Hello.read r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok (keygen.wire.Reply.Hello val1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 1#uscalar =>
      let (r3, r4) ← keygen.seeds.Dealing.read r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok (keygen.wire.Reply.Deal val1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 2#uscalar =>
      let (r3, r4) ← keygen.seeds.read_sig r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.wire.read_points r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b ← bytes.Reader.done r6
          if b
          then ok (core.result.Result.Ok (keygen.wire.Reply.Accept val1 val2))
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Reply (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 3#uscalar =>
      let (r3, r4) ← keygen.seeds.Complaint.read r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok (keygen.wire.Reply.Complaint val1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 4#uscalar =>
      let (r3, r4) ← keygen.wire.read_missing r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok (keygen.wire.Reply.Missing val1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 5#uscalar =>
      let (r3, r4) ← keygen.seeds.Forward.read r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok (keygen.wire.Reply.Forward val1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 6#uscalar =>
      let (r3, r4) ← keygen.wire.read_optional_sig r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.wire.read_points r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b ← bytes.Reader.done r6
          if b
          then ok (core.result.Result.Ok (keygen.wire.Reply.Commit val1 val2))
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Reply (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 7#uscalar =>
      let (r3, r4) ← engine.Proof.read r2 keygen.wire.LEVELS_CAP
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.wire.read_tags r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b ← bytes.Reader.done r6
          if b
          then ok (core.result.Result.Ok (keygen.wire.Reply.Proof val1 val2))
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Reply (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 8#uscalar =>
      let (r3, r4) ← keygen.wire.read_provers r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok (keygen.wire.Reply.Complain val1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 9#uscalar =>
      let (r3, r4) ← keygen.seeds.read_sig r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok (keygen.wire.Reply.ProofSig val1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 10#uscalar =>
      let i ← keygen.wire.VALUES_CAP
      let (r3, r4) ← keygen.wire.read_values r2 i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.wire.read_tags r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b ← bytes.Reader.done r6
          if b
          then ok (core.result.Result.Ok (keygen.wire.Reply.Ends val1 val2))
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Reply (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 11#uscalar =>
      let i ← keygen.wire.VALUES_CAP
      let (r3, r4) ← keygen.wire.read_values r2 i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.wire.read_tags r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b ← bytes.Reader.done r6
          if b
          then ok (core.result.Result.Ok (keygen.wire.Reply.Vector val1 val2))
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Reply (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 12#uscalar =>
      let (r3, r4) ← keygen.seeds.read_sig r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.wire.read_given r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b ← bytes.Reader.done r6
          if b
          then ok (core.result.Result.Ok (keygen.wire.Reply.Final val1 val2))
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Reply (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 13#uscalar =>
      let (r3, r4) ← keygen.wire.Given.read r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← bytes.Reader.done r4
        if b
        then ok (core.result.Result.Ok (keygen.wire.Reply.Given val1))
        else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | 14#uscalar =>
      let (r3, r4) ← keygen.wire.read_mark r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← keygen.wire.read_shown_list r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r7, r8) ← keygen.wire.read_last r6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let b ← bytes.Reader.done r8
            if b
            then
              ok (core.result.Result.Ok (keygen.wire.Reply.Marks val1 val2
                val3))
            else ok (core.result.Result.Err Abort.Malformed)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.wire.Reply (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.wire.Reply (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Reply (core.convert.FromSame Abort) residual
    | _ => ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.wire.Reply (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Reply}::decode_named]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Reply.decode_named
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × keygen.wire.Reply)
    Abort)
  := do
  let i := Slice.len bytes1
  if i < 64#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let answers := Array.repeat 64#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut answers)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes1
        { «end» := 64#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let answers1 := to_slice_mut_back s2
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
        { start := 64#usize }
    let r ← keygen.wire.Reply.decode s3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (answers1, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × keygen.wire.Reply) (core.convert.FromSame
        Abort) residual

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Delivery}::encode]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Delivery.encode
  (self : keygen.wire.Delivery) : Result (alloc.vec.Vec Std.U8) := do
  let out ← keygen.wire.put_sigs self.finals (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref self.given
  let out1 ← keygen.wire.put_given s out
  let i ← lift (UScalar.cast_fromBool .U8 self.last)
  alloc.vec.Vec.push out1 i

/-- [nunatak_stateless::keygen::wire::{nunatak_stateless::keygen::wire::Delivery}::decode]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.Delivery.decode
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result keygen.wire.Delivery Abort)
  := do
  let s ← keygen.wire.unstamped bytes1
  let r ← bytes.Reader.new s
  let (r1, r2) ← keygen.wire.read_sigs r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← keygen.wire.read_given r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← bytes.Reader.byte r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        match val2 with
        | 0#uscalar =>
          let b ← bytes.Reader.done r6
          if b
          then
            ok (core.result.Result.Ok
              { finals := val, given := val1, last := false })
          else ok (core.result.Result.Err Abort.Malformed)
        | 1#uscalar =>
          let b ← bytes.Reader.done r6
          if b
          then
            ok (core.result.Result.Ok
              { finals := val, given := val1, last := true })
          else ok (core.result.Result.Err Abort.Malformed)
        | _ => ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.wire.Delivery (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.wire.Delivery (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.wire.Delivery (core.convert.FromSame Abort) residual

end nunatak_stateless
