-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
import Rust.NunatakStatelessKeygen.Funs.Bytes
import Rust.NunatakStatelessKeygen.Funs.CoreSrcDefault
import Rust.NunatakStatelessKeygen.Funs.Ext
import Rust.NunatakStatelessKeygen.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::keygen::seeds::{impl core::ops::drop::Drop for nunatak_stateless::keygen::seeds::Bytes}::drop]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Bytes.Insts.CoreOpsDropDrop.drop
  (self : keygen.seeds.Bytes) : Result keygen.seeds.Bytes := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) self.b
  ok { self with b := a }

/-- [nunatak_stateless::keygen::seeds::{impl core::default::Default for nunatak_stateless::keygen::seeds::Part}::default]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Part.Insts.CoreDefaultDefault.default
  : Result keygen.seeds.Part := do
  let a ← core.default.DefaultArray.default 32#usize core.default.DefaultU8
  ok { draw := (core.default.DefaultU8.default), p := a }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::default::Default for nunatak_stateless::keygen::seeds::Part}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Part.Insts.CoreDefaultDefault : core.default.Default
  keygen.seeds.Part := {
  default := keygen.seeds.Part.Insts.CoreDefaultDefault.default
}

/-- [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Part}::clone]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Part.Insts.CoreCloneClone.clone
  (self : keygen.seeds.Part) : Result keygen.seeds.Part := do
  ok self

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Part}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Part.Insts.CoreCloneClone : core.clone.Clone keygen.seeds.Part
  := {
  clone := keygen.seeds.Part.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::marker::Copy for nunatak_stateless::keygen::seeds::Part}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Part.Insts.CoreMarkerCopy : core.marker.Copy keygen.seeds.Part
  := {
  cloneInst := keygen.seeds.Part.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl zeroize::DefaultIsZeroes for nunatak_stateless::keygen::seeds::Part}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Part.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  keygen.seeds.Part := {
  coremarkerCopyInst := keygen.seeds.Part.Insts.CoreMarkerCopy
  coredefaultDefaultInst := keygen.seeds.Part.Insts.CoreDefaultDefault
}

/-- [nunatak_stateless::keygen::seeds::needed]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.needed_loop0_loop0.body
  (me : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != i
    then
      if l != me
      then let out1 ← alloc.vec.Vec.push out (i, l)
           ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::seeds::needed]: loop 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.needed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (i : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => keygen.seeds.needed_loop0_loop0.body me i iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::seeds::needed]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.needed_loop0.body
  (list : alloc.vec.Vec keygen.seeds.Header) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Header) list k
    let out1 ←
      keygen.seeds.needed_loop0_loop0
        { start := 0#usize, «end» := params.PARTIES } me out h.from
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::seeds::needed]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.needed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (me : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => keygen.seeds.needed_loop0.body list me iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::seeds::needed]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.needed
  (list : alloc.vec.Vec keygen.seeds.Header) (me : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i := alloc.vec.Vec.len list
  keygen.seeds.needed_loop0 { start := 0#usize, «end» := i } list me
    (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Bytes}::put]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Bytes.put
  (self : keygen.seeds.Bytes) (dealer : Std.Usize) (set : Std.Usize)
  (b : Array Std.U8 32#usize) :
  Result keygen.seeds.Bytes
  := do
  let (a, index_mut_back) ← Array.index_mut_usize self.b dealer
  let a1 ← Array.update a set b
  let (a2, index_mut_back1) ← Array.index_mut_usize self.held dealer
  let a3 ← Array.update a2 set true
  let a4 := index_mut_back a1
  let a5 := index_mut_back1 a3
  ok { b := a4, held := a5 }

/-- [nunatak_stateless::keygen::seeds::{impl core::default::Default for nunatak_stateless::keygen::seeds::Bytes}::default]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Bytes.Insts.CoreDefaultDefault.default
  : Result keygen.seeds.Bytes := do
  let a ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      4#usize (core.default.DefaultArray 32#usize core.default.DefaultU8))
  let a1 ←
    core.default.DefaultArray.default 4#usize (core.default.DefaultArray
      4#usize Bool.Insts.CoreDefaultDefault)
  ok { b := a, held := a1 }

/-- [nunatak_stateless::keygen::wire::put_sigs]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.put_sigs_loop.body
  (s : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U8))) s k
    let i1 ← lift (UScalar.cast .U8 i)
    let out1 ← alloc.vec.Vec.push out i1
    let (_, v) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U8))) s k
    let s1 := alloc.vec.Vec.deref v
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [nunatak_stateless::keygen::wire::put_sigs]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.put_sigs_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.wire.put_sigs_loop.body s iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::wire::put_sigs]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.put_sigs
  (s : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len s
  let i1 ← lift (UScalar.cast .U8 i)
  let out1 ← alloc.vec.Vec.push out i1
  let i2 := alloc.vec.Vec.len s
  keygen.wire.put_sigs_loop { start := 0#usize, «end» := i2 } s out1

/-- [nunatak_stateless::keygen::seeds::read_party]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.read_party
  (r : bytes.Reader) :
  Result ((core.result.Result Std.Usize Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let x ← lift (UScalar.cast .Usize val)
    if x >= params.PARTIES
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else ok (core.result.Result.Ok x, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::read_sig]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.read_sig
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.take r ext.ID_SIG_LEN
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
    ok (core.result.Result.Ok v, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_signed]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_signed
  (r : bytes.Reader) :
  Result ((core.result.Result (Std.Usize × (alloc.vec.Vec Std.U8)) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← keygen.seeds.read_sig r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (val, val1), r4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.Usize × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::read_sigs]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.read_sigs_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))) ((core.result.Result
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) Abort) ×
    bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, r))
  | some _ =>
    let (r1, r2) ← keygen.wire.read_signed r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::wire::read_sigs]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.read_sigs_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U8))) Abort) × bytes.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => keygen.wire.read_sigs_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [nunatak_stateless::keygen::wire::read_sigs]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.read_sigs
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U8))) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    if n > params.PARTIES
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let out :=
        alloc.vec.Vec.with_capacity (Std.Usize × (alloc.vec.Vec Std.U8)) n
      keygen.wire.read_sigs_loop { start := 0#usize, «end» := n } r2 out
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::wire::distinct]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.wire.distinct_loop.body
  (s : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (seen : Array Bool 4#usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool 4#usize)
    × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    let (iter2, ok2) ←
      if ok1
      then
        do
        let (i, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × (alloc.vec.Vec Std.U8))) s k
        let b : Bool ←
          if i < params.PARTIES
          then
            do
            let (i1, _) ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (Std.Usize × (alloc.vec.Vec Std.U8))) s k
            let b1 ← Array.index_usize seen i1
            ok (¬ b1)
          else ok false
        ok (iter1, b)
      else ok (iter1, false)
    if ok2
    then
      let (i, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          (alloc.vec.Vec Std.U8))) s k
      let a ← Array.update seen i true
      ok (cont (iter2, a, true))
    else ok (cont (iter2, seen, false))

/-- [nunatak_stateless::keygen::wire::distinct]: loop 0:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.wire.distinct_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (seen : Array Bool 4#usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, seen1, ok2) => keygen.wire.distinct_loop.body s iter1 seen1
      ok2)
    (iter, seen, ok1)

/-- [nunatak_stateless::keygen::wire::distinct]:
    Source: 'nunatak-stateless/src/keygen/wire.rs' -/
def _root_.nunatak_stateless.keygen.wire.distinct
  (s : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) : Result Bool := do
  let seen := Array.repeat 4#usize false
  let i := alloc.vec.Vec.len s
  keygen.wire.distinct_loop { start := 0#usize, «end» := i } s seen true

/-- [nunatak_stateless::keygen::seeds::statement]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.statement
  (purpose : Array Std.U8 64#usize) (signer : Std.Usize) (kind : Slice Std.U8)
  (body : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 115#u8, 105#u8, 103#u8, 110#u8, 101#u8, 100#u8 ]))
  let c ← bytes.Code.new
  let s1 ← lift (Array.to_slice purpose)
  let c1 ← bytes.Code.fixed c s1
  let i ← lift (UScalar.cast .U32 signer)
  let c2 ← bytes.Code.number c1 i
  let c3 ← bytes.Code.string c2 kind
  let c4 ← bytes.Code.string c3 body
  let s2 := alloc.vec.Vec.deref c4.bytes
  oracle.view s s2

/-- [nunatak_stateless::keygen::seeds::signed]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.signed
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (signer : Std.Usize) (kind : Slice Std.U8)
  (body : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  if signer < params.PARTIES
  then
    let v ← Array.index_usize ids signer
    let s := alloc.vec.Vec.deref v
    let a ← keygen.seeds.statement purpose signer kind body
    ext.verify s a sig
  else ok false

/-- [nunatak_stateless::keygen::seeds::FAULTS]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.seeds.FAULTS : Std.Usize := 1#usize

/-- [nunatak_stateless::keygen::seeds::QUORUM]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.seeds.QUORUM : Result Std.Usize := do
  let i ← 2#usize * keygen.seeds.FAULTS
  i + 1#usize

/-- [nunatak_stateless::keygen::seeds::table_digest]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.table_digest_loop.body
  (dealer : Std.Usize) (t : Array (Array Std.U8 64#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (code1 : bytes.Code) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Code)
    bytes.Code)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done code1)
  | some l =>
    if l != dealer
    then
      let a ← Array.index_usize t l
      let s ← lift (Array.to_slice a)
      let code2 ← bytes.Code.fixed code1 s
      ok (cont (iter1, code2))
    else ok (cont (iter1, code1))

/-- [nunatak_stateless::keygen::seeds::table_digest]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.table_digest_loop
  (iter : core.ops.range.Range Std.Usize) (dealer : Std.Usize)
  (t : Array (Array Std.U8 64#usize) 4#usize) (code1 : bytes.Code) :
  Result bytes.Code
  := do
  loop
    (fun (iter1, code2) => keygen.seeds.table_digest_loop.body dealer t iter1
      code2)
    (iter, code1)

/-- [nunatak_stateless::keygen::seeds::table_digest]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.table_digest
  (purpose : Array Std.U8 64#usize) (dealer : Std.Usize)
  (t : Array (Array Std.U8 64#usize) 4#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice purpose)
  let c1 ← bytes.Code.fixed c s
  let i ← lift (UScalar.cast .U32 dealer)
  let code1 ← bytes.Code.number c1 i
  let code2 ←
    keygen.seeds.table_digest_loop
      { start := 0#usize, «end» := params.PARTIES } dealer t code1
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 116#u8, 97#u8, 98#u8, 108#u8, 101#u8 ]))
  let s2 := alloc.vec.Vec.deref code2.bytes
  oracle.view s1 s2

/-- [nunatak_stateless::keygen::seeds::list_digest]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.list_digest_loop.body
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (iter : core.ops.range.Range Std.Usize) (code1 : bytes.Code) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Code)
    bytes.Code)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done code1)
  | some k =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Header) list k
    let i ← lift (UScalar.cast .U32 h.from)
    let c ← bytes.Code.number code1 i
    let h1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Header) list k
    let h2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Header) list k
    let a ← keygen.seeds.table_digest purpose h1.from h2.table
    let s ← lift (Array.to_slice a)
    let code2 ← bytes.Code.fixed c s
    ok (cont (iter1, code2))

/-- [nunatak_stateless::keygen::seeds::list_digest]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.list_digest_loop
  (iter : core.ops.range.Range Std.Usize) (purpose : Array Std.U8 64#usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (code1 : bytes.Code) :
  Result bytes.Code
  := do
  loop
    (fun (iter1, code2) => keygen.seeds.list_digest_loop.body purpose list
      iter1 code2)
    (iter, code1)

/-- [nunatak_stateless::keygen::seeds::list_digest]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.list_digest
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  :
  Result (Array Std.U8 64#usize)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice purpose)
  let c1 ← bytes.Code.fixed c s
  let i := alloc.vec.Vec.len list
  let i1 ← lift (UScalar.cast .U32 i)
  let code1 ← bytes.Code.number c1 i1
  let i2 := alloc.vec.Vec.len list
  let code2 ←
    keygen.seeds.list_digest_loop { start := 0#usize, «end» := i2 } purpose
      list code1
  let s1 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 108#u8, 105#u8, 115#u8, 116#u8 ]))
  let s2 := alloc.vec.Vec.deref code2.bytes
  oracle.view s1 s2

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::put]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Header.put_loop0.body
  (i : Std.Usize) (a : Array (Array Std.U8 64#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != i
    then
      let a1 ← Array.index_usize a l
      let s ← lift (Array.to_slice a1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::put]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Header.put_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array (Array Std.U8 64#usize) 4#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.seeds.Header.put_loop0.body i a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::put]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Header.put_loop1.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v k
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::put]: loop 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Header.put_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.seeds.Header.put_loop1.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::put]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Header.put
  (self : keygen.seeds.Header) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 self.from)
  let out1 ← alloc.vec.Vec.push out i
  let out2 ← alloc.vec.Vec.push out1 self.draw
  let out3 ←
    keygen.seeds.Header.put_loop0 { start := 0#usize, «end» := params.PARTIES }
      self.from self.table out2
  let i1 := alloc.vec.Vec.len self.hashes
  let i2 ← lift (UScalar.cast .U8 i1)
  let out4 ← alloc.vec.Vec.push out3 i2
  let i3 := alloc.vec.Vec.len self.hashes
  let out5 ←
    keygen.seeds.Header.put_loop1 { start := 0#usize, «end» := i3 } self.hashes
      out4
  let s := alloc.vec.Vec.deref self.sig
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s

/-- [nunatak_stateless::keygen::seeds::put_list]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.put_list_loop.body
  (list : alloc.vec.Vec keygen.seeds.Header)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Header) list k
    let out1 ← keygen.seeds.Header.put h out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::seeds::put_list]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.put_list_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.seeds.put_list_loop.body list iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::seeds::put_list]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.put_list
  (list : alloc.vec.Vec keygen.seeds.Header) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len list
  let i1 ← lift (UScalar.cast .U8 i)
  let out1 ← alloc.vec.Vec.push out i1
  let i2 := alloc.vec.Vec.len list
  keygen.seeds.put_list_loop { start := 0#usize, «end» := i2 } list out1

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Certificate}::put]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Certificate.put
  (self : keygen.seeds.Certificate) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← keygen.wire.put_sigs self.accepts out
  let s := alloc.vec.Vec.deref self.key
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let s1 := alloc.vec.Vec.deref self.sig
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::read_hashes]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Header.read_hashes_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (hashes : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec (Array Std.U8 64#usize))) ((core.result.Result
    (alloc.vec.Vec (Array Std.U8 64#usize)) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok hashes, r))
  | some _ =>
    let (r1, r2) ← bytes.Reader.view r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let hashes1 ← alloc.vec.Vec.push hashes val
      ok (cont (iter1, r2, hashes1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Array Std.U8 64#usize)) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::read_hashes]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Header.read_hashes_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (hashes : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize)) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, hashes1) => keygen.seeds.Header.read_hashes_loop.body
      iter1 r1 hashes1)
    (iter, r, hashes)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::read_hashes]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Header.read_hashes
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize)) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let count ← lift (UScalar.cast .Usize val)
    if count >= params.PARTIES
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let hashes := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) count
      keygen.seeds.Header.read_hashes_loop { start := 0#usize, «end» := count }
        r2 hashes
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Array Std.U8 64#usize)) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::read_table]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Header.read_table_loop.body
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : bytes.Reader) (table : Array (Array Std.U8 64#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader × (Array
    (Array Std.U8 64#usize) 4#usize)) ((core.result.Result (Array (Array Std.U8
    64#usize) 4#usize) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok table, r))
  | some l =>
    if l != «from»
    then
      let (r1, r2) ← bytes.Reader.view r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← Array.update table l val
        ok (cont (iter1, r2, a))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (Array Std.U8 64#usize) 4#usize) (core.convert.FromSame
            Abort) residual
        ok (done (r3, r2))
    else ok (cont (iter1, r, table))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::read_table]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Header.read_table_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  («from» : Std.Usize) (table : Array (Array Std.U8 64#usize) 4#usize) :
  Result ((core.result.Result (Array (Array Std.U8 64#usize) 4#usize) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, table1) => keygen.seeds.Header.read_table_loop.body «from»
      iter1 r1 table1)
    (iter, r, table)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::read_table]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Header.read_table
  (r : bytes.Reader) («from» : Std.Usize) :
  Result ((core.result.Result (Array (Array Std.U8 64#usize) 4#usize) Abort) ×
    bytes.Reader)
  := do
  let a := Array.repeat 64#usize 0#u8
  let table := Array.repeat 4#usize a
  keygen.seeds.Header.read_table_loop
    { start := 0#usize, «end» := params.PARTIES } r «from» table

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::read]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Header.read
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.seeds.Header Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← bytes.Reader.byte r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← keygen.seeds.Header.read_table r4 val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← keygen.seeds.Header.read_hashes r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r9, r10) ← keygen.seeds.read_sig r8
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            ok (core.result.Result.Ok
              {
                «from» := val,
                draw := val1,
                table := val2,
                hashes := val3,
                sig := val4
              }, r10)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r11 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                keygen.seeds.Header (core.convert.FromSame Abort) residual
            ok (r11, r10)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.seeds.Header (core.convert.FromSame Abort) residual
          ok (r9, r8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.seeds.Header (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.seeds.Header (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.seeds.Header (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::read_list]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.read_list_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (list : alloc.vec.Vec keygen.seeds.Header) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec keygen.seeds.Header)) ((core.result.Result (alloc.vec.Vec
    keygen.seeds.Header) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok list, r))
  | some _ =>
    let (r1, r2) ← keygen.seeds.Header.read r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let list1 ← alloc.vec.Vec.push list val
      ok (cont (iter1, r2, list1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec keygen.seeds.Header) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::seeds::read_list]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.read_list_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (list : alloc.vec.Vec keygen.seeds.Header) :
  Result ((core.result.Result (alloc.vec.Vec keygen.seeds.Header) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, list1) => keygen.seeds.read_list_loop.body iter1 r1 list1)
    (iter, r, list)

/-- [nunatak_stateless::keygen::seeds::read_list]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.read_list
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec keygen.seeds.Header) Abort) ×
    bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let count ← lift (UScalar.cast .Usize val)
    if count > params.PARTIES
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      let list := alloc.vec.Vec.with_capacity keygen.seeds.Header count
      keygen.seeds.read_list_loop { start := 0#usize, «end» := count } r2 list
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec keygen.seeds.Header) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Certificate}::read]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Certificate.read
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.seeds.Certificate Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.wire.read_sigs r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← bytes.Reader.take r2 ext.ID_PK_LEN
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let key ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
      let (r5, r6) ← keygen.seeds.read_sig r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok { accepts := val, key, sig := val2 }, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.seeds.Certificate (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.seeds.Certificate (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.seeds.Certificate (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::listed_at]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.listed_at_loop.body
  (list : alloc.vec.Vec keygen.seeds.Header) (party1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some k =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Header) list k
    if h.from = party1
    then ok (cont (iter1, o))
    else ok (cont (iter1, «at»))

/-- [nunatak_stateless::keygen::seeds::listed_at]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.listed_at_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (party1 : Std.Usize)
  («at» : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, at1) => keygen.seeds.listed_at_loop.body list party1 iter1
      at1)
    (iter, «at»)

/-- [nunatak_stateless::keygen::seeds::listed_at]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.listed_at
  (list : alloc.vec.Vec keygen.seeds.Header) (party1 : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len list
  keygen.seeds.listed_at_loop { start := 0#usize, «end» := i } list party1 none

/-- [nunatak_stateless::keygen::seeds::entry]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.entry
  (purpose : Array Std.U8 64#usize) (dealer : Std.Usize) (set : Std.Usize)
  (b : Array Std.U8 32#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice purpose)
  let c1 ← bytes.Code.fixed c s
  let i ← lift (UScalar.cast .U32 dealer)
  let c2 ← bytes.Code.number c1 i
  let i1 ← lift (UScalar.cast .U32 set)
  let c3 ← bytes.Code.number c2 i1
  let s1 ← lift (Array.to_slice b)
  let code1 ← bytes.Code.fixed c3 s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        116#u8, 97#u8, 98#u8, 108#u8, 101#u8, 45#u8, 101#u8, 110#u8, 116#u8,
        114#u8, 121#u8
        ]))
  let s3 := alloc.vec.Vec.deref code1.bytes
  let out ← oracle.view s2 s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) code1.bytes
  ok out

/-- [nunatak_stateless::keygen::seeds::take_prior]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.take_prior_loop.body
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (prior : keygen.seeds.Bytes) (need : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (held : keygen.seeds.Bytes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.seeds.Bytes)
    keygen.seeds.Bytes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some k =>
    let (i, l) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) need k
    let o1 ← keygen.seeds.listed_at list i
    match o1 with
    | none => ok (cont (iter1, held))
    | some «at» =>
      let a ← Array.index_usize prior.held i
      let b ← Array.index_usize a l
      if b
      then
        let a1 ← Array.index_usize held.held i
        let b1 ← Array.index_usize a1 l
        if b1
        then ok (cont (iter1, held))
        else
          let a2 ← Array.index_usize prior.b i
          let a3 ← Array.index_usize a2 l
          let a4 ← keygen.seeds.entry purpose i l a3
          let s ← lift (Array.to_slice a4)
          let h ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              keygen.seeds.Header) list «at»
          let a5 ← Array.index_usize h.table l
          let s1 ← lift (Array.to_slice a5)
          let b2 ← code.same s s1
          if b2
          then
            let a6 ← Array.index_usize prior.b i
            let a7 ← Array.index_usize a6 l
            let held1 ← keygen.seeds.Bytes.put held i l a7
            ok (cont (iter1, held1))
          else ok (cont (iter1, held))
      else ok (cont (iter1, held))

/-- [nunatak_stateless::keygen::seeds::take_prior]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.take_prior_loop
  (iter : core.ops.range.Range Std.Usize) (purpose : Array Std.U8 64#usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (prior : keygen.seeds.Bytes)
  (held : keygen.seeds.Bytes) (need : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result keygen.seeds.Bytes
  := do
  loop
    (fun (iter1, held1) => keygen.seeds.take_prior_loop.body purpose list prior
      need iter1 held1)
    (iter, held)

/-- [nunatak_stateless::keygen::seeds::take_prior]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.take_prior
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (me : Std.Usize) (prior : keygen.seeds.Bytes) (held : keygen.seeds.Bytes) :
  Result keygen.seeds.Bytes
  := do
  let need ← keygen.seeds.needed list me
  let i := alloc.vec.Vec.len need
  keygen.seeds.take_prior_loop { start := 0#usize, «end» := i } purpose list
    prior held need

/-- [nunatak_stateless::keygen::seeds::holds]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.holds_loop.body
  (tested : keygen.seeds.Bytes) (need : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    if all
    then
      let (i, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize)) need k
      massert (i < 4#usize)
      let (_, i1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize)) need k
      let a ← Array.index_usize tested.held i
      let all1 ← Array.index_usize a i1
      ok (cont (iter1, all1))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::seeds::holds]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.holds_loop
  (iter : core.ops.range.Range Std.Usize) (tested : keygen.seeds.Bytes)
  (need : alloc.vec.Vec (Std.Usize × Std.Usize)) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => keygen.seeds.holds_loop.body tested need iter1 all1)
    (iter, all)

/-- [nunatak_stateless::keygen::seeds::holds]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.holds
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (me : Std.Usize) (stored : keygen.seeds.Bytes) :
  Result Bool
  := do
  let tested ← keygen.seeds.Bytes.Insts.CoreDefaultDefault.default
  let tested1 ← keygen.seeds.take_prior purpose list me stored tested
  let need ← keygen.seeds.needed list me
  let i := alloc.vec.Vec.len need
  keygen.seeds.holds_loop { start := 0#usize, «end» := i } tested1 need true

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::body]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Header.body_loop.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (code1 : bytes.Code) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Code)
    bytes.Code)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done code1)
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v k
    let s ← lift (Array.to_slice a)
    let code2 ← bytes.Code.fixed code1 s
    ok (cont (iter1, code2))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::body]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Header.body_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (code1 : bytes.Code) :
  Result bytes.Code
  := do
  loop
    (fun (iter1, code2) => keygen.seeds.Header.body_loop.body v iter1 code2)
    (iter, code1)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::body]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Header.body
  (self : keygen.seeds.Header) (purpose : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let c ← bytes.Code.new
  let i ← lift (UScalar.cast .U32 self.draw)
  let c1 ← bytes.Code.number c i
  let a ← keygen.seeds.table_digest purpose self.from self.table
  let s ← lift (Array.to_slice a)
  let code1 ← bytes.Code.fixed c1 s
  let i1 := alloc.vec.Vec.len self.hashes
  let code2 ←
    keygen.seeds.Header.body_loop { start := 0#usize, «end» := i1 } self.hashes
      code1
  ok code2.bytes

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::valid]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Header.valid
  (self : keygen.seeds.Header) (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) :
  Result Bool
  := do
  if self.from < params.PARTIES
  then
    if self.draw < params.DRAWS
    then
      let a := Array.repeat 64#usize 0#u8
      let a1 ← Array.index_usize self.table self.from
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 a
      if b
      then
        let i := alloc.vec.Vec.len self.hashes
        if i < params.PARTIES
        then
          let s ←
            lift (Array.to_slice
              (Array.make 4#usize [ 100#u8, 101#u8, 97#u8, 108#u8 ]))
          let v ← keygen.seeds.Header.body self purpose
          let s1 := alloc.vec.Vec.deref v
          let s2 := alloc.vec.Vec.deref self.sig
          keygen.seeds.signed ids purpose self.from s s1 s2
        else ok false
      else ok false
    else ok false
  else ok false

/-- [nunatak_stateless::keygen::seeds::list_valid]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.list_valid_loop.body
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    let ok2 : Bool ←
      if ok1
      then
        do
        let h ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            keygen.seeds.Header) list k
        keygen.seeds.Header.valid h ids purpose
      else ok false
    if k > 0#usize
    then
      if ok2
      then
        let i ← k - 1#usize
        let h ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            keygen.seeds.Header) list i
        let h1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            keygen.seeds.Header) list k
        ok (cont (iter1, h.from < h1.from))
      else ok (cont (iter1, false))
    else ok (cont (iter1, ok2))

/-- [nunatak_stateless::keygen::seeds::list_valid]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.list_valid_loop
  (iter : core.ops.range.Range Std.Usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.seeds.list_valid_loop.body ids purpose list
      iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::seeds::list_valid]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.list_valid
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  :
  Result Bool
  := do
  let i := alloc.vec.Vec.len list
  let ok1 : Bool ←
    if i > keygen.seeds.FAULTS
    then let i1 := alloc.vec.Vec.len list
         ok (i1 <= params.PARTIES)
    else ok false
  let i1 := alloc.vec.Vec.len list
  keygen.seeds.list_valid_loop { start := 0#usize, «end» := i1 } ids purpose
    list ok1

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Certificate}::statement]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Certificate.statement
  (purpose : Array Std.U8 64#usize) (key : Slice Std.U8)
  (lambda : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let c ← bytes.Code.new
  let a ← ext.identity_hash key
  let s ← lift (Array.to_slice a)
  let c1 ← bytes.Code.fixed c s
  let s1 ← lift (Array.to_slice lambda)
  let body ← bytes.Code.fixed c1 s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 105#u8, 99#u8, 97#u8,
        116#u8, 101#u8
        ]))
  let s3 := alloc.vec.Vec.deref body.bytes
  keygen.seeds.statement purpose params.PARTIES s2 s3

/-- [nunatak_stateless::keygen::seeds::enough]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.enough_loop.body
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize)
  (sigs : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (kind : Slice Std.U8) (body : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (good : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U8))) sigs k
    let (_, v) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec Std.U8))) sigs k
    let s := alloc.vec.Vec.deref v
    let b ← keygen.seeds.signed ids purpose i kind body s
    if b
    then let good1 ← good + 1#usize
         ok (cont (iter1, good1))
    else ok (cont (iter1, good))

/-- [nunatak_stateless::keygen::seeds::enough]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.enough_loop
  (iter : core.ops.range.Range Std.Usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize)
  (sigs : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (kind : Slice Std.U8) (body : Slice Std.U8) (good : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, good1) => keygen.seeds.enough_loop.body ids purpose sigs kind
      body iter1 good1)
    (iter, good)

/-- [nunatak_stateless::keygen::seeds::enough]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.enough
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize)
  (sigs : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (kind : Slice Std.U8) (body : Slice Std.U8) (count : Std.Usize) :
  Result Bool
  := do
  let b ← keygen.wire.distinct sigs
  if b
  then
    let i := alloc.vec.Vec.len sigs
    let good ←
      keygen.seeds.enough_loop { start := 0#usize, «end» := i } ids purpose
        sigs kind body 0#usize
    ok (good >= count)
  else ok false

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Certificate}::valid]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Certificate.valid
  (self : keygen.seeds.Certificate)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (named : Slice (Array Std.U8 64#usize))
  (lambda : Array Std.U8 64#usize) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.key
  let a ← ext.identity_hash s
  let b ←
    core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize
      core.cmp.PartialEqU8) named a
  if b
  then
    let s1 := alloc.vec.Vec.deref self.key
    let s2 := alloc.vec.Vec.deref self.key
    let a1 ← keygen.seeds.Certificate.statement purpose s2 lambda
    let s3 := alloc.vec.Vec.deref self.sig
    let b1 ← ext.verify s1 a1 s3
    if b1
    then
      let s4 ←
        lift (Array.to_slice
          (Array.make 6#usize [ 97#u8, 99#u8, 99#u8, 101#u8, 112#u8, 116#u8 ]))
      let s5 ← lift (Array.to_slice lambda)
      let i ← keygen.seeds.QUORUM
      keygen.seeds.enough ids purpose self.accepts s4 s5 i
    else ok false
  else ok false

/-- [nunatak_stateless::keygen::seeds::COMMITS]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.seeds.COMMITS : Result Std.Usize := do
  let i ← params.PARTIES + keygen.seeds.FAULTS
  let i1 ← i / 2#usize
  i1 + 1#usize

/-- [nunatak_stateless::keygen::seeds::TASK_CAP]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.seeds.TASK_CAP : Result Std.Usize := 1#usize <<< 12#i32

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Purpose}::well_formed]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Purpose.well_formed_loop0_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    if ok1
    then
      let v ← Array.index_usize a i
      let v1 ← Array.index_usize a j
      let ok2 ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
      ok (cont (iter1, ok2))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Purpose}::well_formed]: loop 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Purpose.well_formed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (ok1 : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.seeds.Purpose.well_formed_loop0_loop0.body a i
      iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Purpose}::well_formed]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Purpose.well_formed_loop0.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let ok2 : Bool ←
      if ok1
      then
        do
        let v ← Array.index_usize a i
        let s := alloc.vec.Vec.deref v
        mldsa.listed.filled mldsa.params.Set.MlDsa65 s
      else ok false
    let ok3 ←
      keygen.seeds.Purpose.well_formed_loop0_loop0
        { start := 0#usize, «end» := i } a ok2 i
    ok (cont (iter1, ok3))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Purpose}::well_formed]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Purpose.well_formed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.seeds.Purpose.well_formed_loop0.body a iter1
      ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Purpose}::well_formed]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Purpose.well_formed
  (self : keygen.seeds.Purpose) : Result Bool := do
  let i ← oracle.RULES
  let ok1 : Bool ←
    if self.rules = i
    then
      do
      let i1 := alloc.vec.Vec.len self.task
      let i2 ← keygen.seeds.TASK_CAP
      ok (i1 <= i2)
    else ok false
  keygen.seeds.Purpose.well_formed_loop0
    { start := 0#usize, «end» := params.PARTIES } self.identities ok1

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Purpose}::digest]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Purpose.digest_loop.body
  (a : Array (alloc.vec.Vec Std.U8) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (code1 : bytes.Code) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Code)
    bytes.Code)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done code1)
  | some i =>
    let v ← Array.index_usize a i
    let s := alloc.vec.Vec.deref v
    let code2 ← bytes.Code.string code1 s
    ok (cont (iter1, code2))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Purpose}::digest]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Purpose.digest_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (code1 : bytes.Code) :
  Result bytes.Code
  := do
  loop
    (fun (iter1, code2) => keygen.seeds.Purpose.digest_loop.body a iter1 code2)
    (iter, code1)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Purpose}::digest]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Purpose.digest
  (self : keygen.seeds.Purpose) : Result (Array Std.U8 64#usize) := do
  let c ← bytes.Code.new
  let s := alloc.vec.Vec.deref self.task
  let c1 ← bytes.Code.string c s
  let i ← lift (UScalar.cast .U32 params.PARTIES)
  let c2 ← bytes.Code.number c1 i
  let i1 ← lift (UScalar.cast .U32 keygen.seeds.FAULTS)
  let code1 ← bytes.Code.number c2 i1
  let code2 ←
    keygen.seeds.Purpose.digest_loop
      { start := 0#usize, «end» := params.PARTIES } self.identities code1
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        112#u8, 117#u8, 114#u8, 112#u8, 111#u8, 115#u8, 101#u8
        ]))
  let s2 := alloc.vec.Vec.deref code2.bytes
  oracle.view_at self.rules s1 s2

/-- [nunatak_stateless::keygen::seeds::DEAL_BODY]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.seeds.DEAL_BODY : Result Std.Usize := 3#usize * 32#usize

/-- [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Purpose}::clone]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Purpose.Insts.CoreCloneClone.clone
  (self : keygen.seeds.Purpose) : Result keygen.seeds.Purpose := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.task
  let a ←
    core.array.CloneArray.clone (core.clone.CloneallocvecVec
      core.clone.CloneU8) self.identities
  let i ← lift (core.clone.impls.CloneU32.clone self.rules)
  ok { task := v, identities := a, rules := i }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Purpose}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Purpose.Insts.CoreCloneClone : core.clone.Clone
  keygen.seeds.Purpose := {
  clone := keygen.seeds.Purpose.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::seeds::Purpose}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Purpose.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.seeds.Purpose := {
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Purpose> for nunatak_stateless::keygen::seeds::Purpose}::eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Purpose.Insts.CoreCmpPartialEqPurpose.eq
  (self : keygen.seeds.Purpose) (other : keygen.seeds.Purpose) :
  Result Bool
  := do
  if self.rules = other.rules
  then
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.task
        other.task
    if b
    then
      core.array.equality.PartialEqArray.eq (core.cmp.PartialEqVec
        core.cmp.PartialEqU8) self.identities other.identities
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Purpose> for nunatak_stateless::keygen::seeds::Purpose}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
impl_def keygen.seeds.Purpose.Insts.CoreCmpPartialEqPurpose :
  core.cmp.PartialEq keygen.seeds.Purpose keygen.seeds.Purpose := {
  eq := keygen.seeds.Purpose.Insts.CoreCmpPartialEqPurpose.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.seeds.Purpose.Insts.CoreCmpPartialEqPurpose
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Purpose}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Purpose.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.seeds.Purpose) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Purpose}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Purpose.Insts.CoreCmpEq : core.cmp.Eq keygen.seeds.Purpose
  := {
  partialEqInst := keygen.seeds.Purpose.Insts.CoreCmpPartialEqPurpose
  assert_fields_are_eq :=
    keygen.seeds.Purpose.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::seeds::purpose_seed]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.purpose_seed
  (identity_sk : Slice Std.U8) (purpose : Array Std.U8 64#usize)
  (draw : Std.U8) (fresh : Array Std.U8 32#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len identity_sk
  let i1 ← 8#usize + i
  let i2 ← i1 + 64#usize
  let i3 ← i2 + 4#usize
  let i4 ← i3 + 32#usize
  let room ← bytes.Code.with_room i4
  let c ← bytes.Code.string room identity_sk
  let s ← lift (Array.to_slice purpose)
  let c1 ← bytes.Code.fixed c s
  let i5 ← lift (UScalar.cast .U32 draw)
  let c2 ← bytes.Code.number c1 i5
  let s1 ← lift (Array.to_slice fresh)
  let code1 ← bytes.Code.fixed c2 s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 12#usize [
        112#u8, 117#u8, 114#u8, 112#u8, 111#u8, 115#u8, 101#u8, 45#u8, 115#u8,
        101#u8, 101#u8, 100#u8
        ]))
  let s3 := alloc.vec.Vec.deref code1.bytes
  let out ← oracle.view s2 s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) code1.bytes
  ok out

/-- [nunatak_stateless::keygen::seeds::own_key]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.own_key
  (sigma : Array Std.U8 64#usize) : Result (Array Std.U8 32#usize) := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 111#u8, 119#u8, 110#u8 ]))
  let s1 ← lift (Array.to_slice sigma)
  let v ← oracle.view s s1
  let k := Array.repeat 32#usize 0#u8
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut k)
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) v
      { «end» := 32#usize }
  let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) v
  ok (to_slice_mut_back s4)

/-- [nunatak_stateless::keygen::seeds::own]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.own
  (sigma : Array Std.U8 64#usize) (purpose : Slice Std.U8)
  (input : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let key ← keygen.seeds.own_key sigma
  let out := Array.repeat 32#usize 0#u8
  let s ← oracle.prf key purpose input
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) key
  ok (to_slice_mut_back s2)

/-- [nunatak_stateless::keygen::seeds::kem_seed]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.kem_seed
  (sigma : Array Std.U8 64#usize) (peer : Std.Usize) (draw : Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let key ← keygen.seeds.own_key sigma
  let out := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 109#u8 ]))
  let c ← bytes.Code.new
  let i ← lift (UScalar.cast .U32 peer)
  let c1 ← bytes.Code.number c i
  let i1 ← lift (UScalar.cast .U32 draw)
  let c2 ← bytes.Code.number c1 i1
  let s1 := alloc.vec.Vec.deref c2.bytes
  let s2 ← oracle.prf key s s1
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) key
  ok (to_slice_mut_back s4)

/-- [nunatak_stateless::keygen::seeds::contribution]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.contribution
  (sigma : Array Std.U8 64#usize) (set : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        99#u8, 111#u8, 110#u8, 116#u8, 114#u8, 105#u8, 98#u8, 117#u8, 116#u8,
        105#u8, 111#u8, 110#u8
        ]))
  let c ← bytes.Code.new
  let i ← lift (UScalar.cast .U32 set)
  let c1 ← bytes.Code.number c i
  let s1 := alloc.vec.Vec.deref c1.bytes
  keygen.seeds.own sigma s s1

/-- [nunatak_stateless::keygen::seeds::part]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.part
  (sigma : Array Std.U8 64#usize) (peer : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 112#u8, 97#u8, 114#u8, 116#u8 ]))
  let c ← bytes.Code.new
  let i ← lift (UScalar.cast .U32 peer)
  let c1 ← bytes.Code.number c i
  let s1 := alloc.vec.Vec.deref c1.bytes
  keygen.seeds.own sigma s s1

/-- [nunatak_stateless::keygen::seeds::coins]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.coins
  (sigma : Array Std.U8 64#usize) (purpose : Array Std.U8 64#usize)
  («from» : Std.Usize) («to» : Std.Usize) (key_hash : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 99#u8, 111#u8, 105#u8, 110#u8, 115#u8 ]))
  let c ← bytes.Code.new
  let s1 ← lift (Array.to_slice purpose)
  let c1 ← bytes.Code.fixed c s1
  let i ← lift (UScalar.cast .U32 «from»)
  let c2 ← bytes.Code.number c1 i
  let i1 ← lift (UScalar.cast .U32 «to»)
  let c3 ← bytes.Code.number c2 i1
  let s2 ← lift (Array.to_slice key_hash)
  let c4 ← bytes.Code.fixed c3 s2
  let s3 := alloc.vec.Vec.deref c4.bytes
  keygen.seeds.own sigma s s3

/-- [nunatak_stateless::keygen::seeds::cookie_key]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.cookie_key
  (sigma : Array Std.U8 64#usize) (kd : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 111#u8, 111#u8, 107#u8, 105#u8, 101#u8 ]))
  let s1 ← lift (Array.to_slice kd)
  keygen.seeds.own sigma s s1

/-- [nunatak_stateless::keygen::seeds::key_hash]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.key_hash
  (ek : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        107#u8, 101#u8, 109#u8, 45#u8, 107#u8, 101#u8, 121#u8
        ]))
  oracle.view s ek

/-- [nunatak_stateless::keygen::seeds::sign]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.sign
  (sk : Slice Std.U8) (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (signer : Std.Usize) (kind : Slice Std.U8)
  (body : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  if signer >= params.PARTIES
  then ok (core.result.Result.Err Abort.Key)
  else
    let v ← Array.index_usize ids signer
    let s := alloc.vec.Vec.deref v
    let a ← keygen.seeds.statement purpose signer kind body
    let o ← ext.sign sk s a
    match o with
    | none => ok (core.result.Result.Err Abort.Key)
    | some sig => ok (core.result.Result.Ok sig)

/-- [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Certificate}::clone]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Certificate.Insts.CoreCloneClone.clone
  (self : keygen.seeds.Certificate) : Result keygen.seeds.Certificate := do
  let v ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × (alloc.vec.Vec
      Std.U8))) self.accepts
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.key
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.sig
  ok { accepts := v, key := v1, sig := v2 }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Certificate}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Certificate.Insts.CoreCloneClone : core.clone.Clone
  keygen.seeds.Certificate := {
  clone := keygen.seeds.Certificate.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::seeds::Certificate}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Certificate.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.seeds.Certificate := {
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Certificate> for nunatak_stateless::keygen::seeds::Certificate}::eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Certificate.Insts.CoreCmpPartialEqCertificate.eq
  (self : keygen.seeds.Certificate) (other : keygen.seeds.Certificate) :
  Result Bool
  := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq (Pair.Insts.CoreCmpPartialEqPair
      core.cmp.PartialEqUsize (core.cmp.PartialEqVec core.cmp.PartialEqU8))
      self.accepts other.accepts
  if b
  then
    let b1 ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.key
        other.key
    if b1
    then
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.sig
        other.sig
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Certificate> for nunatak_stateless::keygen::seeds::Certificate}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
impl_def keygen.seeds.Certificate.Insts.CoreCmpPartialEqCertificate :
  core.cmp.PartialEq keygen.seeds.Certificate keygen.seeds.Certificate := {
  eq := keygen.seeds.Certificate.Insts.CoreCmpPartialEqCertificate.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.seeds.Certificate.Insts.CoreCmpPartialEqCertificate
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Certificate}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Certificate.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.seeds.Certificate) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Certificate}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Certificate.Insts.CoreCmpEq : core.cmp.Eq
  keygen.seeds.Certificate := {
  partialEqInst := keygen.seeds.Certificate.Insts.CoreCmpPartialEqCertificate
  assert_fields_are_eq :=
    keygen.seeds.Certificate.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Certificate}::make]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Certificate.make
  (purpose : Array Std.U8 64#usize) (lambda : Array Std.U8 64#usize)
  (accepts : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (key : Slice Std.U8) (secret : Slice Std.U8) :
  Result (core.result.Result keygen.seeds.Certificate Abort)
  := do
  let a ← keygen.seeds.Certificate.statement purpose key lambda
  let o ← ext.sign secret key a
  match o with
  | none => ok (core.result.Result.Err Abort.Key)
  | some sig =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 key
    ok (core.result.Result.Ok { accepts, key := v, sig })

/-- [nunatak_stateless::keygen::seeds::read_ek]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.read_ek
  (r : bytes.Reader) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.take r ext.EK_LEN
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
    ok (core.result.Result.Ok v, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Hello}::clone]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Hello.Insts.CoreCloneClone.clone
  (self : keygen.seeds.Hello) : Result keygen.seeds.Hello := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.from)
  let i1 ← lift (core.clone.impls.CloneU8.clone self.draw)
  let a ←
    core.array.CloneArray.clone (core.clone.CloneallocvecVec
      core.clone.CloneU8) self.keys
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.sig
  ok { «from» := i, draw := i1, keys := a, sig := v }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Hello}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Hello.Insts.CoreCloneClone : core.clone.Clone
  keygen.seeds.Hello := {
  clone := keygen.seeds.Hello.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::seeds::Hello}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Hello.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.seeds.Hello := {
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Hello> for nunatak_stateless::keygen::seeds::Hello}::eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Hello.Insts.CoreCmpPartialEqHello.eq
  (self : keygen.seeds.Hello) (other : keygen.seeds.Hello) : Result Bool := do
  if self.draw = other.draw
  then
    if self.from = other.from
    then
      let b ←
        core.array.equality.PartialEqArray.eq (core.cmp.PartialEqVec
          core.cmp.PartialEqU8) self.keys other.keys
      if b
      then
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.sig
          other.sig
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Hello> for nunatak_stateless::keygen::seeds::Hello}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
impl_def keygen.seeds.Hello.Insts.CoreCmpPartialEqHello : core.cmp.PartialEq
  keygen.seeds.Hello keygen.seeds.Hello := {
  eq := keygen.seeds.Hello.Insts.CoreCmpPartialEqHello.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.seeds.Hello.Insts.CoreCmpPartialEqHello
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Hello}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Hello.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.seeds.Hello) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Hello}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Hello.Insts.CoreCmpEq : core.cmp.Eq keygen.seeds.Hello := {
  partialEqInst := keygen.seeds.Hello.Insts.CoreCmpPartialEqHello
  assert_fields_are_eq :=
    keygen.seeds.Hello.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::body]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Hello.body_loop.body
  (keys1 : Array (alloc.vec.Vec Std.U8) 4#usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    if i != «from»
    then
      let v ← Array.index_usize keys1 i
      let s := alloc.vec.Vec.deref v
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::body]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Hello.body_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys1 : Array (alloc.vec.Vec Std.U8) 4#usize) («from» : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.seeds.Hello.body_loop.body keys1 «from» iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::body]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Hello.body
  (draw : Std.U8) (keys1 : Array (alloc.vec.Vec Std.U8) 4#usize)
  («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ draw ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  keygen.seeds.Hello.body_loop { start := 0#usize, «end» := params.PARTIES }
    keys1 «from» ret

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::make]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Hello.make_loop.body
  (me : Std.Usize) (draw : Std.U8) (sigma : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (keys1 : Array (alloc.vec.Vec Std.U8) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U8) 4#usize)) (Array (alloc.vec.Vec Std.U8) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys1)
  | some i =>
    if i != me
    then
      let seed ← keygen.seeds.kem_seed sigma i draw
      let v ← ext.kem_public seed
      massert (i < 4#usize)
      let (v1, index_mut_back) ← Array.index_mut_usize keys1 i
      let keys2 := index_mut_back v1
      let a ← Array.update keys2 i v
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) seed
      ok (cont (iter1, a))
    else ok (cont (iter1, keys1))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::make]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Hello.make_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (draw : Std.U8)
  (sigma : Array Std.U8 64#usize)
  (keys1 : Array (alloc.vec.Vec Std.U8) 4#usize) :
  Result (Array (alloc.vec.Vec Std.U8) 4#usize)
  := do
  loop
    (fun (iter1, keys2) => keygen.seeds.Hello.make_loop.body me draw sigma
      iter1 keys2)
    (iter, keys1)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::make]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Hello.make
  (me : Std.Usize) (draw : Std.U8) (sigma : Array Std.U8 64#usize)
  (sk : Slice Std.U8) (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) :
  Result (core.result.Result keygen.seeds.Hello Abort)
  := do
  let keys1 ←
    keygen.seeds.Hello.make_loop { start := 0#usize, «end» := params.PARTIES }
      me draw sigma
      (Array.make 4#usize [
        alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new
        Std.U8, alloc.vec.Vec.new Std.U8
        ])
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 104#u8, 101#u8, 108#u8, 108#u8, 111#u8 ]))
  let v ← keygen.seeds.Hello.body draw keys1 me
  let s1 := alloc.vec.Vec.deref v
  let r ← keygen.seeds.sign sk ids purpose me s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok
      { «from» := me, draw, keys := keys1, sig := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.seeds.Hello (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::valid]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Hello.valid_loop.body
  (i : Std.Usize) (a : Array (alloc.vec.Vec Std.U8) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (keys1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys1)
  | some i1 =>
    if keys1
    then
      if i1 = i
      then ok (cont (iter1, true))
      else
        let v ← Array.index_usize a i1
        let s := alloc.vec.Vec.deref v
        let keys2 ← ext.kem_valid s
        ok (cont (iter1, keys2))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::valid]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Hello.valid_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array (alloc.vec.Vec Std.U8) 4#usize) (keys1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, keys2) => keygen.seeds.Hello.valid_loop.body i a iter1 keys2)
    (iter, keys1)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::valid]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Hello.valid
  (self : keygen.seeds.Hello) (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) :
  Result Bool
  := do
  let keys1 ←
    keygen.seeds.Hello.valid_loop { start := 0#usize, «end» := params.PARTIES }
      self.from self.keys (self.from < params.PARTIES)
  if keys1
  then
    if self.draw < params.DRAWS
    then
      let s ←
        lift (Array.to_slice
          (Array.make 5#usize [ 104#u8, 101#u8, 108#u8, 108#u8, 111#u8 ]))
      let v ← keygen.seeds.Hello.body self.draw self.keys self.from
      let s1 := alloc.vec.Vec.deref v
      let s2 := alloc.vec.Vec.deref self.sig
      keygen.seeds.signed ids purpose self.from s s1 s2
    else ok false
  else ok false

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::put]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Hello.put
  (self : keygen.seeds.Hello) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 self.from)
  let out1 ← alloc.vec.Vec.push out i
  let v ← keygen.seeds.Hello.body self.draw self.keys self.from
  let s := alloc.vec.Vec.deref v
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let s1 := alloc.vec.Vec.deref self.sig
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::read_keys]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Hello.read_keys_loop.body
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : bytes.Reader) (keys1 : Array (alloc.vec.Vec Std.U8) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader × (Array
    (alloc.vec.Vec Std.U8) 4#usize)) ((core.result.Result (Array (alloc.vec.Vec
    Std.U8) 4#usize) Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok keys1, r))
  | some i =>
    if i != «from»
    then
      let (r1, r2) ← keygen.seeds.read_ek r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        massert (i < 4#usize)
        let (v, index_mut_back) ← Array.index_mut_usize keys1 i
        let keys2 := index_mut_back v
        let a ← Array.update keys2 i val
        ok (cont (iter1, r2, a))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 4#usize) (core.convert.FromSame
            Abort) residual
        ok (done (r3, r2))
    else ok (cont (iter1, r, keys1))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::read_keys]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Hello.read_keys_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  («from» : Std.Usize) (keys1 : Array (alloc.vec.Vec Std.U8) 4#usize) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 4#usize) Abort) ×
    bytes.Reader)
  := do
  loop
    (fun (iter1, r1, keys2) => keygen.seeds.Hello.read_keys_loop.body «from»
      iter1 r1 keys2)
    (iter, r, keys1)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::read_keys]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Hello.read_keys
  (r : bytes.Reader) («from» : Std.Usize) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 4#usize) Abort) ×
    bytes.Reader)
  := do
  keygen.seeds.Hello.read_keys_loop
    { start := 0#usize, «end» := params.PARTIES } r «from»
    (Array.make 4#usize [
      alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new
      Std.U8, alloc.vec.Vec.new Std.U8
      ])

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::read]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Hello.read
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.seeds.Hello Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← bytes.Reader.byte r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← keygen.seeds.Hello.read_keys r4 val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← keygen.seeds.read_sig r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          ok (core.result.Result.Ok
            { «from» := val, draw := val1, keys := val2, sig := val3 }, r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.seeds.Hello (core.convert.FromSame Abort) residual
          ok (r9, r8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.seeds.Hello (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.seeds.Hello (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.seeds.Hello (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Hello}::digest]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Hello.digest
  (self : keygen.seeds.Hello) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 104#u8, 101#u8, 108#u8, 108#u8, 111#u8 ]))
  let v ← keygen.seeds.Hello.body self.draw self.keys self.from
  let s1 := alloc.vec.Vec.deref v
  oracle.view s s1

/-- [nunatak_stateless::keygen::seeds::table]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.table_loop.body
  (purpose : Array Std.U8 64#usize) (me : Std.Usize)
  (sigma : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U8 64#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    64#usize) 4#usize)) (Array (Array Std.U8 64#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    if l != me
    then
      let b ← keygen.seeds.contribution sigma l
      let a ← keygen.seeds.entry purpose me l b
      let a1 ← Array.update t l a
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) b
      ok (cont (iter1, a1))
    else ok (cont (iter1, t))

/-- [nunatak_stateless::keygen::seeds::table]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.table_loop
  (iter : core.ops.range.Range Std.Usize) (purpose : Array Std.U8 64#usize)
  (me : Std.Usize) (sigma : Array Std.U8 64#usize)
  (t : Array (Array Std.U8 64#usize) 4#usize) :
  Result (Array (Array Std.U8 64#usize) 4#usize)
  := do
  loop
    (fun (iter1, t1) => keygen.seeds.table_loop.body purpose me sigma iter1 t1)
    (iter, t)

/-- [nunatak_stateless::keygen::seeds::table]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.table
  (purpose : Array Std.U8 64#usize) (me : Std.Usize)
  (sigma : Array Std.U8 64#usize) :
  Result (Array (Array Std.U8 64#usize) 4#usize)
  := do
  let a := Array.repeat 64#usize 0#u8
  let t := Array.repeat 4#usize a
  keygen.seeds.table_loop { start := 0#usize, «end» := params.PARTIES } purpose
    me sigma t

/-- [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Item}::clone]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Item.Insts.CoreCloneClone.clone
  (self : keygen.seeds.Item) : Result keygen.seeds.Item := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.to)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.key_hash
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.ct
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.masked
  ok { «to» := i, key_hash := a, ct := v, masked := v1 }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Item}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Item.Insts.CoreCloneClone : core.clone.Clone keygen.seeds.Item
  := {
  clone := keygen.seeds.Item.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::seeds::Item}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Item.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.seeds.Item := {
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Item> for nunatak_stateless::keygen::seeds::Item}::eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Item.Insts.CoreCmpPartialEqItem.eq
  (self : keygen.seeds.Item) (other : keygen.seeds.Item) : Result Bool := do
  if self.to = other.to
  then
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.key_hash
        other.key_hash
    if b
    then
      let b1 ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.ct
          other.ct
      if b1
      then
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.masked
          other.masked
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Item> for nunatak_stateless::keygen::seeds::Item}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
impl_def keygen.seeds.Item.Insts.CoreCmpPartialEqItem : core.cmp.PartialEq
  keygen.seeds.Item keygen.seeds.Item := {
  eq := keygen.seeds.Item.Insts.CoreCmpPartialEqItem.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.seeds.Item.Insts.CoreCmpPartialEqItem
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Item}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Item.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.seeds.Item) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Item}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Item.Insts.CoreCmpEq : core.cmp.Eq keygen.seeds.Item := {
  partialEqInst := keygen.seeds.Item.Insts.CoreCmpPartialEqItem
  assert_fields_are_eq :=
    keygen.seeds.Item.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::seeds::MASKED_CAP]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.seeds.MASKED_CAP : Result Std.Usize := 8#usize * 32#usize

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Item}::digest]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Item.digest
  (self : keygen.seeds.Item) : Result (Array Std.U8 64#usize) := do
  let c ← bytes.Code.new
  let i ← lift (UScalar.cast .U32 self.to)
  let c1 ← bytes.Code.number c i
  let s ← lift (Array.to_slice self.key_hash)
  let c2 ← bytes.Code.fixed c1 s
  let s1 := alloc.vec.Vec.deref self.ct
  let c3 ← bytes.Code.fixed c2 s1
  let s2 := alloc.vec.Vec.deref self.masked
  let code1 ← bytes.Code.string c3 s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 105#u8, 116#u8, 101#u8, 109#u8 ]))
  let s4 := alloc.vec.Vec.deref code1.bytes
  oracle.view s3 s4

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Item}::put]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Item.put
  (self : keygen.seeds.Item) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 self.to)
  let out1 ← alloc.vec.Vec.push out i
  let s ← lift (Array.to_slice self.key_hash)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let s1 := alloc.vec.Vec.deref self.ct
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
  let s2 := alloc.vec.Vec.deref self.masked
  link.put_string out3 s2

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Item}::read]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Item.read
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.seeds.Item Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← bytes.Reader.view r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← bytes.Reader.take r4 ext.CT_LEN
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let ct1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 val2
        let i ← keygen.seeds.MASKED_CAP
        let (r7, r8) ← bytes.Reader.string r6 i
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let masked ← alloc.slice.Slice.to_vec core.clone.CloneU8 val3
          ok (core.result.Result.Ok
            { «to» := val, key_hash := val1, ct := ct1, masked }, r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.seeds.Item (core.convert.FromSame Abort) residual
          ok (r9, r8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.seeds.Item (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.seeds.Item (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.seeds.Item (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::pad_input]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.pad_input
  (purpose : Array Std.U8 64#usize) («from» : Std.Usize) («to» : Std.Usize)
  (key_hash : Array Std.U8 64#usize) (context : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice purpose)
  let c1 ← bytes.Code.fixed c s
  let i ← lift (UScalar.cast .U32 «from»)
  let c2 ← bytes.Code.number c1 i
  let i1 ← lift (UScalar.cast .U32 «to»)
  let c3 ← bytes.Code.number c2 i1
  let s1 ← lift (Array.to_slice key_hash)
  let c4 ← bytes.Code.fixed c3 s1
  let s2 ← lift (Array.to_slice context)
  let c5 ← bytes.Code.fixed c4 s2
  ok c5.bytes

/-- [nunatak_stateless::keygen::seeds::pad]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.pad
  (shared : Array Std.U8 32#usize) (kind : Slice Std.U8) (input : Slice Std.U8)
  (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 n
  let s ← oracle.prf shared kind input
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (deref_mut_back s2)

/-- [nunatak_stateless::keygen::seeds::mask]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.mask_loop.body
  (pad : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (body : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some i =>
    let i1 ← Slice.index_usize pad i
    let i2 ← Slice.index_usize body i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update body i i3
    ok (cont (iter1, s))

/-- [nunatak_stateless::keygen::seeds::mask]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.mask_loop
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U8)
  (pad : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, body1) => keygen.seeds.mask_loop.body pad iter1 body1)
    (iter, body)

/-- [nunatak_stateless::keygen::seeds::mask]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.mask
  (body : Slice Std.U8) (pad : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len body
  keygen.seeds.mask_loop { start := 0#usize, «end» := i } body pad

/-- [nunatak_stateless::keygen::seeds::make_item]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.make_item
  (sigma : Array Std.U8 64#usize) (route : keygen.seeds.Route)
  (ek : Slice Std.U8) (kind : Slice Std.U8) (context : Array Std.U8 64#usize)
  (body : Slice Std.U8) :
  Result (Option keygen.seeds.Item)
  := do
  let key_hash ← keygen.seeds.key_hash ek
  let c ← keygen.seeds.coins sigma route.purpose route.from route.to key_hash
  let made ← ext.encapsulate ek c
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) c
  match made with
  | none => ok none
  | some p =>
    let (ct1, shared) := p
    let masked ← alloc.slice.Slice.to_vec core.clone.CloneU8 body
    let input ←
      keygen.seeds.pad_input route.purpose route.from route.to key_hash context
    let s := alloc.vec.Vec.deref input
    let i := Slice.len body
    let p1 ← keygen.seeds.pad shared kind s i
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut masked)
    let s2 := alloc.vec.Vec.deref p1
    let s3 ← keygen.seeds.mask s1 s2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) p1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) shared
    let masked1 := deref_mut_back s3
    ok (some { «to» := route.to, key_hash, ct := ct1, masked := masked1 })

/-- [nunatak_stateless::keygen::seeds::open_item]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.open_item
  (seed : Array Std.U8 64#usize) (item : keygen.seeds.Item)
  (kind : Slice Std.U8) (purpose : Array Std.U8 64#usize) («from» : Std.Usize)
  (context : Array Std.U8 64#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let s := alloc.vec.Vec.deref item.ct
  let o ← ext.decapsulate seed s
  match o with
  | none => ok none
  | some shared =>
    let body ← alloc.vec.CloneVec.clone core.clone.CloneU8 item.masked
    let input ←
      keygen.seeds.pad_input purpose «from» item.to item.key_hash context
    let s1 := alloc.vec.Vec.deref input
    let i := alloc.vec.Vec.len body
    let p ← keygen.seeds.pad shared kind s1 i
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut body)
    let s3 := alloc.vec.Vec.deref p
    let s4 ← keygen.seeds.mask s2 s3
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) p
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) shared
    let body1 := deref_mut_back s4
    ok (some body1)

/-- [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Header}::clone]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Header.Insts.CoreCloneClone.clone
  (self : keygen.seeds.Header) : Result keygen.seeds.Header := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.from)
  let i1 ← lift (core.clone.impls.CloneU8.clone self.draw)
  let a ←
    core.array.CloneArray.clone (core.clone.CloneArray 64#usize
      core.clone.CloneU8) self.table
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize
      core.clone.CloneU8) self.hashes
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.sig
  ok { «from» := i, draw := i1, table := a, hashes := v, sig := v1 }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Header}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Header.Insts.CoreCloneClone : core.clone.Clone
  keygen.seeds.Header := {
  clone := keygen.seeds.Header.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::seeds::Header}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Header.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.seeds.Header := {
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Header> for nunatak_stateless::keygen::seeds::Header}::eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Header.Insts.CoreCmpPartialEqHeader.eq
  (self : keygen.seeds.Header) (other : keygen.seeds.Header) :
  Result Bool
  := do
  if self.draw = other.draw
  then
    if self.from = other.from
    then
      let b ←
        core.array.equality.PartialEqArray.eq
          (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
          self.table other.table
      if b
      then
        let b1 ←
          alloc.vec.partial_eq.PartialEqVec.eq
            (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
            self.hashes other.hashes
        if b1
        then
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.sig
            other.sig
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Header> for nunatak_stateless::keygen::seeds::Header}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
impl_def keygen.seeds.Header.Insts.CoreCmpPartialEqHeader : core.cmp.PartialEq
  keygen.seeds.Header keygen.seeds.Header := {
  eq := keygen.seeds.Header.Insts.CoreCmpPartialEqHeader.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.seeds.Header.Insts.CoreCmpPartialEqHeader
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Header}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Header.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.seeds.Header) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Header}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Header.Insts.CoreCmpEq : core.cmp.Eq keygen.seeds.Header := {
  partialEqInst := keygen.seeds.Header.Insts.CoreCmpPartialEqHeader
  assert_fields_are_eq :=
    keygen.seeds.Header.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::names]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Header.names_loop.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (item : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    if found
    then ok (cont (iter1, true))
    else
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v k
      let found1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a item
      ok (cont (iter1, found1))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::names]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Header.names_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (item : Array Std.U8 64#usize)
  (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => keygen.seeds.Header.names_loop.body v item iter1
      found1)
    (iter, found)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Header}::names]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Header.names
  (self : keygen.seeds.Header) (item : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.hashes
  keygen.seeds.Header.names_loop { start := 0#usize, «end» := i } self.hashes
    item false

/-- [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Dealing}::clone]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Dealing.Insts.CoreCloneClone.clone
  (self : keygen.seeds.Dealing) : Result keygen.seeds.Dealing := do
  let h ← keygen.seeds.Header.Insts.CoreCloneClone.clone self.header
  let v ←
    alloc.vec.CloneVec.clone keygen.seeds.Item.Insts.CoreCloneClone self.items
  ok { header := h, items := v }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Dealing}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Dealing.Insts.CoreCloneClone : core.clone.Clone
  keygen.seeds.Dealing := {
  clone := keygen.seeds.Dealing.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::seeds::Dealing}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Dealing.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.seeds.Dealing := {
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Dealing> for nunatak_stateless::keygen::seeds::Dealing}::eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Dealing.Insts.CoreCmpPartialEqDealing.eq
  (self : keygen.seeds.Dealing) (other : keygen.seeds.Dealing) :
  Result Bool
  := do
  let b ←
    keygen.seeds.Header.Insts.CoreCmpPartialEqHeader.eq self.header
      other.header
  if b
  then
    alloc.vec.partial_eq.PartialEqVec.eq
      keygen.seeds.Item.Insts.CoreCmpPartialEqItem self.items other.items
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Dealing> for nunatak_stateless::keygen::seeds::Dealing}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
impl_def keygen.seeds.Dealing.Insts.CoreCmpPartialEqDealing :
  core.cmp.PartialEq keygen.seeds.Dealing keygen.seeds.Dealing := {
  eq := keygen.seeds.Dealing.Insts.CoreCmpPartialEqDealing.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.seeds.Dealing.Insts.CoreCmpPartialEqDealing
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Dealing}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Dealing.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.seeds.Dealing) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Dealing}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Dealing.Insts.CoreCmpEq : core.cmp.Eq keygen.seeds.Dealing
  := {
  partialEqInst := keygen.seeds.Dealing.Insts.CoreCmpPartialEqDealing
  assert_fields_are_eq :=
    keygen.seeds.Dealing.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::seeds::deal_body]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.deal_body_loop.body
  (sigma : Array Std.U8 64#usize) (me : Std.Usize) (peer : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some l =>
    if l != me
    then
      if l != peer
      then
        let b ← keygen.seeds.contribution sigma l
        let s ← lift (Array.to_slice b)
        let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) b
        ok (cont (iter1, body1))
      else ok (cont (iter1, body))
    else ok (cont (iter1, body))

/-- [nunatak_stateless::keygen::seeds::deal_body]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.deal_body_loop
  (iter : core.ops.range.Range Std.Usize) (sigma : Array Std.U8 64#usize)
  (me : Std.Usize) (peer : Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => keygen.seeds.deal_body_loop.body sigma me peer iter1
      body1)
    (iter, body)

/-- [nunatak_stateless::keygen::seeds::deal_body]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.deal_body
  (sigma : Array Std.U8 64#usize) (me : Std.Usize) (peer : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← keygen.seeds.DEAL_BODY
  let body := alloc.vec.Vec.with_capacity Std.U8 i
  let body1 ←
    keygen.seeds.deal_body_loop { start := 0#usize, «end» := params.PARTIES }
      sigma me peer body
  let p ← keygen.seeds.part sigma peer
  let s ← lift (Array.to_slice p)
  let body2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) p
  ok body2

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::make]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Dealing.make_loop0_loop0.body
  (me : Std.Usize) (sigma : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize) (hellos : Slice keygen.seeds.Hello)
  (context : Array Std.U8 64#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec keygen.seeds.Item) (done1 : Array Bool 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.seeds.Item) × (Array Bool 4#usize)) ((alloc.vec.Vec
    keygen.seeds.Item) × (Array Bool 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (items, done1))
  | some k =>
    let h ← Slice.index_usize hellos k
    if h.from = j
    then
      if j != me
      then
        let b ← Array.index_usize done1 j
        if b
        then ok (cont (iter1, items, done1))
        else
          let (_, index_mut_back) ← Array.index_mut_usize done1 j
          let body ← keygen.seeds.deal_body sigma me j
          let v ← Array.index_usize h.keys me
          let s := alloc.vec.Vec.deref v
          let s1 ←
            lift (Array.to_slice
              (Array.make 4#usize [ 100#u8, 101#u8, 97#u8, 108#u8 ]))
          let s2 := alloc.vec.Vec.deref body
          let made ←
            keygen.seeds.make_item sigma { purpose, «from» := me, «to» := j } s
              s1 context s2
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) body
          match made with
          | none => let a := index_mut_back true
                    ok (cont (iter1, items, a))
          | some item =>
            let items1 ← alloc.vec.Vec.push items item
            let a := index_mut_back true
            ok (cont (iter1, items1, a))
      else ok (cont (iter1, items, done1))
    else ok (cont (iter1, items, done1))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::make]: loop 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Dealing.make_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (sigma : Array Std.U8 64#usize) (purpose : Array Std.U8 64#usize)
  (hellos : Slice keygen.seeds.Hello) (context : Array Std.U8 64#usize)
  (items : alloc.vec.Vec keygen.seeds.Item) (done1 : Array Bool 4#usize)
  (j : Std.Usize) :
  Result ((alloc.vec.Vec keygen.seeds.Item) × (Array Bool 4#usize))
  := do
  loop
    (fun (iter1, items1, done2) => keygen.seeds.Dealing.make_loop0_loop0.body
      me sigma purpose hellos context j iter1 items1 done2)
    (iter, items, done1)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::make]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Dealing.make_loop0.body
  (me : Std.Usize) (sigma : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize) (hellos : Slice keygen.seeds.Hello)
  (context : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec keygen.seeds.Item) (done1 : Array Bool 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keygen.seeds.Item) × (Array Bool 4#usize)) (alloc.vec.Vec
    keygen.seeds.Item))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done items)
  | some j =>
    let i := Slice.len hellos
    let (items1, done2) ←
      keygen.seeds.Dealing.make_loop0_loop0 { start := 0#usize, «end» := i } me
        sigma purpose hellos context items done1 j
    ok (cont (iter1, items1, done2))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::make]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Dealing.make_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (sigma : Array Std.U8 64#usize) (purpose : Array Std.U8 64#usize)
  (hellos : Slice keygen.seeds.Hello) (context : Array Std.U8 64#usize)
  (items : alloc.vec.Vec keygen.seeds.Item) (done1 : Array Bool 4#usize) :
  Result (alloc.vec.Vec keygen.seeds.Item)
  := do
  loop
    (fun (iter1, items1, done2) => keygen.seeds.Dealing.make_loop0.body me
      sigma purpose hellos context iter1 items1 done2)
    (iter, items, done1)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::make]: loop body 2:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Dealing.make_loop1.body
  (items : alloc.vec.Vec keygen.seeds.Item)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Item) items k
    let a ← keygen.seeds.Item.digest i
    let v1 ← alloc.vec.Vec.push v a
    ok (cont (iter1, v1))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::make]: loop 2:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Dealing.make_loop1
  (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec keygen.seeds.Item)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, v1) => keygen.seeds.Dealing.make_loop1.body items iter1 v1)
    (iter, v)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::make]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Dealing.make
  (me : Std.Usize) (draw : Std.U8) (sigma : Array Std.U8 64#usize)
  (sk : Slice Std.U8) (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (hellos : Slice keygen.seeds.Hello) :
  Result (core.result.Result keygen.seeds.Dealing Abort)
  := do
  let t ← keygen.seeds.table purpose me sigma
  let context ← keygen.seeds.table_digest purpose me t
  let done1 := Array.repeat 4#usize false
  let items ←
    keygen.seeds.Dealing.make_loop0
      { start := 0#usize, «end» := params.PARTIES } me sigma purpose hellos
      context (alloc.vec.Vec.new keygen.seeds.Item) done1
  let i := alloc.vec.Vec.len items
  let v ←
    keygen.seeds.Dealing.make_loop1 { start := 0#usize, «end» := i } items
      (alloc.vec.Vec.new (Array Std.U8 64#usize))
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 100#u8, 101#u8, 97#u8, 108#u8 ]))
  let v1 ←
    keygen.seeds.Header.body
      {
        «from» := me,
        draw,
        table := t,
        hashes := v,
        sig := (alloc.vec.Vec.new Std.U8)
      } purpose
  let s1 := alloc.vec.Vec.deref v1
  let r ← keygen.seeds.sign sk ids purpose me s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok
      {
        header := { «from» := me, draw, table := t, hashes := v, sig := val },
        items
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.seeds.Dealing (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::resign]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Dealing.resign_loop.body
  (v : alloc.vec.Vec keygen.seeds.Item) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Item) v k
    let a ← keygen.seeds.Item.digest i
    let v2 ← alloc.vec.Vec.push v1 a
    ok (cont (iter1, v2))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::resign]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Dealing.resign_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec keygen.seeds.Item) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, v2) => keygen.seeds.Dealing.resign_loop.body v1 iter1 v2)
    (iter, v)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::resign]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Dealing.resign
  (self : keygen.seeds.Dealing) (sk : Slice Std.U8)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) :
  Result ((core.result.Result Unit Abort) × keygen.seeds.Dealing)
  := do
  let i := alloc.vec.Vec.len self.items
  let v ←
    keygen.seeds.Dealing.resign_loop { start := 0#usize, «end» := i }
      (alloc.vec.Vec.new (Array Std.U8 64#usize)) self.items
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 100#u8, 101#u8, 97#u8, 108#u8 ]))
  let v1 ← keygen.seeds.Header.body { self.header with hashes := v } purpose
  let s1 := alloc.vec.Vec.deref v1
  let r ← keygen.seeds.sign sk ids purpose self.header.from s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok (),
      { self with header := { self.header with hashes := v, sig := val } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, { self with header := { self.header with hashes := v } })

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::put]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Dealing.put_loop.body
  (v : alloc.vec.Vec keygen.seeds.Item) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Item) v k
    let out1 ← keygen.seeds.Item.put i out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::put]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Dealing.put_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keygen.seeds.Item)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.seeds.Dealing.put_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::put]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Dealing.put
  (self : keygen.seeds.Dealing) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← keygen.seeds.Header.put self.header out
  let i := alloc.vec.Vec.len self.items
  let i1 ← lift (UScalar.cast .U8 i)
  let out2 ← alloc.vec.Vec.push out1 i1
  let i2 := alloc.vec.Vec.len self.items
  keygen.seeds.Dealing.put_loop { start := 0#usize, «end» := i2 } self.items
    out2

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::read]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Dealing.read_loop.body
  (header : keygen.seeds.Header) (iter : core.ops.range.Range Std.Usize)
  (r : bytes.Reader) (items : alloc.vec.Vec keygen.seeds.Item) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    (alloc.vec.Vec keygen.seeds.Item)) ((core.result.Result
    keygen.seeds.Dealing Abort) × bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok { header, items }, r))
  | some _ =>
    let (r1, r2) ← keygen.seeds.Item.read r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let items1 ← alloc.vec.Vec.push items val
      ok (cont (iter1, r2, items1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.seeds.Dealing (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::read]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Dealing.read_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (header : keygen.seeds.Header) (items : alloc.vec.Vec keygen.seeds.Item) :
  Result ((core.result.Result keygen.seeds.Dealing Abort) × bytes.Reader)
  := do
  loop
    (fun (iter1, r1, items1) => keygen.seeds.Dealing.read_loop.body header
      iter1 r1 items1)
    (iter, r, items)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::read]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Dealing.read
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.seeds.Dealing Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.Header.read r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← bytes.Reader.byte r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let count ← lift (UScalar.cast .Usize val1)
      if count >= params.PARTIES
      then ok (core.result.Result.Err Abort.Malformed, r4)
      else
        let items := alloc.vec.Vec.with_capacity keygen.seeds.Item count
        keygen.seeds.Dealing.read_loop { start := 0#usize, «end» := count } r4
          val items
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.seeds.Dealing (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.seeds.Dealing (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::item_for]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.Dealing.item_for_loop.body
  (v : alloc.vec.Vec keygen.seeds.Item) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Item) v k
    if i.to = «to»
    then
      let b := core.option.Option.is_none «at»
      if b
      then ok (cont (iter1, o))
      else ok (cont (iter1, «at»))
    else ok (cont (iter1, «at»))

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::item_for]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.Dealing.item_for_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keygen.seeds.Item)
  («to» : Std.Usize) («at» : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, at1) => keygen.seeds.Dealing.item_for_loop.body v «to» iter1
      at1)
    (iter, «at»)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Dealing}::item_for]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Dealing.item_for
  (self : keygen.seeds.Dealing) («to» : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.items
  keygen.seeds.Dealing.item_for_loop { start := 0#usize, «end» := i }
    self.items «to» none

/-- [nunatak_stateless::keygen::seeds::under]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.under
  (list : alloc.vec.Vec keygen.seeds.Header) (header : keygen.seeds.Header) :
  Result Bool
  := do
  let o ← keygen.seeds.listed_at list header.from
  match o with
  | none => ok false
  | some «at» =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Header) list «at»
    core.array.equality.PartialEqArray.eq (Array.Insts.CoreCmpPartialEqArray
      64#usize core.cmp.PartialEqU8) h.table header.table

/-- [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Bytes}::clone]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Bytes.Insts.CoreCloneClone.clone
  (self : keygen.seeds.Bytes) : Result keygen.seeds.Bytes := do
  let a ←
    core.array.CloneArray.clone (core.clone.CloneArray 4#usize
      (core.clone.CloneArray 32#usize core.clone.CloneU8)) self.b
  let a1 ←
    core.array.CloneArray.clone (core.clone.CloneArray 4#usize
      core.clone.CloneBool) self.held
  ok { b := a, held := a1 }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Bytes}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Bytes.Insts.CoreCloneClone : core.clone.Clone
  keygen.seeds.Bytes := {
  clone := keygen.seeds.Bytes.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::default::Default for nunatak_stateless::keygen::seeds::Bytes}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Bytes.Insts.CoreDefaultDefault : core.default.Default
  keygen.seeds.Bytes := {
  default := keygen.seeds.Bytes.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::ops::drop::Drop for nunatak_stateless::keygen::seeds::Bytes}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Bytes.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  keygen.seeds.Bytes := {
  drop := keygen.seeds.Bytes.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keygen::seeds::shared]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.shared_loop0_loop0.body
  (list : alloc.vec.Vec keygen.seeds.Header) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Header) list k
    if h.from != l
    then
      let h1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          keygen.seeds.Header) list k
      let out1 ← alloc.vec.Vec.push out (h1.from, l)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::seeds::shared]: loop 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.shared_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (l : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => keygen.seeds.shared_loop0_loop0.body list l iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::seeds::shared]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.shared_loop0.body
  (list : alloc.vec.Vec keygen.seeds.Header) (holder : Std.Usize)
  (receiver : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != holder
    then
      if l != receiver
      then
        let i := alloc.vec.Vec.len list
        let out1 ←
          keygen.seeds.shared_loop0_loop0 { start := 0#usize, «end» := i } list
            out l
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::seeds::shared]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.shared_loop0
  (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (holder : Std.Usize)
  (receiver : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => keygen.seeds.shared_loop0.body list holder receiver
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::seeds::shared]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.shared
  (list : alloc.vec.Vec keygen.seeds.Header) (holder : Std.Usize)
  (receiver : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  keygen.seeds.shared_loop0 { start := 0#usize, «end» := params.PARTIES } list
    holder receiver (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Complaint}::clone]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Complaint.Insts.CoreCloneClone.clone
  (self : keygen.seeds.Complaint) : Result keygen.seeds.Complaint := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.by)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.accused)
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      keygen.seeds.Header.Insts.CoreCloneClone self.header
  let o1 ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneallocvecVec
      core.clone.CloneU8) self.forward
  let i2 ← keygen.seeds.Item.Insts.CoreCloneClone.clone self.item
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.seed
  ok
    {
      «by» := i,
      accused := i1,
      header := o,
      forward := o1,
      item := i2,
      seed := a
    }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Complaint}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Complaint.Insts.CoreCloneClone : core.clone.Clone
  keygen.seeds.Complaint := {
  clone := keygen.seeds.Complaint.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::seeds::Complaint}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Complaint.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.seeds.Complaint := {
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Complaint> for nunatak_stateless::keygen::seeds::Complaint}::eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Complaint.Insts.CoreCmpPartialEqComplaint.eq
  (self : keygen.seeds.Complaint) (other : keygen.seeds.Complaint) :
  Result Bool
  := do
  if self.by = other.by
  then
    if self.accused = other.accused
    then
      let b ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          keygen.seeds.Header.Insts.CoreCmpPartialEqHeader self.header
          other.header
      if b
      then
        let b1 ←
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            (core.cmp.PartialEqVec core.cmp.PartialEqU8) self.forward
            other.forward
        if b1
        then
          let b2 ←
            keygen.seeds.Item.Insts.CoreCmpPartialEqItem.eq self.item
              other.item
          if b2
          then
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
              self.seed other.seed
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Complaint> for nunatak_stateless::keygen::seeds::Complaint}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
impl_def keygen.seeds.Complaint.Insts.CoreCmpPartialEqComplaint :
  core.cmp.PartialEq keygen.seeds.Complaint keygen.seeds.Complaint := {
  eq := keygen.seeds.Complaint.Insts.CoreCmpPartialEqComplaint.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.seeds.Complaint.Insts.CoreCmpPartialEqComplaint
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Complaint}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Complaint.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.seeds.Complaint) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Complaint}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Complaint.Insts.CoreCmpEq : core.cmp.Eq keygen.seeds.Complaint
  := {
  partialEqInst := keygen.seeds.Complaint.Insts.CoreCmpPartialEqComplaint
  assert_fields_are_eq :=
    keygen.seeds.Complaint.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::seeds::{impl core::ops::drop::Drop for nunatak_stateless::keygen::seeds::Complaint}::drop]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Complaint.Insts.CoreOpsDropDrop.drop
  (self : keygen.seeds.Complaint) : Result keygen.seeds.Complaint := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed
  ok { self with seed := a }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::ops::drop::Drop for nunatak_stateless::keygen::seeds::Complaint}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Complaint.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  keygen.seeds.Complaint := {
  drop := keygen.seeds.Complaint.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keygen::seeds::match_deal]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.match_deal_loop.body
  (purpose : Array Std.U8 64#usize) (i : Std.Usize)
  (a : Array (Array Std.U8 64#usize) 4#usize) (me : Std.Usize)
  (body : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Bool)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some l =>
    if l != i
    then
      if l != me
      then
        let b := Array.repeat 32#usize 0#u8
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
        let i1 ← «at» + 32#usize
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) body { start := «at», «end» := i1 }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let (b1, ok2) ←
          if ok1
          then
            do
            let b2 := to_slice_mut_back s2
            let a1 ← keygen.seeds.entry purpose i l b2
            let s3 ← lift (Array.to_slice a1)
            let a2 ← Array.index_usize a l
            let s4 ← lift (Array.to_slice a2)
            let ok3 ← code.same s3 s4
            ok (b2, ok3)
          else let b2 := to_slice_mut_back s2
               ok (b2, false)
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) b1
        let at1 ← «at» + 32#usize
        ok (cont (iter1, at1, ok2))
      else ok (cont (iter1, «at», ok1))
    else ok (cont (iter1, «at», ok1))

/-- [nunatak_stateless::keygen::seeds::match_deal]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.match_deal_loop
  (iter : core.ops.range.Range Std.Usize) (purpose : Array Std.U8 64#usize)
  (i : Std.Usize) (a : Array (Array Std.U8 64#usize) 4#usize) (me : Std.Usize)
  (body : alloc.vec.Vec Std.U8) («at» : Std.Usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, at1, ok2) => keygen.seeds.match_deal_loop.body purpose i a me
      body iter1 at1 ok2)
    (iter, «at», ok1)

/-- [nunatak_stateless::keygen::seeds::match_deal]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.match_deal
  (purpose : Array Std.U8 64#usize) (header : keygen.seeds.Header)
  (me : Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result keygen.seeds.Opened
  := do
  let i := alloc.vec.Vec.len body
  let i1 ← keygen.seeds.DEAL_BODY
  if i != i1
  then
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) body
    ok keygen.seeds.Opened.False
  else
    let ok1 ←
      keygen.seeds.match_deal_loop
        { start := 0#usize, «end» := params.PARTIES } purpose header.from
        header.table me body 0#usize true
    if ok1
    then ok (keygen.seeds.Opened.Good body)
    else
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) body
      ok keygen.seeds.Opened.False

/-- [nunatak_stateless::keygen::seeds::open_body]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.open_body
  (me : Std.Usize) (draw : Std.U8) (sigma : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize) (header : keygen.seeds.Header)
  (item : keygen.seeds.Item) :
  Result keygen.seeds.Opened
  := do
  if header.from = me
  then ok keygen.seeds.Opened.Ignored
  else
    let b ← keygen.seeds.Header.valid header ids purpose
    if b
    then
      let a ← keygen.seeds.Item.digest item
      let b1 ← keygen.seeds.Header.names header a
      if b1
      then
        if item.to != me
        then ok keygen.seeds.Opened.Ignored
        else
          let seed ← keygen.seeds.kem_seed sigma header.from draw
          let v ← ext.kem_public seed
          let s := alloc.vec.Vec.deref v
          let a1 ← keygen.seeds.key_hash s
          let b2 ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
              item.key_hash a1
          if b2
          then
            let _ ←
              Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes) seed
            ok keygen.seeds.Opened.Ignored
          else
            let context ←
              keygen.seeds.table_digest purpose header.from header.table
            let s1 ←
              lift (Array.to_slice
                (Array.make 4#usize [ 100#u8, 101#u8, 97#u8, 108#u8 ]))
            let body ←
              keygen.seeds.open_item seed item s1 purpose header.from context
            let _ ←
              Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes) seed
            match body with
            | none => ok keygen.seeds.Opened.Ignored
            | some body1 => ok (keygen.seeds.Opened.Good body1)
      else ok keygen.seeds.Opened.Ignored
    else ok keygen.seeds.Opened.Ignored

/-- [nunatak_stateless::keygen::seeds::open_deal]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.open_deal
  (me : Std.Usize) (draw : Std.U8) (sigma : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize) (header : keygen.seeds.Header)
  (item : keygen.seeds.Item) :
  Result keygen.seeds.Opened
  := do
  let o ← keygen.seeds.open_body me draw sigma purpose ids header item
  match o with
  | keygen.seeds.Opened.Ignored => ok keygen.seeds.Opened.Ignored
  | keygen.seeds.Opened.Good body =>
    keygen.seeds.match_deal purpose header me body
  | keygen.seeds.Opened.False => ok keygen.seeds.Opened.False

/-- [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Forward}::clone]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Forward.Insts.CoreCloneClone.clone
  (self : keygen.seeds.Forward) : Result keygen.seeds.Forward := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.from)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.list
  let i1 ← keygen.seeds.Item.Insts.CoreCloneClone.clone self.item
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.sig
  ok { «from» := i, list := a, item := i1, sig := v }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::clone::Clone for nunatak_stateless::keygen::seeds::Forward}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Forward.Insts.CoreCloneClone : core.clone.Clone
  keygen.seeds.Forward := {
  clone := keygen.seeds.Forward.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::seeds::Forward}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Forward.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.seeds.Forward := {
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Forward> for nunatak_stateless::keygen::seeds::Forward}::eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Forward.Insts.CoreCmpPartialEqForward.eq
  (self : keygen.seeds.Forward) (other : keygen.seeds.Forward) :
  Result Bool
  := do
  if self.from = other.from
  then
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.list
        other.list
    if b
    then
      let b1 ←
        keygen.seeds.Item.Insts.CoreCmpPartialEqItem.eq self.item other.item
      if b1
      then
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.sig
          other.sig
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::PartialEq<nunatak_stateless::keygen::seeds::Forward> for nunatak_stateless::keygen::seeds::Forward}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
impl_def keygen.seeds.Forward.Insts.CoreCmpPartialEqForward :
  core.cmp.PartialEq keygen.seeds.Forward keygen.seeds.Forward := {
  eq := keygen.seeds.Forward.Insts.CoreCmpPartialEqForward.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.seeds.Forward.Insts.CoreCmpPartialEqForward
}

/-- [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Forward}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Forward.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.seeds.Forward) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::cmp::Eq for nunatak_stateless::keygen::seeds::Forward}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Forward.Insts.CoreCmpEq : core.cmp.Eq keygen.seeds.Forward
  := {
  partialEqInst := keygen.seeds.Forward.Insts.CoreCmpPartialEqForward
  assert_fields_are_eq :=
    keygen.seeds.Forward.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Forward}::body]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Forward.body
  (list : Array Std.U8 64#usize) (item : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice list)
  let c1 ← bytes.Code.fixed c s
  let s1 ← lift (Array.to_slice item)
  let c2 ← bytes.Code.fixed c1 s1
  ok c2.bytes

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Forward}::valid]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Forward.valid
  (self : keygen.seeds.Forward) (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) :
  Result Bool
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        102#u8, 111#u8, 114#u8, 119#u8, 97#u8, 114#u8, 100#u8
        ]))
  let a ← keygen.seeds.Item.digest self.item
  let v ← keygen.seeds.Forward.body self.list a
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref self.sig
  keygen.seeds.signed ids purpose self.from s s1 s2

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Forward}::resign]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Forward.resign
  (self : keygen.seeds.Forward) (sk : Slice Std.U8)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) :
  Result ((core.result.Result Unit Abort) × keygen.seeds.Forward)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        102#u8, 111#u8, 114#u8, 119#u8, 97#u8, 114#u8, 100#u8
        ]))
  let a ← keygen.seeds.Item.digest self.item
  let v ← keygen.seeds.Forward.body self.list a
  let s1 := alloc.vec.Vec.deref v
  let r ← keygen.seeds.sign sk ids purpose self.from s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok (), { self with sig := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Forward}::put]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Forward.put
  (self : keygen.seeds.Forward) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 self.from)
  let out1 ← alloc.vec.Vec.push out i
  let s ← lift (Array.to_slice self.list)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let out3 ← keygen.seeds.Item.put self.item out2
  let s1 := alloc.vec.Vec.deref self.sig
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s1

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Forward}::read]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Forward.read
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.seeds.Forward Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← bytes.Reader.view r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← keygen.seeds.Item.read r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← keygen.seeds.read_sig r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          ok (core.result.Result.Ok
            { «from» := val, list := val1, item := val2, sig := val3 }, r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.seeds.Forward (core.convert.FromSame Abort) residual
          ok (r9, r8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.seeds.Forward (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.seeds.Forward (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.seeds.Forward (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::make_forward]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.make_forward_loop.body
  (keys1 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (held : keygen.seeds.Bytes)
  (body : alloc.vec.Vec Std.U8) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.seeds.Bytes ×
    (alloc.vec.Vec Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (body, ok1))
  | some k =>
    let (i, l) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) keys1 k
    let (held1, ok2) ←
      if ok1
      then
        do
        let a ← Array.index_usize held.held i
        let ok3 ← Array.index_usize a l
        ok (held, ok3)
      else ok (held, false)
    let a ← Array.index_usize held1.b i
    let a1 ← Array.index_usize a l
    let s ← lift (Array.to_slice a1)
    let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s
    ok (cont (iter1, held1, body1, ok2))

/-- [nunatak_stateless::keygen::seeds::make_forward]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.make_forward_loop
  (iter : core.ops.range.Range Std.Usize) (held : keygen.seeds.Bytes)
  (keys1 : alloc.vec.Vec (Std.Usize × Std.Usize)) (body : alloc.vec.Vec Std.U8)
  (ok1 : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, held1, body1, ok2) => keygen.seeds.make_forward_loop.body
      keys1 iter1 held1 body1 ok2)
    (iter, held, body, ok1)

/-- [nunatak_stateless::keygen::seeds::make_forward]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.make_forward
  (me : Std.Usize) (sigma : Array Std.U8 64#usize) (sk : Slice Std.U8)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (held : keygen.seeds.Bytes) (hello : keygen.seeds.Hello) :
  Result (core.result.Result (Option keygen.seeds.Forward) Abort)
  := do
  if hello.from = me
  then ok (core.result.Result.Ok none)
  else
    let keys1 ← keygen.seeds.shared list me hello.from
    let i := alloc.vec.Vec.len keys1
    let i1 ← 32#usize * i
    let body := alloc.vec.Vec.with_capacity Std.U8 i1
    let i2 := alloc.vec.Vec.len keys1
    let (body1, ok1) ←
      keygen.seeds.make_forward_loop { start := 0#usize, «end» := i2 } held
        keys1 body true
    let lambda ← keygen.seeds.list_digest purpose list
    let v ← Array.index_usize hello.keys me
    let s := alloc.vec.Vec.deref v
    let s1 ←
      lift (Array.to_slice
        (Array.make 7#usize [
          102#u8, 111#u8, 114#u8, 119#u8, 97#u8, 114#u8, 100#u8
          ]))
    let s2 := alloc.vec.Vec.deref body1
    let made ←
      keygen.seeds.make_item sigma
        { purpose, «from» := me, «to» := hello.from } s s1 lambda s2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) body1
    match made with
    | none => ok (core.result.Result.Ok none)
    | some item =>
      if ok1
      then
        let s3 ←
          lift (Array.to_slice
            (Array.make 7#usize [
              102#u8, 111#u8, 114#u8, 119#u8, 97#u8, 114#u8, 100#u8
              ]))
        let a ← keygen.seeds.Item.digest item
        let v1 ← keygen.seeds.Forward.body lambda a
        let s4 := alloc.vec.Vec.deref v1
        let r ← keygen.seeds.sign sk ids purpose me s3 s4
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (some
            { «from» := me, list := lambda, item, sig := val }))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option keygen.seeds.Forward) (core.convert.FromSame Abort)
            residual
      else ok (core.result.Result.Ok none)

/-- [nunatak_stateless::keygen::seeds::match_forward]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.match_forward_loop.body
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (body : alloc.vec.Vec Std.U8) (keys1 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    let (i, l) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) keys1 k
    let b := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let i1 ← 32#usize * k
    let i2 ← 32#usize * k
    let i3 ← i2 + 32#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        body { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let o1 ← keygen.seeds.listed_at list i
    let (ok2, iter2, b1) ←
      match o1 with
      | none => let b2 := to_slice_mut_back s2
                ok (false, iter1, b2)
      | some «at» =>
        do
        let (b2, a) ←
          if ok1
          then
            do
            let b3 := to_slice_mut_back s2
            let a1 ← keygen.seeds.entry purpose i l b3
            let s3 ← lift (Array.to_slice a1)
            let h ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                keygen.seeds.Header) list «at»
            let a2 ← Array.index_usize h.table l
            let s4 ← lift (Array.to_slice a2)
            let ok3 ← code.same s3 s4
            ok (ok3, b3)
          else let b3 := to_slice_mut_back s2
               ok (false, b3)
        ok (b2, iter1, a)
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) b1
    ok (cont (iter2, ok2))

/-- [nunatak_stateless::keygen::seeds::match_forward]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.match_forward_loop
  (iter : core.ops.range.Range Std.Usize) (purpose : Array Std.U8 64#usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (body : alloc.vec.Vec Std.U8)
  (keys1 : alloc.vec.Vec (Std.Usize × Std.Usize)) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.seeds.match_forward_loop.body purpose list body
      keys1 iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::seeds::match_forward]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.match_forward
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (holder : Std.Usize) (me : Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result keygen.seeds.Opened
  := do
  let keys1 ← keygen.seeds.shared list holder me
  let i := alloc.vec.Vec.len body
  let i1 := alloc.vec.Vec.len keys1
  let i2 ← 32#usize * i1
  if i != i2
  then
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) body
    ok keygen.seeds.Opened.False
  else
    let i3 := alloc.vec.Vec.len keys1
    let ok1 ←
      keygen.seeds.match_forward_loop { start := 0#usize, «end» := i3 } purpose
        list body keys1 true
    if ok1
    then ok (keygen.seeds.Opened.Good body)
    else
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) body
      ok keygen.seeds.Opened.False

/-- [nunatak_stateless::keygen::seeds::open_forward]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.open_forward
  (me : Std.Usize) (draw : Std.U8) (sigma : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (fwd : keygen.seeds.Forward) :
  Result keygen.seeds.Opened
  := do
  let lambda ← keygen.seeds.list_digest purpose list
  if fwd.from >= params.PARTIES
  then ok keygen.seeds.Opened.Ignored
  else
    if fwd.from = me
    then ok keygen.seeds.Opened.Ignored
    else
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 fwd.list
          lambda
      if b
      then ok keygen.seeds.Opened.Ignored
      else
        if fwd.item.to != me
        then ok keygen.seeds.Opened.Ignored
        else
          let b1 ← keygen.seeds.Forward.valid fwd ids purpose
          if b1
          then
            let seed ← keygen.seeds.kem_seed sigma fwd.from draw
            let v ← ext.kem_public seed
            let s := alloc.vec.Vec.deref v
            let a ← keygen.seeds.key_hash s
            let b2 ←
              core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                fwd.item.key_hash a
            if b2
            then
              let _ ←
                Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes) seed
              ok keygen.seeds.Opened.Ignored
            else
              let s1 ←
                lift (Array.to_slice
                  (Array.make 7#usize [
                    102#u8, 111#u8, 114#u8, 119#u8, 97#u8, 114#u8, 100#u8
                    ]))
              let body ←
                keygen.seeds.open_item seed fwd.item s1 purpose fwd.from lambda
              let _ ←
                Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes) seed
              match body with
              | none => ok keygen.seeds.Opened.Ignored
              | some body1 =>
                keygen.seeds.match_forward purpose list fwd.from me body1
          else ok keygen.seeds.Opened.Ignored

/-- [nunatak_stateless::keygen::seeds::judge_forward]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.judge_forward
  (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (sig : Slice Std.U8)
  (holder : Std.Usize) (me : Std.Usize) (c : keygen.seeds.Complaint) :
  Result keygen.seeds.Opened
  := do
  let lambda ← keygen.seeds.list_digest purpose list
  let i ← keygen.seeds.Item.Insts.CoreCloneClone.clone c.item
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 sig
  let b ←
    keygen.seeds.Forward.valid
      { «from» := holder, list := lambda, item := i, sig := v } ids purpose
  if b
  then
    let s ←
      lift (Array.to_slice
        (Array.make 7#usize [
          102#u8, 111#u8, 114#u8, 119#u8, 97#u8, 114#u8, 100#u8
          ]))
    let o ← keygen.seeds.open_item c.seed c.item s purpose holder lambda
    match o with
    | none => ok keygen.seeds.Opened.False
    | some body => keygen.seeds.match_forward purpose list holder me body
  else ok keygen.seeds.Opened.Ignored

/-- [nunatak_stateless::keygen::seeds::judge_deal]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.judge_deal
  (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (h : keygen.seeds.Header)
  (i : Std.Usize) (j : Std.Usize) (c : keygen.seeds.Complaint) :
  Result keygen.seeds.Opened
  := do
  if h.from = i
  then
    let b ← keygen.seeds.under list h
    if b
    then
      let b1 ← keygen.seeds.Header.valid h ids purpose
      if b1
      then
        let a ← keygen.seeds.Item.digest c.item
        let b2 ← keygen.seeds.Header.names h a
        if b2
        then
          let s ←
            lift (Array.to_slice
              (Array.make 4#usize [ 100#u8, 101#u8, 97#u8, 108#u8 ]))
          let a1 ← keygen.seeds.table_digest purpose i h.table
          let o ← keygen.seeds.open_item c.seed c.item s purpose i a1
          match o with
          | none => ok keygen.seeds.Opened.False
          | some body => keygen.seeds.match_deal purpose h j body
        else ok keygen.seeds.Opened.Ignored
      else ok keygen.seeds.Opened.Ignored
    else ok keygen.seeds.Opened.Ignored
  else ok keygen.seeds.Opened.Ignored

/-- [nunatak_stateless::keygen::seeds::judge]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.judge
  (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize) (hello : keygen.seeds.Hello)
  (list : alloc.vec.Vec keygen.seeds.Header) (c : keygen.seeds.Complaint) :
  Result Bool
  := do
  let (hello1, shown) ←
    if c.accused < params.PARTIES
    then
      if c.by < params.PARTIES
      then
        if c.accused != c.by
        then
          do
          let b : Bool ←
            if hello.from = c.by
            then keygen.seeds.Hello.valid hello ids purpose
            else ok false
          ok (hello, b)
        else ok (hello, false)
      else ok (hello, false)
    else ok (hello, false)
  if shown
  then
    let v ← ext.kem_public c.seed
    let v1 ← Array.index_usize hello1.keys c.accused
    let b ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
    if b
    then ok false
    else
      if c.item.to != c.by
      then ok false
      else
        let v2 ← Array.index_usize hello1.keys c.accused
        let s := alloc.vec.Vec.deref v2
        let a ← keygen.seeds.key_hash s
        let b1 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
            c.item.key_hash a
        if b1
        then ok false
        else
          let b2 ← keygen.seeds.list_valid ids purpose list
          if b2
          then
            let verdict ←
              match c.header with
              | none =>
                match c.forward with
                | none => ok keygen.seeds.Opened.Ignored
                | some sig =>
                  let s1 := alloc.vec.Vec.deref sig
                  keygen.seeds.judge_forward purpose ids list s1 c.accused 
                    c.by c
              | some h =>
                match c.forward with
                | none =>
                  keygen.seeds.judge_deal purpose ids list h c.accused c.by c
                | some _ => ok keygen.seeds.Opened.Ignored
            match verdict with
            | keygen.seeds.Opened.Ignored => ok false
            | keygen.seeds.Opened.Good _ => ok false
            | keygen.seeds.Opened.False => ok true
          else ok false
  else ok false

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Complaint}::put]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Complaint.put
  (self : keygen.seeds.Complaint) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 self.by)
  let out1 ← alloc.vec.Vec.push out i
  let i1 ← lift (UScalar.cast .U8 self.accused)
  let out2 ← alloc.vec.Vec.push out1 i1
  let out3 ←
    match self.header with
    | none =>
      match self.forward with
      | none => alloc.vec.Vec.push out2 2#u8
      | some sig =>
        do
        let out4 ← alloc.vec.Vec.push out2 1#u8
        let s := alloc.vec.Vec.deref sig
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s
    | some h =>
      do
      let out4 ← alloc.vec.Vec.push out2 0#u8
      keygen.seeds.Header.put h out4
  let out4 ← keygen.seeds.Item.put self.item out3
  let s ← lift (Array.to_slice self.seed)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Complaint}::read]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Complaint.read
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.seeds.Complaint Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.seeds.read_party r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← keygen.seeds.read_party r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← bytes.Reader.byte r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        match val2 with
        | 0#uscalar =>
          let (r7, r8) ← keygen.seeds.Header.read r6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (r9, r10) ← keygen.seeds.Item.read r8
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let seed := Array.repeat 64#usize 0#u8
              let (s, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
              let (r11, r12) ← bytes.Reader.take r10 64#usize
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let s1 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s val5
                let seed1 := to_slice_mut_back s1
                ok (core.result.Result.Ok
                  {
                    «by» := val,
                    accused := val1,
                    header := (some val3),
                    forward := none,
                    item := val4,
                    seed := seed1
                  }, r12)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r13 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    keygen.seeds.Complaint (core.convert.FromSame Abort)
                    residual
                ok (r13, r12)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r11 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  keygen.seeds.Complaint (core.convert.FromSame Abort) residual
              ok (r11, r10)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r9 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                keygen.seeds.Complaint (core.convert.FromSame Abort) residual
            ok (r9, r8)
        | 1#uscalar =>
          let (r7, r8) ← keygen.seeds.read_sig r6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (r9, r10) ← keygen.seeds.Item.read r8
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let seed := Array.repeat 64#usize 0#u8
              let (s, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
              let (r11, r12) ← bytes.Reader.take r10 64#usize
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let s1 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s val5
                let seed1 := to_slice_mut_back s1
                ok (core.result.Result.Ok
                  {
                    «by» := val,
                    accused := val1,
                    header := none,
                    forward := (some val3),
                    item := val4,
                    seed := seed1
                  }, r12)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r13 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    keygen.seeds.Complaint (core.convert.FromSame Abort)
                    residual
                ok (r13, r12)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r11 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  keygen.seeds.Complaint (core.convert.FromSame Abort) residual
              ok (r11, r10)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r9 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                keygen.seeds.Complaint (core.convert.FromSame Abort) residual
            ok (r9, r8)
        | _ => ok (core.result.Result.Err Abort.Malformed, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.seeds.Complaint (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.seeds.Complaint (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.seeds.Complaint (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::seeds::keep_part]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.keep_part
  (parts : Array (Option keygen.seeds.Part) 4#usize) (peer : Std.Usize)
  (new : keygen.seeds.Part) :
  Result (Bool × (Array (Option keygen.seeds.Part) 4#usize))
  := do
  let o ← Array.index_usize parts peer
  let (new1, newer) ←
    match o with
    | none => ok (new, true)
    | some old => ok (new, old.draw < new.draw)
  if newer
  then let parts1 ← Array.update parts peer (some new1)
       ok (true, parts1)
  else ok (false, parts)

/-- [nunatak_stateless::keygen::seeds::{nunatak_stateless::keygen::seeds::Gathered}::ready]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Gathered.ready
  (self : keygen.seeds.Gathered) : Result Bool := do
  let b := core.option.Option.is_none self.complaint
  if b
  then alloc.vec.Vec.is_empty Global self.missing
  else ok false

/-- [nunatak_stateless::keygen::seeds::{impl core::ops::drop::Drop for nunatak_stateless::keygen::seeds::Held}::drop]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.Held.Insts.CoreOpsDropDrop.drop
  (self : keygen.seeds.Held) : Result keygen.seeds.Held := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (core.option.Option.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket keygen.seeds.Part.Insts.ZeroizeDefaultIsZeroes))
      self.parts
  ok { self with parts := a }

/-- Trait implementation: [nunatak_stateless::keygen::seeds::{impl core::ops::drop::Drop for nunatak_stateless::keygen::seeds::Held}]
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.Held.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  keygen.seeds.Held := {
  drop := keygen.seeds.Held.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keygen::seeds::lacking]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.lacking_loop.body
  (held : keygen.seeds.Bytes) (need : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (missing : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done missing)
  | some k =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) need k
    massert (i < 4#usize)
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) need k
    let a ← Array.index_usize held.held i
    let b ← Array.index_usize a i1
    if b
    then ok (cont (iter1, missing))
    else
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize)) need k
      let missing1 ← alloc.vec.Vec.push missing p
      ok (cont (iter1, missing1))

/-- [nunatak_stateless::keygen::seeds::lacking]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.lacking_loop
  (iter : core.ops.range.Range Std.Usize) (held : keygen.seeds.Bytes)
  (need : alloc.vec.Vec (Std.Usize × Std.Usize))
  (missing : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, missing1) => keygen.seeds.lacking_loop.body held need iter1
      missing1)
    (iter, missing)

/-- [nunatak_stateless::keygen::seeds::lacking]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.lacking
  (list : alloc.vec.Vec keygen.seeds.Header) (me : Std.Usize)
  (held : keygen.seeds.Bytes) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let need ← keygen.seeds.needed list me
  let i := alloc.vec.Vec.len need
  keygen.seeds.lacking_loop { start := 0#usize, «end» := i } held need
    (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [nunatak_stateless::keygen::seeds::take_forwarded]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.take_forwarded_loop.body
  (body : Slice Std.U8) (keys1 : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (held : keygen.seeds.Bytes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.seeds.Bytes)
    keygen.seeds.Bytes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some k =>
    let b := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let i ← 32#usize * k
    let i1 ← 32#usize * k
    let i2 ← i1 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let (i3, _) ← Slice.index_usize keys1 k
    let (_, i4) ← Slice.index_usize keys1 k
    let b1 := to_slice_mut_back s2
    let held1 ← keygen.seeds.Bytes.put held i3 i4 b1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) b1
    ok (cont (iter1, held1))

/-- [nunatak_stateless::keygen::seeds::take_forwarded]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.take_forwarded_loop
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U8)
  (keys1 : Slice (Std.Usize × Std.Usize)) (held : keygen.seeds.Bytes) :
  Result keygen.seeds.Bytes
  := do
  loop
    (fun (iter1, held1) => keygen.seeds.take_forwarded_loop.body body keys1
      iter1 held1)
    (iter, held)

/-- [nunatak_stateless::keygen::seeds::take_forwarded]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.take_forwarded
  (body : Slice Std.U8) (keys1 : Slice (Std.Usize × Std.Usize))
  (held : keygen.seeds.Bytes) :
  Result keygen.seeds.Bytes
  := do
  let i := Slice.len keys1
  keygen.seeds.take_forwarded_loop { start := 0#usize, «end» := i } body keys1
    held

/-- [nunatak_stateless::keygen::seeds::take_forward]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.take_forward
  (own : keygen.seeds.Own) (list : alloc.vec.Vec keygen.seeds.Header)
  (fwd : keygen.seeds.Forward) (held : keygen.seeds.Held) :
  Result ((Option keygen.seeds.Complaint) × keygen.seeds.Held)
  := do
  let o ←
    keygen.seeds.open_forward own.me own.draw own.sigma own.purpose own.ids
      list fwd
  match o with
  | keygen.seeds.Opened.Ignored => ok (none, held)
  | keygen.seeds.Opened.Good body =>
    let s := alloc.vec.Vec.deref body
    let v ← keygen.seeds.shared list fwd.from own.me
    let s1 := alloc.vec.Vec.deref v
    let b ← keygen.seeds.take_forwarded s s1 held.bytes
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) body
    ok (none, { held with bytes := b })
  | keygen.seeds.Opened.False =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 fwd.sig
    let i ← keygen.seeds.Item.Insts.CoreCloneClone.clone fwd.item
    let a ← keygen.seeds.kem_seed own.sigma fwd.from own.draw
    ok (some
      {
        «by» := own.me,
        accused := fwd.from,
        header := none,
        forward := (some v),
        item := i,
        seed := a
      }, held)

/-- [nunatak_stateless::keygen::seeds::take_forwards]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.take_forwards_loop.body
  (me : Std.Usize) (draw : Std.U8) (sigma : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (fwds : Slice keygen.seeds.Forward) (iter : core.ops.range.Range Std.Usize)
  (held : keygen.seeds.Held) (complaint : Option keygen.seeds.Complaint) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.seeds.Held ×
    (Option keygen.seeds.Complaint)) ((Option keygen.seeds.Complaint) ×
    keygen.seeds.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (complaint, held))
  | some k =>
    let f ← Slice.index_usize fwds k
    let (c, held1) ←
      keygen.seeds.take_forward { me, draw, sigma, purpose, ids } list f held
    let b := core.option.Option.is_none complaint
    if b
    then ok (cont (iter1, held1, c))
    else ok (cont (iter1, held1, complaint))

/-- [nunatak_stateless::keygen::seeds::take_forwards]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.take_forwards_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (draw : Std.U8)
  (sigma : Array Std.U8 64#usize) (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (fwds : Slice keygen.seeds.Forward) (held : keygen.seeds.Held)
  (complaint : Option keygen.seeds.Complaint) :
  Result ((Option keygen.seeds.Complaint) × keygen.seeds.Held)
  := do
  loop
    (fun (iter1, held1, complaint1) => keygen.seeds.take_forwards_loop.body me
      draw sigma purpose ids list fwds iter1 held1 complaint1)
    (iter, held, complaint)

/-- [nunatak_stateless::keygen::seeds::take_forwards]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.take_forwards
  (me : Std.Usize) (draw : Std.U8) (sigma : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (fwds : Slice keygen.seeds.Forward) (held : keygen.seeds.Held)
  (complaint : Option keygen.seeds.Complaint) :
  Result ((Option keygen.seeds.Complaint) × keygen.seeds.Held)
  := do
  let i := Slice.len fwds
  keygen.seeds.take_forwards_loop { start := 0#usize, «end» := i } me draw
    sigma purpose ids list fwds held complaint

/-- [nunatak_stateless::keygen::seeds::take_part]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.take_part
  (body : Slice Std.U8) (header : keygen.seeds.Header)
  (held : keygen.seeds.Held) :
  Result keygen.seeds.Held
  := do
  let i := Slice.len body
  let i1 ← keygen.seeds.DEAL_BODY
  if i = i1
  then
    let a := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i2 ← keygen.seeds.DEAL_BODY
    let i3 ← i2 - 32#usize
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
        { start := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let (_, a2) ←
      keygen.seeds.keep_part held.parts header.from
        { draw := header.draw, p := a1 }
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a1
    ok { held with parts := a2 }
  else ok held

/-- [nunatak_stateless::keygen::seeds::take_dealt]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.take_dealt_loop.body
  (body : Slice Std.U8) (i : Std.Usize) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (held : keygen.seeds.Bytes)
  (k : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.seeds.Bytes ×
    Std.Usize) keygen.seeds.Bytes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some l =>
    if l != i
    then
      if l != me
      then
        let b := Array.repeat 32#usize 0#u8
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
        let i1 ← 32#usize * k
        let i2 ← 32#usize * k
        let i3 ← i2 + 32#usize
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
            { start := i1, «end» := i3 }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let b1 := to_slice_mut_back s2
        let held1 ← keygen.seeds.Bytes.put held i l b1
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) b1
        let k1 ← k + 1#usize
        ok (cont (iter1, held1, k1))
      else ok (cont (iter1, held, k))
    else ok (cont (iter1, held, k))

/-- [nunatak_stateless::keygen::seeds::take_dealt]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.take_dealt_loop
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U8) (i : Std.Usize)
  (me : Std.Usize) (held : keygen.seeds.Bytes) (k : Std.Usize) :
  Result keygen.seeds.Bytes
  := do
  loop
    (fun (iter1, held1, k1) => keygen.seeds.take_dealt_loop.body body i me
      iter1 held1 k1)
    (iter, held, k)

/-- [nunatak_stateless::keygen::seeds::take_dealt]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.seeds.take_dealt
  (body : Slice Std.U8) (i : Std.Usize) (me : Std.Usize)
  (held : keygen.seeds.Bytes) :
  Result keygen.seeds.Bytes
  := do
  keygen.seeds.take_dealt_loop { start := 0#usize, «end» := params.PARTIES }
    body i me held 0#usize

/-- [nunatak_stateless::keygen::seeds::take_deal]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.take_deal
  (own : keygen.seeds.Own) (list : alloc.vec.Vec keygen.seeds.Header)
  (header : keygen.seeds.Header) (item : keygen.seeds.Item)
  (held : keygen.seeds.Held) :
  Result ((Option keygen.seeds.Complaint) × keygen.seeds.Held)
  := do
  let b ← keygen.seeds.under list header
  if b
  then
    let o ←
      keygen.seeds.open_deal own.me own.draw own.sigma own.purpose own.ids
        header item
    match o with
    | keygen.seeds.Opened.Ignored => ok (none, held)
    | keygen.seeds.Opened.Good body =>
      let s := alloc.vec.Vec.deref body
      let held1 ← keygen.seeds.take_part s header held
      let s1 := alloc.vec.Vec.deref body
      let b1 ← keygen.seeds.take_dealt s1 header.from own.me held1.bytes
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) body
      ok (none, { held1 with bytes := b1 })
    | keygen.seeds.Opened.False =>
      let h ← keygen.seeds.Header.Insts.CoreCloneClone.clone header
      let i ← keygen.seeds.Item.Insts.CoreCloneClone.clone item
      let a ← keygen.seeds.kem_seed own.sigma header.from own.draw
      ok (some
        {
          «by» := own.me,
          accused := header.from,
          header := (some h),
          forward := none,
          item := i,
          seed := a
        }, held)
  else
    let o ←
      keygen.seeds.open_body own.me own.draw own.sigma own.purpose own.ids
        header item
    match o with
    | keygen.seeds.Opened.Ignored => ok (none, held)
    | keygen.seeds.Opened.Good body =>
      let s := alloc.vec.Vec.deref body
      let held1 ← keygen.seeds.take_part s header held
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) body
      ok (none, held1)
    | keygen.seeds.Opened.False => ok (none, held)

/-- [nunatak_stateless::keygen::seeds::take_deals]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.take_deals_loop.body
  (me : Std.Usize) (draw : Std.U8) (sigma : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (deals : Slice (keygen.seeds.Header × keygen.seeds.Item))
  (iter : core.ops.range.Range Std.Usize) (held : keygen.seeds.Held)
  (complaint : Option keygen.seeds.Complaint) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.seeds.Held ×
    (Option keygen.seeds.Complaint)) ((Option keygen.seeds.Complaint) ×
    keygen.seeds.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (complaint, held))
  | some k =>
    let (h, _) ← Slice.index_usize deals k
    let (_, i) ← Slice.index_usize deals k
    let (c, held1) ←
      keygen.seeds.take_deal { me, draw, sigma, purpose, ids } list h i held
    let b := core.option.Option.is_none complaint
    if b
    then ok (cont (iter1, held1, c))
    else ok (cont (iter1, held1, complaint))

/-- [nunatak_stateless::keygen::seeds::take_deals]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.take_deals_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (draw : Std.U8)
  (sigma : Array Std.U8 64#usize) (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (deals : Slice (keygen.seeds.Header × keygen.seeds.Item))
  (held : keygen.seeds.Held) (complaint : Option keygen.seeds.Complaint) :
  Result ((Option keygen.seeds.Complaint) × keygen.seeds.Held)
  := do
  loop
    (fun (iter1, held1, complaint1) => keygen.seeds.take_deals_loop.body me
      draw sigma purpose ids list deals iter1 held1 complaint1)
    (iter, held, complaint)

/-- [nunatak_stateless::keygen::seeds::take_deals]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.take_deals
  (me : Std.Usize) (draw : Std.U8) (sigma : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize)
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (list : alloc.vec.Vec keygen.seeds.Header)
  (deals : Slice (keygen.seeds.Header × keygen.seeds.Item))
  (held : keygen.seeds.Held) :
  Result ((Option keygen.seeds.Complaint) × keygen.seeds.Held)
  := do
  let i := Slice.len deals
  keygen.seeds.take_deals_loop { start := 0#usize, «end» := i } me draw sigma
    purpose ids list deals held none

/-- [nunatak_stateless::keygen::seeds::take_priors]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.take_priors_loop.body
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (me : Std.Usize) (prior : Slice keygen.seeds.Bytes)
  (iter : core.ops.range.Range Std.Usize) (held : keygen.seeds.Bytes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.seeds.Bytes)
    keygen.seeds.Bytes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some k =>
    let b ← Slice.index_usize prior k
    let held1 ← keygen.seeds.take_prior purpose list me b held
    ok (cont (iter1, held1))

/-- [nunatak_stateless::keygen::seeds::take_priors]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.take_priors_loop
  (iter : core.ops.range.Range Std.Usize) (purpose : Array Std.U8 64#usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (me : Std.Usize)
  (prior : Slice keygen.seeds.Bytes) (held : keygen.seeds.Bytes) :
  Result keygen.seeds.Bytes
  := do
  loop
    (fun (iter1, held1) => keygen.seeds.take_priors_loop.body purpose list me
      prior iter1 held1)
    (iter, held)

/-- [nunatak_stateless::keygen::seeds::take_priors]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.take_priors
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (me : Std.Usize) (prior : Slice keygen.seeds.Bytes)
  (held : keygen.seeds.Bytes) :
  Result keygen.seeds.Bytes
  := do
  let i := Slice.len prior
  keygen.seeds.take_priors_loop { start := 0#usize, «end» := i } purpose list
    me prior held

/-- [nunatak_stateless::keygen::seeds::take_contribution]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.take_contribution
  (sigma : Array Std.U8 64#usize) (purpose : Array Std.U8 64#usize)
  (header : keygen.seeds.Header) (me : Std.Usize) (l : Std.Usize)
  (held : keygen.seeds.Bytes) :
  Result keygen.seeds.Bytes
  := do
  let b ← keygen.seeds.contribution sigma l
  let a ← keygen.seeds.entry purpose me l b
  let s ← lift (Array.to_slice a)
  let a1 ← Array.index_usize header.table l
  let s1 ← lift (Array.to_slice a1)
  let b1 ← code.same s s1
  let held1 ← if b1
              then keygen.seeds.Bytes.put held me l b
              else ok held
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) b
  ok held1

/-- [nunatak_stateless::keygen::seeds::take_own]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.take_own_loop.body
  (sigma : Array Std.U8 64#usize) (purpose : Array Std.U8 64#usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (me : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (held : keygen.seeds.Bytes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.seeds.Bytes)
    keygen.seeds.Bytes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some l =>
    if l != me
    then
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          keygen.seeds.Header) list «at»
      let held1 ← keygen.seeds.take_contribution sigma purpose h me l held
      ok (cont (iter1, held1))
    else ok (cont (iter1, held))

/-- [nunatak_stateless::keygen::seeds::take_own]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.take_own_loop
  (iter : core.ops.range.Range Std.Usize) (sigma : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (me : Std.Usize) (held : keygen.seeds.Bytes) («at» : Std.Usize) :
  Result keygen.seeds.Bytes
  := do
  loop
    (fun (iter1, held1) => keygen.seeds.take_own_loop.body sigma purpose list
      me «at» iter1 held1)
    (iter, held)

/-- [nunatak_stateless::keygen::seeds::take_own]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.take_own
  (sigma : Array Std.U8 64#usize) (purpose : Array Std.U8 64#usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (me : Std.Usize)
  (held : keygen.seeds.Bytes) :
  Result keygen.seeds.Bytes
  := do
  let o ← keygen.seeds.listed_at list me
  match o with
  | none => ok held
  | some «at» =>
    keygen.seeds.take_own_loop { start := 0#usize, «end» := params.PARTIES }
      sigma purpose list me held «at»

/-- [nunatak_stateless::keygen::seeds::boxed]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.boxed
  (complaint : Option keygen.seeds.Complaint) :
  Result (Option keygen.seeds.Complaint)
  := do
  match complaint with
  | none => ok none
  | some _ => ok complaint

/-- [nunatak_stateless::keygen::seeds::gather]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.gather
  (own : keygen.seeds.Own) (list : alloc.vec.Vec keygen.seeds.Header)
  (deals : Slice (keygen.seeds.Header × keygen.seeds.Item))
  (fwds : Slice keygen.seeds.Forward) (prior : Slice keygen.seeds.Bytes) :
  Result keygen.seeds.Gathered
  := do
  let a ← keygen.seeds.list_digest own.purpose list
  let b ← keygen.seeds.Bytes.Insts.CoreDefaultDefault.default
  let a1 := Array.repeat 4#usize none
  let b1 ← keygen.seeds.take_own own.sigma own.purpose list own.me b
  let b2 ← keygen.seeds.take_priors own.purpose list own.me prior b1
  let (complaint, held) ←
    keygen.seeds.take_deals own.me own.draw own.sigma own.purpose own.ids list
      deals { list := a, bytes := b2, parts := a1 }
  let (complaint1, held1) ←
    keygen.seeds.take_forwards own.me own.draw own.sigma own.purpose 
      own.ids list fwds held complaint
  let missing ← keygen.seeds.lacking list own.me held1.bytes
  let o ← keygen.seeds.boxed complaint1
  ok { held := held1, complaint := o, missing }

/-- [nunatak_stateless::keygen::seeds::first_digest]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.first_digest
  (purpose : Array Std.U8 64#usize) (list : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 107#u8, 100#u8, 48#u8 ]))
  let c ← bytes.Code.new
  let s1 ← lift (Array.to_slice purpose)
  let c1 ← bytes.Code.fixed c s1
  let s2 ← lift (Array.to_slice list)
  let c2 ← bytes.Code.fixed c1 s2
  let s3 := alloc.vec.Vec.deref c2.bytes
  oracle.view s s3

/-- [nunatak_stateless::keygen::seeds::key_of]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.key_of
  (purpose : Slice Std.U8) (input : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let v ← oracle.view purpose input
  let k := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut k)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) v
      { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) v
  ok (to_slice_mut_back s2)

/-- [nunatak_stateless::keygen::seeds::set_seeds]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.set_seeds_loop0_loop0.body
  (list : alloc.vec.Vec keygen.seeds.Header) (bytes1 : keygen.seeds.Bytes)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize) (code1 : bytes.Code)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Code)
    (keygen.seeds.Bytes × bytes.Code))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bytes1, code1))
  | some k =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keygen.seeds.Header) list k
    if h.from != l
    then
      let i ← lift (UScalar.cast .U32 h.from)
      let c ← bytes.Code.number code1 i
      let a ← Array.index_usize bytes1.b h.from
      let a1 ← Array.index_usize a l
      let s ← lift (Array.to_slice a1)
      let code2 ← bytes.Code.fixed c s
      ok (cont (iter1, code2))
    else ok (cont (iter1, code1))

/-- [nunatak_stateless::keygen::seeds::set_seeds]: loop 1:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.set_seeds_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (bytes1 : keygen.seeds.Bytes)
  (l : Std.Usize) (code1 : bytes.Code) :
  Result (keygen.seeds.Bytes × bytes.Code)
  := do
  loop
    (fun (iter1, code2) => keygen.seeds.set_seeds_loop0_loop0.body list bytes1
      l iter1 code2)
    (iter, code1)

/-- [nunatak_stateless::keygen::seeds::set_seeds]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.set_seeds_loop0.body
  (kd0 : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes1 : keygen.seeds.Bytes) (seeds : Array (Array Std.U8 32#usize) 4#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.seeds.Bytes ×
    (Array (Array Std.U8 32#usize) 4#usize)) (Array (Array Std.U8 32#usize)
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeds)
  | some l =>
    if l != me
    then
      let i := alloc.vec.Vec.len list
      let i1 ← 36#usize * i
      let i2 ← 68#usize + i1
      let c ← bytes.Code.with_room i2
      let s ← lift (Array.to_slice kd0)
      let c1 ← bytes.Code.fixed c s
      let i3 ← lift (UScalar.cast .U32 l)
      let code1 ← bytes.Code.number c1 i3
      let i4 := alloc.vec.Vec.len list
      let (bytes2, code2) ←
        keygen.seeds.set_seeds_loop0_loop0 { start := 0#usize, «end» := i4 }
          list bytes1 l code1
      let s1 ←
        lift (Array.to_slice
          (Array.make 8#usize [
            115#u8, 101#u8, 116#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
            ]))
      let s2 := alloc.vec.Vec.deref code2.bytes
      let a ← keygen.seeds.key_of s1 s2
      let a1 ← Array.update seeds l a
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) code2.bytes
      ok (cont (iter1, bytes2, a1))
    else ok (cont (iter1, bytes1, seeds))

/-- [nunatak_stateless::keygen::seeds::set_seeds]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.set_seeds_loop0
  (iter : core.ops.range.Range Std.Usize) (kd0 : Array Std.U8 64#usize)
  (list : alloc.vec.Vec keygen.seeds.Header) (me : Std.Usize)
  (bytes1 : keygen.seeds.Bytes) (seeds : Array (Array Std.U8 32#usize) 4#usize)
  :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  loop
    (fun (iter1, bytes2, seeds1) => keygen.seeds.set_seeds_loop0.body kd0 list
      me iter1 bytes2 seeds1)
    (iter, bytes1, seeds)

/-- [nunatak_stateless::keygen::seeds::set_seeds]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.set_seeds
  (kd0 : Array Std.U8 64#usize) (list : alloc.vec.Vec keygen.seeds.Header)
  (me : Std.Usize) (bytes1 : keygen.seeds.Bytes) :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  let a := Array.repeat 32#usize 0#u8
  let seeds := Array.repeat 4#usize a
  keygen.seeds.set_seeds_loop0 { start := 0#usize, «end» := params.PARTIES }
    kd0 list me bytes1 seeds

/-- [nunatak_stateless::keygen::seeds::pair_key]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.pair_key
  (kd0 : Array Std.U8 64#usize) (me : Std.Usize) (j : Std.Usize)
  (sigma : Array Std.U8 64#usize) (theirs : keygen.seeds.Part) :
  Result (Array Std.U8 32#usize)
  := do
  let mine ← keygen.seeds.part sigma j
  let code1 ←
    if me < j
    then
      do
      let c ← bytes.Code.new
      let s ← lift (Array.to_slice kd0)
      let c1 ← bytes.Code.fixed c s
      let s1 ← lift (Array.to_slice mine)
      let c2 ← bytes.Code.fixed c1 s1
      let s2 ← lift (Array.to_slice theirs.p)
      bytes.Code.fixed c2 s2
    else
      do
      let c ← bytes.Code.new
      let s ← lift (Array.to_slice kd0)
      let c1 ← bytes.Code.fixed c s
      let s1 ← lift (Array.to_slice theirs.p)
      let c2 ← bytes.Code.fixed c1 s1
      let s2 ← lift (Array.to_slice mine)
      bytes.Code.fixed c2 s2
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        112#u8, 97#u8, 105#u8, 114#u8, 45#u8, 107#u8, 101#u8, 121#u8
        ]))
  let s1 := alloc.vec.Vec.deref code1.bytes
  let key ← keygen.seeds.key_of s s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) code1.bytes
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) mine
  ok key

/-- [nunatak_stateless::keygen::seeds::pair_keys]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.seeds.pair_keys_loop.body
  (kd0 : Array Std.U8 64#usize) (me : Std.Usize)
  (sigma : Array Std.U8 64#usize)
  (parts : Array (Option keygen.seeds.Part) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (keys1 : Array (Option (Array Std.U8 32#usize)) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option (Array
    Std.U8 32#usize)) 4#usize)) (Array (Option (Array Std.U8 32#usize))
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys1)
  | some j =>
    let o1 ← Array.index_usize parts j
    match o1 with
    | none => ok (cont (iter1, keys1))
    | some theirs =>
      if j != me
      then
        let a ← keygen.seeds.pair_key kd0 me j sigma theirs
        let a1 ← Array.update keys1 j (some a)
        ok (cont (iter1, a1))
      else ok (cont (iter1, keys1))

/-- [nunatak_stateless::keygen::seeds::pair_keys]: loop 0:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.seeds.pair_keys_loop
  (iter : core.ops.range.Range Std.Usize) (kd0 : Array Std.U8 64#usize)
  (me : Std.Usize) (sigma : Array Std.U8 64#usize)
  (parts : Array (Option keygen.seeds.Part) 4#usize)
  (keys1 : Array (Option (Array Std.U8 32#usize)) 4#usize) :
  Result (Array (Option (Array Std.U8 32#usize)) 4#usize)
  := do
  loop
    (fun (iter1, keys2) => keygen.seeds.pair_keys_loop.body kd0 me sigma parts
      iter1 keys2)
    (iter, keys1)

/-- [nunatak_stateless::keygen::seeds::pair_keys]:
    Source: 'nunatak-stateless/src/keygen/seeds.rs' -/
def _root_.nunatak_stateless.keygen.seeds.pair_keys
  (kd0 : Array Std.U8 64#usize) (me : Std.Usize)
  (sigma : Array Std.U8 64#usize)
  (parts : Array (Option keygen.seeds.Part) 4#usize) :
  Result (Array (Option (Array Std.U8 32#usize)) 4#usize)
  := do
  let keys1 := Array.repeat 4#usize none
  keygen.seeds.pair_keys_loop { start := 0#usize, «end» := params.PARTIES } kd0
    me sigma parts keys1

end nunatak_stateless
