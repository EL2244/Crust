-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
import Rust.NunatakStatelessKeygen.Funs.Bytes
import Rust.NunatakStatelessKeygen.Funs.KeygenKey
import Rust.NunatakStatelessKeygen.Funs.KeygenSeeds
import Rust.NunatakStatelessKeygen.Funs.KeygenWire
import Rust.NunatakStatelessKeygen.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::keygen::disk::HEAD_FIELDS]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.disk.HEAD_FIELDS : Result Std.Usize := do
  let i ← 4#usize + 64#usize
  let i1 ← i + 3#usize
  i1 + 64#usize

/-- [nunatak_stateless::keygen::disk::HEAD]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.disk.HEAD : Result Std.Usize := do
  let i ← keygen.disk.HEAD_FIELDS
  i + 64#usize

/-- [nunatak_stateless::keygen::disk::NAMED]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.disk.NAMED : Std.Usize := 64#usize

/-- [nunatak_stateless::keygen::disk::SET_BYTES]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.disk.SET_BYTES : Result Std.Usize := do
  let i ← tags.LASTING
  let i1 ← nunatak.tags.TAG_BYTES
  i * i1

/-- [nunatak_stateless::keygen::disk::ROOM]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.disk.ROOM : Result Std.Usize := 1#usize <<< 18#i32

/-- [nunatak_stateless::keygen::disk::{impl core::ops::drop::Drop for nunatak_stateless::keygen::disk::Last}::drop]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Last.Insts.CoreOpsDropDrop.drop_loop0_loop0.body
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.disk.Last) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.disk.Last)
    keygen.disk.Last)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let (a, index_mut_back) ← Array.index_mut_usize self.tags w
    let (v, index_mut_back1) ← Array.index_mut_usize a g
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let a1 := index_mut_back1 v1
    let a2 := index_mut_back a1
    ok (cont (iter1, { self with tags := a2 }))

/-- [nunatak_stateless::keygen::disk::{impl core::ops::drop::Drop for nunatak_stateless::keygen::disk::Last}::drop]: loop 1:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Last.Insts.CoreOpsDropDrop.drop_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keygen.disk.Last)
  (w : Std.Usize) :
  Result keygen.disk.Last
  := do
  loop
    (fun (iter1, self1) =>
      keygen.disk.Last.Insts.CoreOpsDropDrop.drop_loop0_loop0.body w iter1
      self1)
    (iter, self)

/-- [nunatak_stateless::keygen::disk::{impl core::ops::drop::Drop for nunatak_stateless::keygen::disk::Last}::drop]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Last.Insts.CoreOpsDropDrop.drop_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.disk.Last) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.disk.Last)
    keygen.disk.Last)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some w =>
    let self1 ←
      keygen.disk.Last.Insts.CoreOpsDropDrop.drop_loop0_loop0
        { start := 0#usize, «end» := params.PARTIES } self w
    ok (cont (iter1, self1))

/-- [nunatak_stateless::keygen::disk::{impl core::ops::drop::Drop for nunatak_stateless::keygen::disk::Last}::drop]: loop 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Last.Insts.CoreOpsDropDrop.drop_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keygen.disk.Last) :
  Result keygen.disk.Last
  := do
  loop
    (fun (iter1, self1) =>
      keygen.disk.Last.Insts.CoreOpsDropDrop.drop_loop0.body iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keygen::disk::{impl core::ops::drop::Drop for nunatak_stateless::keygen::disk::Last}::drop]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Last.Insts.CoreOpsDropDrop.drop
  (self : keygen.disk.Last) : Result keygen.disk.Last := do
  let self1 ←
    keygen.disk.Last.Insts.CoreOpsDropDrop.drop_loop0
      { start := 0#usize, «end» := params.PARTIES } self
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (core.option.Option.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))))
      self1.sums
  ok { self1 with sums := a }

/-- Trait implementation: [nunatak_stateless::keygen::disk::{impl core::ops::drop::Drop for nunatak_stateless::keygen::disk::Last}]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.disk.Last.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  keygen.disk.Last := {
  drop := keygen.disk.Last.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keygen::disk::wipe_parts]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.wipe_parts
  (parts : Array (Option keygen.seeds.Part) 4#usize) :
  Result (Array (Option keygen.seeds.Part) 4#usize)
  := do
  Array.Insts.ZeroizeZeroize.zeroize (core.option.Option.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket keygen.seeds.Part.Insts.ZeroizeDefaultIsZeroes))
    parts

/-- [nunatak_stateless::keygen::disk::{impl core::ops::drop::Drop for nunatak_stateless::keygen::disk::Disk}::drop]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.Insts.CoreOpsDropDrop.drop
  (self : keygen.disk.Disk) : Result keygen.disk.Disk := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.sigma
  let a1 ← keygen.disk.wipe_parts self.parts
  ok { self with sigma := a, parts := a1 }

/-- Trait implementation: [nunatak_stateless::keygen::disk::{impl core::ops::drop::Drop for nunatak_stateless::keygen::disk::Disk}]
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.disk.Disk.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  keygen.disk.Disk := {
  drop := keygen.disk.Disk.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keygen::disk::put_bytes]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.put_bytes_loop.body
  (bytes1 : keygen.seeds.Bytes) (need : alloc.vec.Vec (Std.Usize × Std.Usize))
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
        Std.Usize)) need k
    massert (i < 4#usize)
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) need k
    let a ← Array.index_usize bytes1.b i
    let a1 ← Array.index_usize a i1
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::disk::put_bytes]: loop 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.put_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : keygen.seeds.Bytes)
  (out : alloc.vec.Vec Std.U8) (need : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.disk.put_bytes_loop.body bytes1 need iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::disk::put_bytes]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.put_bytes
  (list : alloc.vec.Vec keygen.seeds.Header) (me : Std.Usize)
  (bytes1 : keygen.seeds.Bytes) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let need ← keygen.seeds.needed list me
  let i := alloc.vec.Vec.len need
  keygen.disk.put_bytes_loop { start := 0#usize, «end» := i } bytes1 out need

/-- [nunatak_stateless::keygen::disk::read_bytes]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.read_bytes_loop.body
  (need : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (bytes1 : keygen.seeds.Bytes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Reader ×
    keygen.seeds.Bytes) ((core.result.Result keygen.seeds.Bytes Abort) ×
    bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok bytes1, r))
  | some k =>
    let (r1, r2) ← bytes.Reader.key r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (i, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize)) need k
      let (_, i1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize)) need k
      let bytes2 ← keygen.seeds.Bytes.put bytes1 i i1 val
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) val
      ok (cont (iter1, r2, bytes2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.seeds.Bytes (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [nunatak_stateless::keygen::disk::read_bytes]: loop 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.read_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (r : bytes.Reader)
  (need : alloc.vec.Vec (Std.Usize × Std.Usize)) (bytes1 : keygen.seeds.Bytes)
  :
  Result ((core.result.Result keygen.seeds.Bytes Abort) × bytes.Reader)
  := do
  loop
    (fun (iter1, r1, bytes2) => keygen.disk.read_bytes_loop.body need iter1 r1
      bytes2)
    (iter, r, bytes1)

/-- [nunatak_stateless::keygen::disk::read_bytes]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.read_bytes
  (list : alloc.vec.Vec keygen.seeds.Header) (me : Std.Usize)
  (r : bytes.Reader) :
  Result ((core.result.Result keygen.seeds.Bytes Abort) × bytes.Reader)
  := do
  let need ← keygen.seeds.needed list me
  let bytes1 ← keygen.seeds.Bytes.Insts.CoreDefaultDefault.default
  let i := alloc.vec.Vec.len need
  keygen.disk.read_bytes_loop { start := 0#usize, «end» := i } r need bytes1

/-- [nunatak_stateless::keygen::disk::head_digest]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.head_digest
  (rules : Std.U32) (fields : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        100#u8, 105#u8, 115#u8, 107#u8, 45#u8, 104#u8, 101#u8, 97#u8, 100#u8
        ]))
  oracle.view_at rules s fields

/-- [nunatak_stateless::keygen::disk::digest]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.digest
  (rules : Std.U32) (bytes1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 100#u8, 105#u8, 115#u8, 107#u8 ]))
  oracle.view_at rules s bytes1

/-- [nunatak_stateless::keygen::disk::read_flag]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.read_flag
  (r : bytes.Reader) :
  Result ((core.result.Result Bool Abort) × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar => ok (core.result.Result.Ok false, r2)
    | 1#uscalar => ok (core.result.Result.Ok true, r2)
    | _ => ok (core.result.Result.Err Abort.Malformed, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::put_set]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Last.put_set
  (self : keygen.disk.Last) (w : Std.Usize) (g : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← Array.index_usize self.sums w
  let o ← Array.index_usize a g
  match o with
  | none => alloc.vec.Vec.push out 0#u8
  | some sum =>
    let out1 ← alloc.vec.Vec.push out 1#u8
    let a1 ← Array.index_usize self.tags w
    let v ← Array.index_usize a1 g
    let s := alloc.vec.Vec.deref v
    let bytes1 ← keygen.key.tag_bytes s
    let s1 := alloc.vec.Vec.deref bytes1
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) bytes1
    let s2 ← lift (Array.to_slice sum)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::put]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Last.put_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v k
    let s := alloc.vec.Vec.deref v1
    let out1 ← keygen.wire.put_values s out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::put]: loop 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Last.put_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.disk.Last.put_loop0.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::put]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Last.put_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (a1 : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)
  (b : Bool) (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    if w != me
    then
      let g ← keys.givers me w
      let i ← Array.index_usize g 0#usize
      let out1 ←
        keygen.disk.Last.put_set
          { replies := v, finals := v1, tags := a, sums := a1, finished := b }
          w i out
      let i1 ← Array.index_usize g 0#usize
      let a2 ← Array.index_usize a1 w
      let o1 ← Array.index_usize a2 i1
      let i2 ← Array.index_usize g 1#usize
      let a3 ← Array.index_usize a1 w
      let o2 ← Array.index_usize a3 i2
      match o1 with
      | none =>
        let i3 ← Array.index_usize g 1#usize
        let out2 ←
          keygen.disk.Last.put_set
            { replies := v, finals := v1, tags := a, sums := a1, finished := b
            } w i3 out1
        ok (cont (iter1, out2))
      | some a4 =>
        match o2 with
        | none =>
          let i3 ← Array.index_usize g 1#usize
          let out2 ←
            keygen.disk.Last.put_set
              {
                replies := v,
                finals := v1,
                tags := a,
                sums := a1,
                finished := b
              } w i3 out1
          ok (cont (iter1, out2))
        | some b1 =>
          let s ← lift (Array.to_slice a4)
          let s1 ← lift (Array.to_slice b1)
          let b2 ← code.same s s1
          if b2
          then let out2 ← alloc.vec.Vec.push out1 2#u8
               ok (cont (iter1, out2))
          else
            let i3 ← Array.index_usize g 1#usize
            let out2 ←
              keygen.disk.Last.put_set
                {
                  replies := v,
                  finals := v1,
                  tags := a,
                  sums := a1,
                  finished := b
                } w i3 out1
            ok (cont (iter1, out2))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::put]: loop 1:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Last.put_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (a1 : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)
  (b : Bool) (me : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.disk.Last.put_loop1.body v v1 a a1 b me iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::put]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Last.put
  (self : keygen.disk.Last) (me : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.replies
  let out1 ←
    keygen.disk.Last.put_loop0 { start := 0#usize, «end» := i } self.replies
      out
  let out2 ← keygen.wire.put_sigs self.finals out1
  let out3 ←
    keygen.disk.Last.put_loop1 { start := 0#usize, «end» := params.PARTIES }
      self.replies self.finals self.tags self.sums self.finished me out2
  let i1 ← lift (UScalar.cast_fromBool .U8 self.finished)
  alloc.vec.Vec.push out3 i1

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::read_set]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Last.read_set
  (self : keygen.disk.Last) (w : Std.Usize) (g : Std.Usize) (lower : Std.Usize)
  (r : bytes.Reader) :
  Result ((core.result.Result Unit Abort) × keygen.disk.Last × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar => ok (core.result.Result.Ok (), self, r2)
    | 1#uscalar =>
      let i ← keygen.disk.SET_BYTES
      let (r3, r4) ← bytes.Reader.take r2 i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let o ← keygen.key.read_key_tags val1
        let r5 ← core.option.Option.ok_or o Abort.Malformed
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let _ ← Array.index_usize self.tags w
          massert (g < 4#usize)
          let (a, index_mut_back) ← Array.index_mut_usize self.tags w
          let (v, index_mut_back1) ← Array.index_mut_usize a g
          let a1 := index_mut_back1 v
          let a2 := index_mut_back a1
          let (a3, index_mut_back2) ← Array.index_mut_usize a2 w
          let (_, index_mut_back3) ← Array.index_mut_usize a3 g
          let (r6, r7) ← bytes.Reader.view r4
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (a4, index_mut_back4) ← Array.index_mut_usize self.sums w
            let a5 ← Array.update a4 g (some val3)
            let a6 := index_mut_back3 val2
            let a7 := index_mut_back2 a6
            let a8 := index_mut_back4 a5
            ok (core.result.Result.Ok (), { self with tags := a7, sums := a8 },
              r7)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r8 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            let a4 := index_mut_back3 val2
            let a5 := index_mut_back2 a4
            ok (r8, { self with tags := a5 }, r7)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r6, self, r4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r5, self, r4)
    | 2#uscalar =>
      let a ← Array.index_usize self.sums w
      let o ← Array.index_usize a lower
      let b := core.option.Option.is_some o
      if b
      then
        let a1 ← Array.index_usize self.tags w
        let v ← Array.index_usize a1 lower
        let v1 ←
          alloc.vec.CloneVec.clone (core.clone.CloneArray 9#usize
            core.clone.CloneU32) v
        let _ ← Array.index_usize self.tags w
        massert (g < 4#usize)
        let (a2, index_mut_back) ← Array.index_mut_usize self.tags w
        let (v2, index_mut_back1) ← Array.index_mut_usize a2 g
        let a3 := index_mut_back1 v2
        let a4 := index_mut_back a3
        let (a5, index_mut_back2) ← Array.index_mut_usize a4 w
        let a6 ← Array.update a5 g v1
        let a7 ← Array.index_usize self.sums w
        let o1 ← Array.index_usize a7 lower
        let (a8, index_mut_back3) ← Array.index_mut_usize self.sums w
        let a9 ← Array.update a8 g o1
        let a10 := index_mut_back2 a6
        let a11 := index_mut_back3 a9
        ok (core.result.Result.Ok (), { self with tags := a10, sums := a11 },
          r2)
      else ok (core.result.Result.Err Abort.Malformed, self, r2)
    | _ => ok (core.result.Result.Err Abort.Malformed, self, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self, r2)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::read_both]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Last.read_both
  (self : keygen.disk.Last) (me : Std.Usize) (w : Std.Usize) (r : bytes.Reader)
  :
  Result ((core.result.Result Unit Abort) × keygen.disk.Last × bytes.Reader)
  := do
  let g ← keys.givers me w
  let i ← Array.index_usize g 0#usize
  let i1 ← Array.index_usize g 0#usize
  let (r1, self1, r2) ← keygen.disk.Last.read_set self w i i1 r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i2 ← Array.index_usize g 1#usize
    let i3 ← Array.index_usize g 0#usize
    keygen.disk.Last.read_set self1 w i2 i3 r2
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self1, r2)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::read_sets]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Last.read_sets_loop.body
  (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.disk.Last) (r : bytes.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.disk.Last ×
    bytes.Reader) ((core.result.Result Unit Abort) × keygen.disk.Last ×
    bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, r))
  | some w =>
    if w != me
    then
      let (r1, self1, r2) ← keygen.disk.Last.read_both self me w r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (cont (iter1, self1, r2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (done (r3, self1, r2))
    else ok (cont (iter1, self, r))

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::read_sets]: loop 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Last.read_sets_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.disk.Last)
  (me : Std.Usize) (r : bytes.Reader) :
  Result ((core.result.Result Unit Abort) × keygen.disk.Last × bytes.Reader)
  := do
  loop
    (fun (iter1, self1, r1) => keygen.disk.Last.read_sets_loop.body me iter1
      self1 r1)
    (iter, self, r)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::read_sets]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.disk.Last.read_sets
  (self : keygen.disk.Last) (me : Std.Usize) (r : bytes.Reader) :
  Result ((core.result.Result Unit Abort) × keygen.disk.Last × bytes.Reader)
  := do
  keygen.disk.Last.read_sets_loop { start := 0#usize, «end» := params.PARTIES }
    self me r

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::read]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Last.read
  (me : Std.Usize) (r : bytes.Reader) :
  Result ((core.result.Result keygen.disk.Last Abort) × bytes.Reader)
  := do
  let (r1, r2) ← keygen.wire.read_replies r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← keygen.wire.read_sigs r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a ← keys.no_key_tags
      let a1 := Array.repeat 4#usize none
      let a2 := Array.repeat 4#usize a1
      let (r5, last, r6) ←
        keygen.disk.Last.read_sets
          {
            replies := val,
            finals := val1,
            tags := a,
            sums := a2,
            finished := false
          } me r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r7, r8) ← keygen.disk.read_flag r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok { last with finished := val2 }, r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.disk.Last (core.convert.FromSame Abort) residual
          ok (r9, r8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.disk.Last (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.disk.Last (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.disk.Last (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::sound]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Last.sound_loop0.body
  (v : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (me : Std.Usize) (body : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (own : Bool) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool) (Bool ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (own, ok1))
  | some k =>
    let own1 : Bool ←
      if own
      then ok true
      else
        do
        let (i, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × (alloc.vec.Vec Std.U8))) v k
        ok (i = me)
    if ok1
    then
      let (i, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          (alloc.vec.Vec Std.U8))) v k
      let s ←
        lift (Array.to_slice
          (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
      let (_, v1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          (alloc.vec.Vec Std.U8))) v k
      let s1 := alloc.vec.Vec.deref v1
      let ok2 ← keygen.seeds.signed ids purpose i s body s1
      ok (cont (iter1, own1, ok2))
    else ok (cont (iter1, own1, false))

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::sound]: loop 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Last.sound_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (me : Std.Usize) (body : Slice Std.U8)
  (own : Bool) (ok1 : Bool) :
  Result (Bool × Bool)
  := do
  loop
    (fun (iter1, own1, ok2) => keygen.disk.Last.sound_loop0.body v ids purpose
      me body iter1 own1 ok2)
    (iter, own, ok1)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::sound]: loop body 2:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Last.sound_loop1_loop0.body
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (a1 : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)
  (me : Std.Usize) (kd : Array Std.U8 64#usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some g =>
    let a2 ← Array.index_usize a1 w
    let o1 ← Array.index_usize a2 g
    match o1 with
    | none => ok (cont (iter1, ok1))
    | some sum =>
      let a3 ← Array.index_usize a w
      let v ← Array.index_usize a3 g
      let s := alloc.vec.Vec.deref v
      let bytes1 ← keygen.key.tag_bytes s
      let ok2 : Bool ←
        if ok1
        then
          do
          let s1 := alloc.vec.Vec.deref bytes1
          let a4 ← keygen.key.tags_digest kd me w s1
          let s2 ← lift (Array.to_slice a4)
          let s3 ← lift (Array.to_slice sum)
          code.same s2 s3
        else ok false
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) bytes1
      ok (cont (iter1, ok2))

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::sound]: loop 2:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Last.sound_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (a1 : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)
  (me : Std.Usize) (kd : Array Std.U8 64#usize) (ok1 : Bool) (w : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.disk.Last.sound_loop1_loop0.body a a1 me kd w
      iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::sound]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Last.sound_loop1.body
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (a1 : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)
  (me : Std.Usize) (kd : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some w =>
    let ok2 ←
      keygen.disk.Last.sound_loop1_loop0
        { start := 0#usize, «end» := params.PARTIES } a a1 me kd ok1 w
    ok (cont (iter1, ok2))

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::sound]: loop 1:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Last.sound_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (a1 : Array (Array (Option (Array Std.U8 64#usize)) 4#usize) 4#usize)
  (me : Std.Usize) (kd : Array Std.U8 64#usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.disk.Last.sound_loop1.body a a1 me kd iter1
      ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Last}::sound]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Last.sound
  (self : keygen.disk.Last) (ids : Array (alloc.vec.Vec Std.U8) 4#usize)
  (purpose : Array Std.U8 64#usize) (me : Std.Usize)
  (kd : Array Std.U8 64#usize) (body : Slice Std.U8) :
  Result Bool
  := do
  let b ← keygen.wire.distinct self.finals
  let ok1 : Bool ←
    if b
    then
      if self.finished
      then
        do
        let i := alloc.vec.Vec.len self.finals
        let i1 ← keygen.seeds.QUORUM
        ok (i >= i1)
      else ok true
    else ok false
  let i := alloc.vec.Vec.len self.finals
  let (own, ok2) ←
    keygen.disk.Last.sound_loop0 { start := 0#usize, «end» := i } self.finals
      ids purpose me body false ok1
  let ok3 ←
    keygen.disk.Last.sound_loop1 { start := 0#usize, «end» := params.PARTIES }
      self.tags self.sums me kd ok2
  if own
  then ok ok3
  else ok false

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::start]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.start
  (rules : Std.U32) (purpose : Array Std.U8 64#usize) (me : Std.Usize)
  (draw : Std.U8) (lost : Bool) (sigma : Array Std.U8 64#usize) :
  Result keygen.disk.Disk
  := do
  let a := Array.repeat 4#usize none
  ok
    {
      rules,
      purpose,
      me,
      draw,
      lost,
      sigma,
      named := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
      parts := a,
      marked := none,
      committed := none,
      last := none
    }

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::mark]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.mark
  (self : keygen.disk.Disk) : Result (Option (Array Std.U8 64#usize)) := do
  match self.marked with
  | none => ok none
  | some m => let a ← keygen.seeds.list_digest self.purpose m.list
              ok (some a)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::bound]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.bound
  (self : keygen.disk.Disk) : Result (Option (Array Std.U8 64#usize)) := do
  match self.committed with
  | none => ok none
  | some c => let a ← keygen.seeds.list_digest self.purpose c.list
              ok (some a)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::bytes]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Disk.bytes_loop0.body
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

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::bytes]: loop 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Disk.bytes_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.disk.Disk.bytes_loop0.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::bytes]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Disk.bytes_loop1.body
  (i : Std.Usize) (a : Array (Option keygen.seeds.Part) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != i
    then
      let o1 ← Array.index_usize a j
      let b := core.option.Option.is_some o1
      let i1 ← lift (UScalar.cast_fromBool .U8 b)
      let out1 ← alloc.vec.Vec.push out i1
      let o2 ← Array.index_usize a j
      match o2 with
      | none => ok (cont (iter1, out1))
      | some x =>
        let out2 ← alloc.vec.Vec.push out1 x.draw
        let s ← lift (Array.to_slice x.p)
        let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s
        ok (cont (iter1, out3))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::bytes]: loop 1:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Disk.bytes_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array (Option keygen.seeds.Part) 4#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.disk.Disk.bytes_loop1.body i a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::bytes]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.bytes
  (self : keygen.disk.Disk) : Result (alloc.vec.Vec Std.U8) := do
  let b := core.option.Option.is_some self.last
  let i ←
    if b
    then do
         let i1 ← keygen.disk.SET_BYTES
         6#usize * i1
    else ok 0#usize
  let i1 ← keygen.disk.ROOM
  let i2 ← i1 + i
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let a ← lift (core.num.U32.to_le_bytes self.rules)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice self.purpose)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let i3 ← lift (UScalar.cast .U8 self.me)
  let out3 ← alloc.vec.Vec.push out2 i3
  let out4 ← alloc.vec.Vec.push out3 self.draw
  let i4 ← lift (UScalar.cast_fromBool .U8 self.lost)
  let out5 ← alloc.vec.Vec.push out4 i4
  let s2 ← lift (Array.to_slice self.sigma)
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s2
  let s3 := alloc.vec.Vec.deref out6
  let head ← keygen.disk.head_digest self.rules s3
  let s4 ← lift (Array.to_slice head)
  let out7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out6 s4
  let i5 := alloc.vec.Vec.len self.named
  let i6 ← lift (UScalar.cast .U8 i5)
  let out8 ← alloc.vec.Vec.push out7 i6
  let i7 := alloc.vec.Vec.len self.named
  let out9 ←
    keygen.disk.Disk.bytes_loop0 { start := 0#usize, «end» := i7 } self.named
      out8
  let out10 ←
    keygen.disk.Disk.bytes_loop1 { start := 0#usize, «end» := params.PARTIES }
      self.me self.parts out9
  let b1 := core.option.Option.is_some self.marked
  let i8 ← lift (UScalar.cast_fromBool .U8 b1)
  let out11 ← alloc.vec.Vec.push out10 i8
  let out12 ←
    match self.marked with
    | none => ok out11
    | some m =>
      do
      let out13 ← keygen.seeds.put_list m.list out11
      let out14 ← keygen.disk.put_bytes m.list self.me m.bytes out13
      keygen.seeds.Certificate.put m.certificate out14
  let b2 := core.option.Option.is_some self.committed
  let i9 ← lift (UScalar.cast_fromBool .U8 b2)
  let out13 ← alloc.vec.Vec.push out12 i9
  let out14 ←
    match self.committed with
    | none => ok out13
    | some c =>
      do
      let out15 ← keygen.seeds.put_list c.list out13
      let out16 ← keygen.disk.put_bytes c.list self.me c.bytes out15
      keygen.wire.put_sigs c.commits out16
  let b3 := core.option.Option.is_some self.last
  let i10 ← lift (UScalar.cast_fromBool .U8 b3)
  let out15 ← alloc.vec.Vec.push out14 i10
  let out16 ←
    match self.last with
    | none => ok out15
    | some last => keygen.disk.Last.put last self.me out15
  let s5 := alloc.vec.Vec.deref out16
  let digest ← keygen.disk.digest self.rules s5
  let s6 ← lift (Array.to_slice digest)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out16 s6

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::encode]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.encode
  (self : keygen.disk.Disk) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let v ← keygen.disk.Disk.bytes self
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::read_head]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.read_head
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result keygen.disk.Disk Abort)
  := do
  let i := Slice.len bytes1
  let i1 ← keygen.disk.HEAD
  if i < i1
  then ok (core.result.Result.Err Abort.Key)
  else
    let i2 ← Slice.index_usize bytes1 0#usize
    let i3 ← Slice.index_usize bytes1 1#usize
    let i4 ← Slice.index_usize bytes1 2#usize
    let i5 ← Slice.index_usize bytes1 3#usize
    let rules ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i2, i3, i4, i5 ]))
    let i6 ← keygen.disk.HEAD_FIELDS
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes1
        { «end» := i6 }
    let a ← keygen.disk.head_digest rules s
    let s1 ← lift (Array.to_slice a)
    let i7 ← keygen.disk.HEAD_FIELDS
    let i8 ← keygen.disk.HEAD
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes1 { start := i7, «end» := i8 }
    let b ← code.same s1 s2
    if b
    then
      let i9 ← Slice.index_usize bytes1 68#usize
      let me ← lift (UScalar.cast .Usize i9)
      let draw ← Slice.index_usize bytes1 69#usize
      let lost ← Slice.index_usize bytes1 70#usize
      if me >= params.PARTIES
      then ok (core.result.Result.Err Abort.Key)
      else
        if draw >= params.DRAWS
        then ok (core.result.Result.Err Abort.Key)
        else
          if lost > 1#u8
          then ok (core.result.Result.Err Abort.Key)
          else
            let a1 := Array.repeat 64#usize 0#u8
            let a2 := Array.repeat 64#usize 0#u8
            let d ← keygen.disk.Disk.start rules a2 me draw (lost = 1#u8) a1
            let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut d.purpose)
            let s4 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
                { start := 4#usize, «end» := 68#usize }
            let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
            let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut d.sigma)
            let i10 ← keygen.disk.HEAD_FIELDS
            let s7 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
                { start := 71#usize, «end» := i10 }
            let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
            let a3 := to_slice_mut_back s5
            let a4 := to_slice_mut_back1 s8
            ok (core.result.Result.Ok { d with purpose := a3, sigma := a4 })
    else ok (core.result.Result.Err Abort.Key)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::head]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.head
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result keygen.disk.Disk Abort)
  := do
  keygen.disk.Disk.read_head bytes1

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::read_part]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.read_part
  (self : keygen.disk.Disk) (j : Std.Usize) (r : bytes.Reader) :
  Result ((core.result.Result Unit Abort) × keygen.disk.Disk × bytes.Reader)
  := do
  let (r1, r2) ← keygen.disk.read_flag r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then
      let (r3, r4) ← bytes.Reader.byte r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r5, r6) ← bytes.Reader.key r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let a ←
            Array.update self.parts j (some ({ draw := val1, p := val2 } :
              keygen.seeds.Part))
          ok (core.result.Result.Ok (), { self with parts := a }, r6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r7, self, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r5, self, r4)
    else ok (core.result.Result.Ok (), self, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self, r2)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::read_parts]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Disk.read_parts_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.disk.Disk)
  (r : bytes.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.disk.Disk ×
    bytes.Reader) ((core.result.Result Unit Abort) × keygen.disk.Disk ×
    bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, r))
  | some j =>
    if j != self.me
    then
      let (r1, self1, r2) ← keygen.disk.Disk.read_part self j r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (cont (iter1, self1, r2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (done (r3, self1, r2))
    else ok (cont (iter1, self, r))

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::read_parts]: loop 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Disk.read_parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.disk.Disk)
  (r : bytes.Reader) :
  Result ((core.result.Result Unit Abort) × keygen.disk.Disk × bytes.Reader)
  := do
  loop
    (fun (iter1, self1, r1) => keygen.disk.Disk.read_parts_loop.body iter1
      self1 r1)
    (iter, self, r)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::read_parts]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.disk.Disk.read_parts
  (self : keygen.disk.Disk) (r : bytes.Reader) :
  Result ((core.result.Result Unit Abort) × keygen.disk.Disk × bytes.Reader)
  := do
  keygen.disk.Disk.read_parts_loop
    { start := 0#usize, «end» := params.PARTIES } self r

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::read_names]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Disk.read_names_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.disk.Disk)
  (r : bytes.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.disk.Disk ×
    bytes.Reader) ((core.result.Result Unit Abort) × keygen.disk.Disk ×
    bytes.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, r))
  | some _ =>
    let (r1, r2) ← bytes.Reader.view r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← alloc.vec.Vec.push self.named val
      ok (cont (iter1, { self with named := v }, r2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r3, self, r2))

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::read_names]: loop 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Disk.read_names_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.disk.Disk)
  (r : bytes.Reader) :
  Result ((core.result.Result Unit Abort) × keygen.disk.Disk × bytes.Reader)
  := do
  loop
    (fun (iter1, self1, r1) => keygen.disk.Disk.read_names_loop.body iter1
      self1 r1)
    (iter, self, r)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::read_names]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.read_names
  (self : keygen.disk.Disk) (r : bytes.Reader) :
  Result ((core.result.Result Unit Abort) × keygen.disk.Disk × bytes.Reader)
  := do
  let (r1, r2) ← bytes.Reader.byte r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let count ← lift (UScalar.cast .Usize val)
    if count > keygen.disk.NAMED
    then ok (core.result.Result.Err Abort.Malformed, self, r2)
    else
      keygen.disk.Disk.read_names_loop { start := 0#usize, «end» := count }
        self r2
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self, r2)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::read_body]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.read_body
  (self : keygen.disk.Disk) (body : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keygen.disk.Disk)
  := do
  let r ← bytes.Reader.new body
  let (r1, self1, r2) ← keygen.disk.Disk.read_names self r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r3, self2, r4) ← keygen.disk.Disk.read_parts self1 r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r5, r6) ← keygen.disk.read_flag r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if val
        then
          let (r7, r8) ← keygen.seeds.read_list r6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (r9, r10) ← keygen.disk.read_bytes val1 self2.me r8
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (r11, r12) ← keygen.seeds.Certificate.read r10
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (r13, r14) ← keygen.disk.read_flag r12
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r13
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  if val4
                  then
                    let (r15, r16) ← keygen.seeds.read_list r14
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r15
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue val5 =>
                      let (r17, r18) ← keygen.disk.read_bytes val5 self2.me r16
                      let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r17
                      match cf8 with
                      | core.ops.control_flow.ControlFlow.Continue val6 =>
                        let (r19, r20) ← keygen.wire.read_sigs r18
                        let cf9 ←
                          core.result.Result.Insts.CoreOpsTry.branch r19
                        match cf9 with
                        | core.ops.control_flow.ControlFlow.Continue val7 =>
                          let (r21, r22) ← keygen.disk.read_flag r20
                          let cf10 ←
                            core.result.Result.Insts.CoreOpsTry.branch r21
                          match cf10 with
                          | core.ops.control_flow.ControlFlow.Continue val8 =>
                            if val8
                            then
                              let (r23, r24) ←
                                keygen.disk.Last.read self2.me r22
                              let cf11 ←
                                core.result.Result.Insts.CoreOpsTry.branch r23
                              match cf11 with
                              | core.ops.control_flow.ControlFlow.Continue val9
                                =>
                                let b ← bytes.Reader.done r24
                                if b
                                then
                                  ok (core.result.Result.Ok (),
                                    {
                                      self2
                                        with
                                        marked :=
                                          (some
                                            {
                                              list := val1,
                                              bytes := val2,
                                              certificate := val3
                                            }),
                                        committed :=
                                          (some
                                            {
                                              list := val5,
                                              bytes := val6,
                                              commits := val7
                                            }),
                                        last := (some val9)
                                    })
                                else
                                  ok (core.result.Result.Err Abort.Malformed,
                                    {
                                      self2
                                        with
                                        marked :=
                                          (some
                                            {
                                              list := val1,
                                              bytes := val2,
                                              certificate := val3
                                            }),
                                        committed :=
                                          (some
                                            {
                                              list := val5,
                                              bytes := val6,
                                              commits := val7
                                            }),
                                        last := (some val9)
                                    })
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r25 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    Unit (core.convert.FromSame Abort) residual
                                ok (r25,
                                  {
                                    self2
                                      with
                                      marked :=
                                        (some
                                          {
                                            list := val1,
                                            bytes := val2,
                                            certificate := val3
                                          }),
                                      committed :=
                                        (some
                                          {
                                            list := val5,
                                            bytes := val6,
                                            commits := val7
                                          })
                                  })
                            else
                              let b ← bytes.Reader.done r22
                              if b
                              then
                                ok (core.result.Result.Ok (),
                                  {
                                    self2
                                      with
                                      marked :=
                                        (some
                                          {
                                            list := val1,
                                            bytes := val2,
                                            certificate := val3
                                          }),
                                      committed :=
                                        (some
                                          {
                                            list := val5,
                                            bytes := val6,
                                            commits := val7
                                          })
                                  })
                              else
                                ok (core.result.Result.Err Abort.Malformed,
                                  {
                                    self2
                                      with
                                      marked :=
                                        (some
                                          {
                                            list := val1,
                                            bytes := val2,
                                            certificate := val3
                                          }),
                                      committed :=
                                        (some
                                          {
                                            list := val5,
                                            bytes := val6,
                                            commits := val7
                                          })
                                  })
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r23 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                Unit (core.convert.FromSame Abort) residual
                            ok (r23,
                              {
                                self2
                                  with
                                  marked :=
                                    (some
                                      {
                                        list := val1,
                                        bytes := val2,
                                        certificate := val3
                                      }),
                                  committed :=
                                    (some
                                      {
                                        list := val5,
                                        bytes := val6,
                                        commits := val7
                                      })
                              })
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r21 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r21,
                            {
                              self2
                                with
                                marked :=
                                  (some
                                    {
                                      list := val1,
                                      bytes := val2,
                                      certificate := val3
                                    })
                            })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r19 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame Abort) residual
                        ok (r19,
                          {
                            self2
                              with
                              marked :=
                                (some
                                  {
                                    list := val1,
                                    bytes := val2,
                                    certificate := val3
                                  })
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r17 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame Abort) residual
                      ok (r17,
                        {
                          self2
                            with
                            marked :=
                              (some
                                {
                                  list := val1,
                                  bytes := val2,
                                  certificate := val3
                                })
                        })
                  else
                    let (r15, r16) ← keygen.disk.read_flag r14
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r15
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue val5 =>
                      if val5
                      then
                        let (r17, r18) ← keygen.disk.Last.read self2.me r16
                        let cf8 ←
                          core.result.Result.Insts.CoreOpsTry.branch r17
                        match cf8 with
                        | core.ops.control_flow.ControlFlow.Continue val6 =>
                          let b ← bytes.Reader.done r18
                          if b
                          then
                            ok (core.result.Result.Ok (),
                              {
                                self2
                                  with
                                  marked :=
                                    (some
                                      {
                                        list := val1,
                                        bytes := val2,
                                        certificate := val3
                                      }),
                                  last := (some val6)
                              })
                          else
                            ok (core.result.Result.Err Abort.Malformed,
                              {
                                self2
                                  with
                                  marked :=
                                    (some
                                      {
                                        list := val1,
                                        bytes := val2,
                                        certificate := val3
                                      }),
                                  last := (some val6)
                              })
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r19 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r19,
                            {
                              self2
                                with
                                marked :=
                                  (some
                                    {
                                      list := val1,
                                      bytes := val2,
                                      certificate := val3
                                    })
                            })
                      else
                        let b ← bytes.Reader.done r16
                        if b
                        then
                          ok (core.result.Result.Ok (),
                            {
                              self2
                                with
                                marked :=
                                  (some
                                    {
                                      list := val1,
                                      bytes := val2,
                                      certificate := val3
                                    })
                            })
                        else
                          ok (core.result.Result.Err Abort.Malformed,
                            {
                              self2
                                with
                                marked :=
                                  (some
                                    {
                                      list := val1,
                                      bytes := val2,
                                      certificate := val3
                                    })
                            })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r17 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame Abort) residual
                      ok (r17,
                        {
                          self2
                            with
                            marked :=
                              (some
                                {
                                  list := val1,
                                  bytes := val2,
                                  certificate := val3
                                })
                        })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r15 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame Abort) residual
                  ok (r15,
                    {
                      self2
                        with
                        marked :=
                          (some
                            { list := val1, bytes := val2, certificate := val3
                            })
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r13 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame Abort) residual
                ok (r13, self2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r11 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r11, self2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r9 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r9, self2)
        else
          let (r7, r8) ← keygen.disk.read_flag r6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            if val1
            then
              let (r9, r10) ← keygen.seeds.read_list r8
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let (r11, r12) ← keygen.disk.read_bytes val2 self2.me r10
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  let (r13, r14) ← keygen.wire.read_sigs r12
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r13
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val4 =>
                    let (r15, r16) ← keygen.disk.read_flag r14
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r15
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue val5 =>
                      if val5
                      then
                        let (r17, r18) ← keygen.disk.Last.read self2.me r16
                        let cf8 ←
                          core.result.Result.Insts.CoreOpsTry.branch r17
                        match cf8 with
                        | core.ops.control_flow.ControlFlow.Continue val6 =>
                          let b ← bytes.Reader.done r18
                          if b
                          then
                            ok (core.result.Result.Ok (),
                              {
                                self2
                                  with
                                  committed :=
                                    (some
                                      {
                                        list := val2,
                                        bytes := val3,
                                        commits := val4
                                      }),
                                  last := (some val6)
                              })
                          else
                            ok (core.result.Result.Err Abort.Malformed,
                              {
                                self2
                                  with
                                  committed :=
                                    (some
                                      {
                                        list := val2,
                                        bytes := val3,
                                        commits := val4
                                      }),
                                  last := (some val6)
                              })
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r19 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              Unit (core.convert.FromSame Abort) residual
                          ok (r19,
                            {
                              self2
                                with
                                committed :=
                                  (some
                                    {
                                      list := val2,
                                      bytes := val3,
                                      commits := val4
                                    })
                            })
                      else
                        let b ← bytes.Reader.done r16
                        if b
                        then
                          ok (core.result.Result.Ok (),
                            {
                              self2
                                with
                                committed :=
                                  (some
                                    {
                                      list := val2,
                                      bytes := val3,
                                      commits := val4
                                    })
                            })
                        else
                          ok (core.result.Result.Err Abort.Malformed,
                            {
                              self2
                                with
                                committed :=
                                  (some
                                    {
                                      list := val2,
                                      bytes := val3,
                                      commits := val4
                                    })
                            })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r17 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame Abort) residual
                      ok (r17,
                        {
                          self2
                            with
                            committed :=
                              (some
                                { list := val2, bytes := val3, commits := val4
                                })
                        })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r15 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame Abort) residual
                    ok (r15, self2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r13 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame Abort) residual
                  ok (r13, self2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r11 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame Abort) residual
                ok (r11, self2)
            else
              let (r9, r10) ← keygen.disk.read_flag r8
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                if val2
                then
                  let (r11, r12) ← keygen.disk.Last.read self2.me r10
                  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
                  match cf5 with
                  | core.ops.control_flow.ControlFlow.Continue val3 =>
                    let b ← bytes.Reader.done r12
                    if b
                    then
                      ok (core.result.Result.Ok (),
                        { self2 with last := (some val3) })
                    else
                      ok (core.result.Result.Err Abort.Malformed,
                        { self2 with last := (some val3) })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r13 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame Abort) residual
                    ok (r13, self2)
                else
                  let b ← bytes.Reader.done r10
                  if b
                  then ok (core.result.Result.Ok (), self2)
                  else ok (core.result.Result.Err Abort.Malformed, self2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r11 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame Abort) residual
                ok (r11, self2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r9 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r9, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r7, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r5, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self1)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::read]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.read
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result keygen.disk.Disk Abort)
  := do
  let r ← keygen.disk.Disk.read_head bytes1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len bytes1
    let i1 ← keygen.disk.HEAD
    let i2 ← i1 + 64#usize
    if i < i2
    then ok (core.result.Result.Err Abort.Key)
    else
      let i3 := Slice.len bytes1
      let «end» ← i3 - 64#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes1
          { «end» }
      let a ← keygen.disk.digest val.rules s
      let s1 ← lift (Array.to_slice a)
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
          { start := «end» }
      let b ← code.same s1 s2
      if b
      then
        let i4 ← keygen.disk.HEAD
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
            { start := i4, «end» }
        let (r1, disk) ← keygen.disk.Disk.read_body val s3
        match r1 with
        | core.result.Result.Ok _ => ok (core.result.Result.Ok disk)
        | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Key)
      else ok (core.result.Result.Err Abort.Key)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.disk.Disk (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::decode]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.decode
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result keygen.disk.Disk Abort)
  := do
  keygen.disk.Disk.read bytes1

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::sound]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.disk.Disk.sound_loop.body
  (a : Array (Option keygen.seeds.Part) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    let o1 ← Array.index_usize a j
    match o1 with
    | none => ok (cont (iter1, ok1))
    | some x =>
      if ok1
      then ok (cont (iter1, x.draw < params.DRAWS))
      else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::sound]: loop 0:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.disk.Disk.sound_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Option keygen.seeds.Part) 4#usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.disk.Disk.sound_loop.body a iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::keygen::disk::{nunatak_stateless::keygen::disk::Disk}::sound]:
    Source: 'nunatak-stateless/src/keygen/disk.rs' -/
def _root_.nunatak_stateless.keygen.disk.Disk.sound
  (self : keygen.disk.Disk) (ids : Array (alloc.vec.Vec Std.U8) 4#usize) :
  Result Bool
  := do
  let b := core.option.Option.is_none self.last
  let ok1 : Bool ←
    if b
    then ok true
    else ok (core.option.Option.is_some self.committed)
  let ok2 ←
    keygen.disk.Disk.sound_loop { start := 0#usize, «end» := params.PARTIES }
      self.parts ok1
  let ok3 : Bool ←
    match self.marked with
    | none => ok ok2
    | some m =>
      if ok2
      then
        do
        let b1 ← keygen.seeds.list_valid ids self.purpose m.list
        if b1
        then
          let b2 ← keygen.seeds.holds self.purpose m.list self.me m.bytes
          if b2
          then
            let s := alloc.vec.Vec.deref self.named
            let a ← keygen.seeds.list_digest self.purpose m.list
            keygen.seeds.Certificate.valid m.certificate ids self.purpose s a
          else ok false
        else ok false
      else ok false
  match self.committed with
  | none => ok ok3
  | some c =>
    if ok3
    then
      let b1 ← keygen.seeds.list_valid ids self.purpose c.list
      if b1
      then
        let b2 ← keygen.seeds.holds self.purpose c.list self.me c.bytes
        if b2
        then
          let s ←
            lift (Array.to_slice
              (Array.make 6#usize [
                99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
                ]))
          let a ← keygen.seeds.list_digest self.purpose c.list
          let s1 ← lift (Array.to_slice a)
          let i ← keygen.seeds.COMMITS
          keygen.seeds.enough ids self.purpose c.commits s s1 i
        else ok false
      else ok false
    else ok false

end nunatak_stateless
