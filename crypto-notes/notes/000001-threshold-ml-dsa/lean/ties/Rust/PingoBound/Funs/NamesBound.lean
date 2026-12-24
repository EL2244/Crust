-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.PingoBound.Funs.RelationLate
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::names::bound::commit]:
    Source: 'glaze/shared/src/names/bound.rs' -/
def _root_.pingo.names.bound.commit
  (pid : Array Std.U8 64#usize) (tr : Array Std.U8 64#usize) (b : Std.Usize)
  (party : Std.Usize) (sd : Array Std.U8 48#usize) (attempts : Std.Usize) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U32))
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ b, party ]))
  let «name» ← names.input pid s
  let s1 ← lift (Array.to_slice tr)
  let name1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «name» s1
  let s2 := alloc.vec.Vec.deref name1
  names.commit s2 sd attempts

/-- [pingo::names::bound::open]: loop body 1:
    Source: 'glaze/shared/src/names/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.names.bound.open_loop0_loop0.body
  (cells : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize))) (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) cells
        x
    let i1 ← x / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 256#usize)) out i1
    let i2 ← x % 256#usize
    let i3 ← lift (UScalar.cast .U16 i)
    let a1 ← Array.update a i2 i3
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [pingo::names::bound::open]: loop 1:
    Source: 'glaze/shared/src/names/bound.rs' -/
@[rust_loop]
def _root_.pingo.names.bound.open_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cells : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, out1) => names.bound.open_loop0_loop0.body cells iter1 out1)
    (iter, out)

/-- [pingo::names::bound::open]: loop body 2:
    Source: 'glaze/shared/src/names/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.names.bound.open_loop0_loop1.body
  (pad : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (cells : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) cells
        x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pad x
    let i2 ← lift (core.num.U32.wrapping_sub i i1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        cells x
    let i3 ← lift (i2 &&& 1023#u32)
    let cells1 := index_mut_back i3
    ok (cont (iter1, cells1))

/-- [pingo::names::bound::open]: loop 2:
    Source: 'glaze/shared/src/names/bound.rs' -/
@[rust_loop]
def _root_.pingo.names.bound.open_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (cells : alloc.vec.Vec Std.U32)
  (pad : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, cells1) => names.bound.open_loop0_loop1.body pad iter1 cells1)
    (iter, cells)

/-- [pingo::names::bound::open]: loop body 0:
    Source: 'glaze/shared/src/names/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.names.bound.open_loop0.body
  (pid : Array Std.U8 64#usize) (tr : Array Std.U8 64#usize) (b : Std.Usize)
  (parties : Slice Std.Usize) (cms : Slice Std.U8)
  (sds : Slice (Array Std.U8 48#usize)) (attempts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cells : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (core.result.Result (alloc.vec.Vec (Array Std.U16 256#usize))
    Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let a := Array.repeat 256#usize 0#u16
    let i := alloc.vec.Vec.len cells
    let i1 ← i / 256#usize
    let out ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU16)
        a i1
    let i2 := alloc.vec.Vec.len cells
    let out1 ←
      names.bound.open_loop0_loop0 { start := 0#usize, «end» := i2 } cells out
    ok (done (core.result.Result.Ok out1))
  | some a =>
    let i ← Slice.index_usize parties a
    let a1 ← Slice.index_usize sds a
    let (cm, pad) ← names.bound.commit pid tr b i a1 attempts
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) cm ()
    let i1 ← 64#usize * a
    let i2 ← 64#usize * a
    let i3 ← i2 + 64#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) cms { start := i1, «end» := i3 }
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b1
    then ok (done (core.result.Result.Err Abort.Test))
    else
      let i4 := alloc.vec.Vec.len cells
      let cells1 ←
        names.bound.open_loop0_loop1 { start := 0#usize, «end» := i4 } cells
          pad
      ok (cont (iter1, cells1))

/-- [pingo::names::bound::open]: loop 0:
    Source: 'glaze/shared/src/names/bound.rs' -/
@[rust_loop]
def _root_.pingo.names.bound.open_loop0
  (iter : core.ops.range.Range Std.Usize) (pid : Array Std.U8 64#usize)
  (tr : Array Std.U8 64#usize) (b : Std.Usize) (parties : Slice Std.Usize)
  (cms : Slice Std.U8) (sds : Slice (Array Std.U8 48#usize))
  (attempts : Std.Usize) (cells : alloc.vec.Vec Std.U32) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U16 256#usize)) Abort)
  := do
  loop
    (fun (iter1, cells1) => names.bound.open_loop0.body pid tr b parties cms
      sds attempts iter1 cells1)
    (iter, cells)

/-- [pingo::names::bound::open]:
    Source: 'glaze/shared/src/names/bound.rs' -/
def _root_.pingo.names.bound.open
  (pid : Array Std.U8 64#usize) (tr : Array Std.U8 64#usize) (b : Std.Usize)
  (parties : Slice Std.Usize) (cms : Slice Std.U8) (padded : Slice Std.U8)
  (sds : Slice (Array Std.U8 48#usize)) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U16 256#usize)) Abort)
  := do
  let i := Slice.len padded
  let i1 ← names.CELL_BYTES
  let attempts ← i / i1
  let i2 ← names.CELLS
  let i3 ← attempts * i2
  let r ← wire.unpack padded 10#u32 i3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i4 := Slice.len parties
    names.bound.open_loop0 { start := 0#usize, «end» := i4 } pid tr b parties
      cms sds attempts val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Array Std.U16 256#usize)) (core.convert.FromSame Abort)
      residual

/-- [pingo::names::bound::sizes]:
    Source: 'glaze/shared/src/names/bound.rs' -/
def _root_.pingo.names.bound.sizes
  (late : Bool) : Result ((alloc.vec.Vec Std.U8) × Std.Usize) := do
  if late
  then
    let a ← relation.late.SIZES
    let s ← lift (Array.to_slice a)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i ← relation.late.LEAF
    ok (v, i)
  else
    let a ← params.SIZES
    let s ← lift (Array.to_slice a)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (v, params.LEAF)

/-- [pingo::names::bound::proof_len]:
    Source: 'glaze/shared/src/names/bound.rs' -/
def _root_.pingo.names.bound.proof_len
  (d : params.Derived) (layout : engine.Layout) (late : Bool) :
  Result Std.Usize
  := do
  let i ← tree.depth layout.attempts
  let i1 ← 64#usize * i
  let i2 ← 32#usize + i1
  let (v, _) ← names.bound.sizes late
  let s := alloc.vec.Vec.deref v
  let i3 ← wire.masked_len s d.extra
  let i4 ← i2 + i3
  let i5 ← 32#usize * params.FOLD
  i4 + i5

/-- [pingo::names::bound::seal]:
    Source: 'glaze/shared/src/names/bound.rs' -/
def _root_.pingo.names.bound.seal
  (ct1 : Array Std.U8 64#usize) (k : Std.Usize) (party : Std.Usize)
  (sent : Slice Std.U8) (good : Std.U8) (passes : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice ct1)
  let a ← hash.number k
  let s1 ← lift (Array.to_slice a)
  let a1 ← hash.number party
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ good ]))
  let s4 ←
    lift (Array.to_slice (Array.make 6#usize [ s, s1, s2, sent, s3, passes ]))
  hash.xof (Rust.toStr "pingo/seal") s4

end pingo
