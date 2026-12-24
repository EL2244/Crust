-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.Store
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::pick::turn]:
    Source: 'seed-engine/src/pick.rs' -/
def _root_.seed_engine.pick.turn (x : Std.U64) : Result Std.U64 := do
  let i ← x >>> 7#i32
  let i1 ← lift (x ^^^ i)
  let t ← lift (i1 &&& 47851476196393130#u64)
  let i2 ← t <<< 7#i32
  let i3 ← lift (t ^^^ i2)
  let x1 ← lift (x ^^^ i3)
  let i4 ← x1 >>> 14#i32
  let i5 ← lift (x1 ^^^ i4)
  let t1 ← lift (i5 &&& 225176545447116#u64)
  let i6 ← t1 <<< 14#i32
  let i7 ← lift (t1 ^^^ i6)
  let x2 ← lift (x1 ^^^ i7)
  let i8 ← x2 >>> 28#i32
  let i9 ← lift (x2 ^^^ i8)
  let t2 ← lift (i9 &&& 4042322160#u64)
  let i10 ← lift (x2 ^^^ t2)
  let i11 ← t2 <<< 28#i32
  ok (i10 ^^^ i11)

/-- [seed_engine::pick::swap]:
    Source: 'seed-engine/src/pick.rs' -/
def _root_.seed_engine.pick.swap
  (J : Std.Usize) (v : Array Std.U64 8#usize) (a : Std.Usize) (b : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let i ← Array.index_usize v a
  let i1 ← i >>> J
  let i2 ← Array.index_usize v b
  let i3 ← lift (i1 ^^^ i2)
  let i4 ← 1#u64 <<< J
  let i5 ← i4 + 1#u64
  let i6 ← core.num.U64.MAX / i5
  let t ← lift (i3 &&& i6)
  let i7 ← t <<< J
  let i8 ← Array.index_usize v a
  let i9 ← lift (i8 ^^^ i7)
  let v1 ← Array.update v a i9
  let i10 ← Array.index_usize v1 b
  let i11 ← lift (i10 ^^^ t)
  Array.update v1 b i11

/-- [seed_engine::pick::turn_bytes]: loop body 0:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.turn_bytes_loop0.body
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← i + 4#usize
    let v1 ← pick.swap 32#usize v i i1
    ok (cont (iter1, v1))

/-- [seed_engine::pick::turn_bytes]: loop 0:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.turn_bytes_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, v1) => pick.turn_bytes_loop0.body iter1 v1)
    (iter, v)

/-- [seed_engine::pick::turn_bytes]: loop body 1:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.turn_bytes_loop1.body
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← lift (i &&& 2#usize)
    let i2 ← i + i1
    let i3 ← lift (i &&& 2#usize)
    let i4 ← i + i3
    let i5 ← i4 + 2#usize
    let v1 ← pick.swap 16#usize v i2 i5
    ok (cont (iter1, v1))

/-- [seed_engine::pick::turn_bytes]: loop 1:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.turn_bytes_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, v1) => pick.turn_bytes_loop1.body iter1 v1)
    (iter, v)

/-- [seed_engine::pick::turn_bytes]: loop body 2:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.turn_bytes_loop2.body
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let v1 ← pick.swap 8#usize v i1 i3
    ok (cont (iter1, v1))

/-- [seed_engine::pick::turn_bytes]: loop 2:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.turn_bytes_loop2
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, v1) => pick.turn_bytes_loop2.body iter1 v1)
    (iter, v)

/-- [seed_engine::pick::turn_bytes]:
    Source: 'seed-engine/src/pick.rs' -/
def _root_.seed_engine.pick.turn_bytes
  (v : Array Std.U64 8#usize) : Result (Array Std.U64 8#usize) := do
  let v1 ← pick.turn_bytes_loop0 { start := 0#usize, «end» := 4#usize } v
  let v2 ← pick.turn_bytes_loop1 { start := 0#usize, «end» := 4#usize } v1
  pick.turn_bytes_loop2 { start := 0#usize, «end» := 4#usize } v2

/-- [seed_engine::pick::spread]: loop body 1:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.spread_loop0_loop0.body
  (planes : Slice Std.U64) (words : Std.Usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let i ← c * words
    let i1 ← i + w
    let i2 ← Slice.index_usize planes i1
    let a ← Array.update v c i2
    ok (cont (iter1, a))

/-- [seed_engine::pick::spread]: loop 1:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.spread_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (words : Std.Usize) (v : Array Std.U64 8#usize) (w : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, v1) => pick.spread_loop0_loop0.body planes words w iter1 v1)
    (iter, v)

/-- [seed_engine::pick::spread]: loop body 2:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.spread_loop0_loop1.body
  (v : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some k1 =>
    let i ← 8#usize * k1
    let i1 ← 8#usize * k1
    let i2 ← i1 + 8#usize
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) «to»
        { start := i, «end» := i2 }
    let i3 ← Array.index_usize v k1
    let i4 ← pick.turn i3
    let a ← lift (core.num.U64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let to1 := index_mut_back s2
    ok (cont (iter1, to1))

/-- [seed_engine::pick::spread]: loop 2:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.spread_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U64 8#usize)
  («to» : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, to1) => pick.spread_loop0_loop1.body v iter1 to1)
    (iter, «to»)

/-- [seed_engine::pick::spread]: loop body 0:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.spread_loop0.body
  (planes : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize)
  (words : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U8) (v : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    (Array Std.U64 8#usize)) ((Slice Std.U8) × (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, v))
  | some w =>
    let v1 := Array.repeat 8#usize 0#u64
    let v2 ←
      pick.spread_loop0_loop0 { start := 0#usize, «end» := m } planes words v1
        w
    let v3 ← pick.turn_bytes v2
    let i ← 64#usize * w
    let i1 ← «at» + i
    let i2 ← w + 1#usize
    let i3 ← 64#usize * i2
    let i4 ← «at» + i3
    let («to», index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        { start := i1, «end» := i4 }
    let to1 ←
      pick.spread_loop0_loop1 { start := 0#usize, «end» := 8#usize } v3 «to»
    let out1 := index_mut_back to1
    ok (cont (iter1, out1, v3))

/-- [seed_engine::pick::spread]: loop 0:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.spread_loop0
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (m : Std.Usize) (out : Slice Std.U8) («at» : Std.Usize) (words : Std.Usize)
  (v : Array Std.U64 8#usize) :
  Result ((Slice Std.U8) × (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1, v1) => pick.spread_loop0.body planes m «at» words iter1
      out1 v1)
    (iter, out, v)

/-- [seed_engine::pick::spread]:
    Source: 'seed-engine/src/pick.rs' -/
def _root_.seed_engine.pick.spread
  (planes : Slice Std.U64) (m : Std.Usize) (out : Slice Std.U8)
  («at» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len planes
  let words ← i / m
  let v := Array.repeat 8#usize 0#u64
  let (out1, v1) ←
    pick.spread_loop0 { start := 0#usize, «end» := words } planes m out «at»
      words v
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) v1
  ok out1

/-- [seed_engine::pick::lanes]: loop body 0:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.lanes_loop0.body
  (plan : program.Plan) («from» : Slice program.Wire)
  (iter : core.ops.range.Range Std.Usize) (total : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize)
    (program.Plan × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, total))
  | some i =>
    let w ← Slice.index_usize «from» i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w
    let total1 ← total + n.count
    ok (cont (iter1, total1))

/-- [seed_engine::pick::lanes]: loop 0:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.lanes_loop0
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  («from» : Slice program.Wire) (total : Std.Usize) :
  Result (program.Plan × Std.Usize)
  := do
  loop
    (fun (iter1, total1) => pick.lanes_loop0.body plan «from» iter1 total1)
    (iter, total)

/-- [seed_engine::pick::lanes]: loop body 1:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.lanes_loop1.body
  (plan : program.Plan) (of : Slice store.Data) («from» : Slice program.Wire)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let w ← Slice.index_usize «from» i
    let d ← Slice.index_usize of w
    let s ← store.Data.words d
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
    let s2 ← pick.spread s m s1 «at»
    let w1 ← Slice.index_usize «from» i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w1
    let at1 ← «at» + n.count
    let bytes1 := deref_mut_back s2
    ok (cont (iter1, bytes1, at1))

/-- [seed_engine::pick::lanes]: loop 1:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.lanes_loop1
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (of : Slice store.Data) («from» : Slice program.Wire) (m : Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1, at1) => pick.lanes_loop1.body plan of «from» m iter1
      bytes1 at1)
    (iter, bytes, «at»)

/-- [seed_engine::pick::lanes]: loop body 3:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.lanes_loop2_loop0.body
  (total : Std.Usize) (source : Slice Std.U8) (these : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (run1 : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some l =>
    let i ← Slice.index_usize these l
    let i1 ← lift (UScalar.cast .Usize i)
    let total1 ←
      if i1 < total
      then do
           let i2 ← Slice.index_usize these l
           ok (UScalar.cast .Usize i2)
      else ok total
    let i2 ← Slice.index_usize source total1
    let a ← Array.update run1 l i2
    ok (cont (iter1, a))

/-- [seed_engine::pick::lanes]: loop 3:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.lanes_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (total : Std.Usize)
  (source : Slice Std.U8) (run1 : Array Std.U8 64#usize)
  (these : Slice Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, run2) => pick.lanes_loop2_loop0.body total source these iter1
      run2)
    (iter, run1)

/-- [seed_engine::pick::lanes]: loop body 4:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.lanes_loop2_loop1.body
  (run1 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k1 =>
    let s ← lift (Array.to_slice run1)
    let i ← lanes.word s k1
    let i1 ← pick.turn i
    let a ← Array.update v k1 i1
    ok (cont (iter1, a))

/-- [seed_engine::pick::lanes]: loop 4:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.lanes_loop2_loop1
  (iter : core.ops.range.Range Std.Usize) (run1 : Array Std.U8 64#usize)
  (v : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, v1) => pick.lanes_loop2_loop1.body run1 iter1 v1)
    (iter, v)

/-- [seed_engine::pick::lanes]: loop body 5:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.lanes_loop2_loop2.body
  (words : Std.Usize) (v : Array Std.U64 8#usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize v c
    let i1 ← c * words
    let i2 ← i1 + w
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i2
    let out1 := index_mut_back i
    ok (cont (iter1, out1))

/-- [seed_engine::pick::lanes]: loop 5:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.lanes_loop2_loop2
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize)
  (out : alloc.vec.Vec Std.U64) (v : Array Std.U64 8#usize) (w : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => pick.lanes_loop2_loop2.body words v w iter1 out1)
    (iter, out)

/-- [seed_engine::pick::lanes]: loop body 2:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pick.lanes_loop2.body
  («by» : Slice Std.U32) (m : Std.Usize) (total : Std.Usize)
  (words : Std.Usize) (source : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (run1 : Array Std.U8 64#usize) (v : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (Array Std.U8 64#usize) × (Array Std.U64 8#usize))
    ((alloc.vec.Vec Std.U64) × (Array Std.U8 64#usize) × (Array Std.U64
    8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, run1, v))
  | some w =>
    let i ← 64#usize * w
    let i1 := Slice.len «by»
    let i2 ← w + 1#usize
    let i3 ← 64#usize * i2
    let i4 ←
      if i1 < i3
      then ok (Slice.len «by»)
      else do
           let i5 ← w + 1#usize
           64#usize * i5
    let these ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) «by» { start := i, «end» := i4 }
    let run2 := Array.repeat 64#usize 0#u8
    let i5 := Slice.len these
    let run3 ←
      pick.lanes_loop2_loop0 { start := 0#usize, «end» := i5 } total source
        run2 these
    let v1 ←
      pick.lanes_loop2_loop1 { start := 0#usize, «end» := 8#usize } run3 v
    let v2 ← pick.turn_bytes v1
    let out1 ←
      pick.lanes_loop2_loop2 { start := 0#usize, «end» := m } words out v2 w
    ok (cont (iter1, out1, run3, v2))

/-- [seed_engine::pick::lanes]: loop 2:
    Source: 'seed-engine/src/pick.rs' -/
@[rust_loop]
def _root_.seed_engine.pick.lanes_loop2
  (iter : core.ops.range.Range Std.Usize) («by» : Slice Std.U32)
  (m : Std.Usize) (total : Std.Usize) (words : Std.Usize)
  (source : Slice Std.U8) (out : alloc.vec.Vec Std.U64)
  (run1 : Array Std.U8 64#usize) (v : Array Std.U64 8#usize) :
  Result ((alloc.vec.Vec Std.U64) × (Array Std.U8 64#usize) × (Array Std.U64
    8#usize))
  := do
  loop
    (fun (iter1, out1, run2, v1) => pick.lanes_loop2.body «by» m total words
      source iter1 out1 run2 v1)
    (iter, out, run1, v)

/-- [seed_engine::pick::lanes]:
    Source: 'seed-engine/src/pick.rs' -/
def _root_.seed_engine.pick.lanes
  (plan : program.Plan) (of : Slice store.Data) («from» : Slice program.Wire)
  («by» : Slice Std.U32) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len «from»
  let (plan1, total) ←
    pick.lanes_loop0 { start := 0#usize, «end» := i } plan «from» 0#usize
  let i1 ← total + 64#usize
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 := Slice.len «by»
  let words ← core.num.Usize.div_ceil i2 64#usize
  let i3 := Slice.len «from»
  let bytes1 ←
    pick.lanes_loop1 { start := 0#usize, «end» := i3 } plan1 of «from» m bytes
      0#usize
  let i4 ← total + 1#usize
  let source ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      bytes1 { «end» := i4 }
  let i5 ← m * words
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i5
  let run1 := Array.repeat 64#usize 0#u8
  let v := Array.repeat 8#usize 0#u64
  let (out1, run2, v1) ←
    pick.lanes_loop2 { start := 0#usize, «end» := words } «by» m total words
      source out run1 v
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) run2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) v1
  ok out1

end seed_engine
