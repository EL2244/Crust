-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineCheck.Types
import Rust.SeedEngineCheck.Funs.CheckRing
import Rust.SeedEngineCheck.Funs.ProgramSpread
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::bits::words]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.words
  (v : Slice Std.U64) («from» : Std.Usize) (w : Std.Usize) (group : Std.Usize)
  :
  Result k.K
  := do
  let i ← 4#usize * group
  let i1 ← i + 4#usize
  if i1 <= w
  then
    let a := k.K.ZERO
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i2 ← 4#usize * group
    let i3 ← «from» + i2
    let i4 ← 4#usize * group
    let i5 ← «from» + i4
    let i6 ← i5 + 4#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := i3, «end» := i6 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let a1 := to_slice_mut_back s2
    ok a1
  else
    let a := k.K.ZERO
    let i2 ← 4#usize * group
    let i3 ← w - i2
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a
        { «end» := i3 }
    let i4 ← 4#usize * group
    let i5 ← «from» + i4
    let i6 ← «from» + w
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start := i5, «end» := i6 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let a1 := index_mut_back s2
    ok a1

/-- [seed_engine::check::bits::planes]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.planes_loop.body
  {M : Std.Usize} (group : Std.Usize) (v : Slice Std.U64) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array k.K M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K M)) (Array
    k.K M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * w
    let k1 ← check.bits.words v i w group
    let a ← Array.update out c k1
    ok (cont (iter1, a))

/-- [seed_engine::check::bits::planes]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.planes_loop
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (group : Std.Usize)
  (v : Slice Std.U64) (out : Array k.K M) (w : Std.Usize) :
  Result (Array k.K M)
  := do
  loop
    (fun (iter1, out1) => check.bits.planes_loop.body group v w iter1 out1)
    (iter, out)

/-- [seed_engine::check::bits::planes]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.planes
  (M : Std.Usize) (store1 : store.Store) (wire1 : program.Wire)
  (group : Std.Usize) :
  Result (Array k.K M)
  := do
  let d ← store.Store.point store1 wire1
  let v ← store.Data.words d
  let out := Array.repeat M k.K.ZERO
  let i := Slice.len v
  let w ← i / M
  check.bits.planes_loop { start := 0#usize, «end» := M } group v out w

/-- [seed_engine::check::bits::and]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.and (a : k.K) (b : k.K) : Result k.K := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize b 0#usize
  let i2 ← lift (i &&& i1)
  let i3 ← Array.index_usize a 1#usize
  let i4 ← Array.index_usize b 1#usize
  let i5 ← lift (i3 &&& i4)
  let i6 ← Array.index_usize a 2#usize
  let i7 ← Array.index_usize b 2#usize
  let i8 ← lift (i6 &&& i7)
  let i9 ← Array.index_usize a 3#usize
  let i10 ← Array.index_usize b 3#usize
  let i11 ← lift (i9 &&& i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [seed_engine::check::bits::product]: loop body 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.product_loop0_loop0.body
  {M : Std.Usize} (x : Array k.K M) (y : Array k.K M) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : Array k.K 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 15#usize))
    (Array k.K 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some b =>
    let i ← a + b
    let k1 ← Array.index_usize p i
    let k2 ← Array.index_usize x a
    let k3 ← Array.index_usize y b
    let k4 ← check.bits.and k2 k3
    let k5 ← k.K.plus k1 k4
    let i1 ← a + b
    let a1 ← Array.update p i1 k5
    ok (cont (iter1, a1))

/-- [seed_engine::check::bits::product]: loop 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.product_loop0_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (x : Array k.K M)
  (y : Array k.K M) (p : Array k.K 15#usize) (a : Std.Usize) :
  Result (Array k.K 15#usize)
  := do
  loop
    (fun (iter1, p1) => check.bits.product_loop0_loop0.body x y a iter1 p1)
    (iter, p)

/-- [seed_engine::check::bits::product]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.product_loop0.body
  {M : Std.Usize} (x : Array k.K M) (y : Array k.K M)
  (iter : core.ops.range.Range Std.Usize) (p : Array k.K 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 15#usize))
    (Array k.K 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some a =>
    let p1 ←
      check.bits.product_loop0_loop0 { start := 0#usize, «end» := M } x y p a
    ok (cont (iter1, p1))

/-- [seed_engine::check::bits::product]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.product_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (x : Array k.K M)
  (y : Array k.K M) (p : Array k.K 15#usize) :
  Result (Array k.K 15#usize)
  := do
  loop
    (fun (iter1, p1) => check.bits.product_loop0.body x y iter1 p1)
    (iter, p)

/-- [seed_engine::check::bits::product]: loop body 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.product_loop1.body
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : Array k.K 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 15#usize))
    (Array k.K 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← 2#usize * M
    let i2 ← i1 - 2#usize
    let k1 ← i2 - i
    let i3 ← k1 - M
    let k2 ← Array.index_usize p i3
    let k3 ← Array.index_usize p k1
    let k4 ← k.K.plus k2 k3
    let i4 ← k1 - M
    let p1 ← Array.update p i4 k4
    let i5 ← k1 - M
    let i6 ← i5 + 1#usize
    let k5 ← Array.index_usize p1 i6
    let k6 ← Array.index_usize p1 k1
    let k7 ← k.K.plus k5 k6
    let i7 ← k1 - M
    let i8 ← i7 + 1#usize
    let (_, index_mut_back) ← Array.index_mut_usize p1 i8
    if M = 8#usize
    then
      let i9 ← k1 - 5#usize
      let p2 := index_mut_back k7
      let k8 ← Array.index_usize p2 i9
      let k9 ← Array.index_usize p2 k1
      let k10 ← k.K.plus k8 k9
      let i10 ← k1 - 5#usize
      let p3 ← Array.update p2 i10 k10
      let i11 ← k1 - 4#usize
      let k11 ← Array.index_usize p3 i11
      let k12 ← Array.index_usize p3 k1
      let k13 ← k.K.plus k11 k12
      let i12 ← k1 - 4#usize
      let a ← Array.update p3 i12 k13
      ok (cont (iter1, a))
    else let a := index_mut_back k7
         ok (cont (iter1, a))

/-- [seed_engine::check::bits::product]: loop 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.product_loop1
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : Array k.K 15#usize) :
  Result (Array k.K 15#usize)
  := do
  loop
    (fun (iter1, p1) => check.bits.product_loop1.body M iter1 p1)
    (iter, p)

/-- [seed_engine::check::bits::product]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.product
  {M : Std.Usize} (x : Array k.K M) (y : Array k.K M) :
  Result (Array k.K M)
  := do
  let p := Array.repeat 15#usize k.K.ZERO
  let p1 ← check.bits.product_loop0 { start := 0#usize, «end» := M } x y p
  let i ← M - 1#usize
  let p2 ← check.bits.product_loop1 M { start := 0#usize, «end» := i } p1
  let out := Array.repeat M k.K.ZERO
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) p2 { «end» := M }
  let s2 ← core.slice.Slice.copy_from_slice k.K.Insts.CoreMarkerCopy s s1
  ok (to_slice_mut_back s2)

/-- [seed_engine::check::bits::powers]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.powers
  (M : Std.Usize) (plan : program.Plan) : Result (Array k.K M) := do
  let out := Array.repeat M k.K.ZERO
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ← keys.Terms.small plan.terms
  let a ← k.K.powers s1
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a { «end» := M }
  let s3 ← core.slice.Slice.copy_from_slice k.K.Insts.CoreMarkerCopy s s2
  ok (to_slice_mut_back s3)

/-- [seed_engine::check::bits::RUN]
    Source: 'seed-engine/src/check/bits.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.check.bits.RUN : Std.Usize := 32#usize

/-- [seed_engine::check::bits::rows]: loop body 3:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop0_loop0.body
  {M : Std.Usize} (p : Array k.K M) (iter : core.ops.range.Range Std.Usize)
  (row : Array k.K M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K M)) (Array
    k.K M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let k1 ← Array.index_usize row c
    let k2 ← Array.index_usize p c
    let k3 ← k.K.plus k1 k2
    let a ← Array.update row c k3
    ok (cont (iter1, a))

/-- [seed_engine::check::bits::rows]: loop 3:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop0_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (row : Array k.K M)
  (p : Array k.K M) :
  Result (Array k.K M)
  := do
  loop
    (fun (iter1, row1) => check.bits.rows_loop0_loop0_loop0_loop0.body p iter1
      row1)
    (iter, row)

/-- [seed_engine::check::bits::rows]: loop body 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop0.body
  {M : Std.Usize} (store1 : store.Store)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) («from» : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (row : Array k.K M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K M)) (Array
    k.K M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some t =>
    let (left, right) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let i1 ← «from» + i
    let a ← check.bits.planes M store1 left i1
    let i2 ← «from» + i
    let a1 ← check.bits.planes M store1 right i2
    let p ← check.bits.product a a1
    let row1 ←
      check.bits.rows_loop0_loop0_loop0_loop0 { start := 0#usize, «end» := M }
        row p
    ok (cont (iter1, row1))

/-- [seed_engine::check::bits::rows]: loop 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (v : alloc.vec.Vec (program.Wire × program.Wire))
  («from» : Std.Usize) (i : Std.Usize) (row : Array k.K M) :
  Result (Array k.K M)
  := do
  loop
    (fun (iter1, row1) => check.bits.rows_loop0_loop0_loop0.body store1 v
      «from» i iter1 row1)
    (iter, row)

/-- [seed_engine::check::bits::rows]: loop body 4:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop1.body
  {M : Std.Usize} (i : Std.Usize) (row : Array k.K M)
  (iter : core.ops.range.Range Std.Usize) (run1 : Array (Array k.K 32#usize) M)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array k.K
    32#usize) M)) (Array (Array k.K 32#usize) M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some c =>
    let k1 ← Array.index_usize row c
    let (a, index_mut_back) ← Array.index_mut_usize run1 c
    let a1 ← Array.update a i k1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [seed_engine::check::bits::rows]: loop 4:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop1
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (run1 : Array (Array k.K 32#usize) M) (i : Std.Usize) (row : Array k.K M) :
  Result (Array (Array k.K 32#usize) M)
  := do
  loop
    (fun (iter1, run2) => check.bits.rows_loop0_loop0_loop1.body i row iter1
      run2)
    (iter, run1)

/-- [seed_engine::check::bits::rows]: loop body 5:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop2.body
  {M : Std.Usize} (p : Array k.K M) (iter : core.ops.range.Range Std.Usize)
  (row : Array k.K M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K M)) (Array
    k.K M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let k1 ← Array.index_usize row c
    let k2 ← Array.index_usize p c
    let k3 ← k.K.plus k1 k2
    let a ← Array.update row c k3
    ok (cont (iter1, a))

/-- [seed_engine::check::bits::rows]: loop 5:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop2
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (row : Array k.K M)
  (p : Array k.K M) :
  Result (Array k.K M)
  := do
  loop
    (fun (iter1, row1) => check.bits.rows_loop0_loop0_loop2.body p iter1 row1)
    (iter, row)

/-- [seed_engine::check::bits::rows]: loop body 7:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop3_loop0.body
  {M : Std.Usize} (p : Array k.K M) (iter : core.ops.range.Range Std.Usize)
  (row : Array k.K M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K M)) (Array
    k.K M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let k1 ← Array.index_usize row c
    let k2 ← Array.index_usize p c
    let k3 ← k.K.plus k1 k2
    let a ← Array.update row c k3
    ok (cont (iter1, a))

/-- [seed_engine::check::bits::rows]: loop 7:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop3_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (row : Array k.K M)
  (p : Array k.K M) :
  Result (Array k.K M)
  := do
  loop
    (fun (iter1, row1) => check.bits.rows_loop0_loop0_loop3_loop0.body p iter1
      row1)
    (iter, row)

/-- [seed_engine::check::bits::rows]: loop body 6:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop3.body
  {M : Std.Usize} (store1 : store.Store)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) («from» : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (row : Array k.K M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K M)) (Array
    k.K M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some t =>
    let (left, right) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let i1 ← «from» + i
    let a ← check.bits.planes M store1 left i1
    let i2 ← «from» + i
    let a1 ← check.bits.planes M store1 right i2
    let p ← check.bits.product a a1
    let row1 ←
      check.bits.rows_loop0_loop0_loop3_loop0 { start := 0#usize, «end» := M }
        row p
    ok (cont (iter1, row1))

/-- [seed_engine::check::bits::rows]: loop 6:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop3
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (v : alloc.vec.Vec (program.Wire × program.Wire))
  («from» : Std.Usize) (i : Std.Usize) (row : Array k.K M) :
  Result (Array k.K M)
  := do
  loop
    (fun (iter1, row1) => check.bits.rows_loop0_loop0_loop3.body store1 v
      «from» i iter1 row1)
    (iter, row)

/-- [seed_engine::check::bits::rows]: loop body 8:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop4.body
  {M : Std.Usize} (i : Std.Usize) (row : Array k.K M)
  (iter : core.ops.range.Range Std.Usize) (run1 : Array (Array k.K 32#usize) M)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array k.K
    32#usize) M)) (Array (Array k.K 32#usize) M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run1)
  | some c =>
    let k1 ← Array.index_usize row c
    let (a, index_mut_back) ← Array.index_mut_usize run1 c
    let a1 ← Array.update a i k1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [seed_engine::check::bits::rows]: loop 8:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop0_loop0_loop4
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (run1 : Array (Array k.K 32#usize) M) (i : Std.Usize) (row : Array k.K M) :
  Result (Array (Array k.K 32#usize) M)
  := do
  loop
    (fun (iter1, run2) => check.bits.rows_loop0_loop0_loop4.body i row iter1
      run2)
    (iter, run1)

/-- [seed_engine::check::bits::rows]: loop body 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop0_loop0.body
  {M : Std.Usize} (store1 : store.Store) (o : Option program.Public)
  (products : Bool) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (f : program.Form)
  (o1 : Option program.Wire) (run1 : Array (Array k.K 32#usize) M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Form ×
    (Option program.Wire) × (Array (Array k.K 32#usize) M)) (program.Form ×
    (Option program.Wire) × (Array (Array k.K 32#usize) M)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (f, o1, run1))
  | some i =>
    let row := Array.repeat M k.K.ZERO
    let (o3, row1) ←
      match f.linear with
      | none => ok (none, row)
      | some a =>
        do
        let i1 ← «from» + i
        let row2 ← check.bits.planes M store1 a i1
        ok (f.linear, row2)
    match o1 with
    | none =>
      let row2 ←
        match o with
        | none => ok row1
        | some a =>
          do
          let d ← store.Store.public store1 a
          let v ← store.Data.words d
          let k1 ← Array.index_usize row1 0#usize
          let i1 := Slice.len v
          let i2 ← «from» + i
          let k2 ← check.bits.words v 0#usize i1 i2
          let k3 ← k.K.plus k1 k2
          Array.update row1 0#usize k3
      let i1 ←
        if products
        then ok (alloc.vec.Vec.len f.products)
        else ok 0#usize
      let row3 ←
        check.bits.rows_loop0_loop0_loop0 { start := 0#usize, «end» := i1 }
          store1 f.products «from» i row2
      let run2 ←
        check.bits.rows_loop0_loop0_loop1 { start := 0#usize, «end» := M } run1
          i row3
      ok (cont (iter1, { f with linear := o3 }, none, run2))
    | some a =>
      let i1 ← «from» + i
      let p ← check.bits.planes M store1 a i1
      let row2 ←
        check.bits.rows_loop0_loop0_loop2 { start := 0#usize, «end» := M } row1
          p
      let row3 ←
        match o with
        | none => ok row2
        | some a1 =>
          do
          let d ← store.Store.public store1 a1
          let v ← store.Data.words d
          let k1 ← Array.index_usize row2 0#usize
          let i2 := Slice.len v
          let i3 ← «from» + i
          let k2 ← check.bits.words v 0#usize i2 i3
          let k3 ← k.K.plus k1 k2
          Array.update row2 0#usize k3
      let i2 ←
        if products
        then ok (alloc.vec.Vec.len f.products)
        else ok 0#usize
      let row4 ←
        check.bits.rows_loop0_loop0_loop3 { start := 0#usize, «end» := i2 }
          store1 f.products «from» i row3
      let run2 ←
        check.bits.rows_loop0_loop0_loop4 { start := 0#usize, «end» := M } run1
          i row4
      ok (cont (iter1, { f with linear := o3 }, o1, run2))

/-- [seed_engine::check::bits::rows]: loop 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop0_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (f : program.Form) (o : Option program.Wire)
  (o1 : Option program.Public) (products : Bool)
  (run1 : Array (Array k.K 32#usize) M) («from» : Std.Usize) :
  Result (program.Form × (Option program.Wire) × (Array (Array k.K 32#usize)
    M))
  := do
  loop
    (fun (iter1, f1, o2, run2) => check.bits.rows_loop0_loop0.body store1 o1
      products «from» iter1 f1 o2 run2)
    (iter, f, o, run1)

/-- [seed_engine::check::bits::rows]: loop body 9:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop0_loop1.body
  {M : Std.Usize} (weights : Slice k.K) (run1 : Array (Array k.K 32#usize) M)
  («from» : Std.Usize) (here : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Array k.Wide M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.Wide M))
    (Array k.Wide M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let (w, index_mut_back) ← Array.index_mut_usize sums c
    let i ← «from» + here
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        k.K) weights { start := «from», «end» := i }
    let a ← Array.index_usize run1 c
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) a { «end» := here }
    let w1 ← k.Wide.add_dot w s s1
    let a1 := index_mut_back w1
    ok (cont (iter1, a1))

/-- [seed_engine::check::bits::rows]: loop 9:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop0_loop1
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (weights : Slice k.K)
  (sums : Array k.Wide M) (run1 : Array (Array k.K 32#usize) M)
  («from» : Std.Usize) (here : Std.Usize) :
  Result (Array k.Wide M)
  := do
  loop
    (fun (iter1, sums1) => check.bits.rows_loop0_loop1.body weights run1 «from»
      here iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::bits::rows]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop0.body
  {M : Std.Usize} (store1 : store.Store) (o : Option program.Public)
  (weights : Slice k.K) (products : Bool) (groups : Std.Usize)
  (f : program.Form) (o1 : Option program.Wire) (sums : Array k.Wide M)
  (run1 : Array (Array k.K 32#usize) M) («from» : Std.Usize) :
  Result (ControlFlow (program.Form × (Option program.Wire) × (Array k.Wide M)
    × (Array (Array k.K 32#usize) M) × Std.Usize) ((Array k.Wide M) × (Array
    (Array k.K 32#usize) M)))
  := do
  if «from» < groups
  then
    let i ← groups - «from»
    let here ←
      if i < check.bits.RUN
      then groups - «from»
      else ok check.bits.RUN
    let (f1, o2, run2) ←
      check.bits.rows_loop0_loop0 { start := 0#usize, «end» := here } store1 f
        o1 o products run1 «from»
    let sums1 ←
      check.bits.rows_loop0_loop1 { start := 0#usize, «end» := M } weights sums
        run2 «from» here
    let from1 ← «from» + here
    ok (cont (f1, o2, sums1, run2, from1))
  else ok (done (sums, run1))

/-- [seed_engine::check::bits::rows]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop0
  {M : Std.Usize} (store1 : store.Store) (f : program.Form)
  (o : Option program.Wire) (o1 : Option program.Public) (weights : Slice k.K)
  (products : Bool) (groups : Std.Usize) (sums : Array k.Wide M)
  (run1 : Array (Array k.K 32#usize) M) («from» : Std.Usize) :
  Result ((Array k.Wide M) × (Array (Array k.K 32#usize) M))
  := do
  loop
    (fun (f1, o2, sums1, run2, from1) => check.bits.rows_loop0.body store1 o1
      weights products groups f1 o2 sums1 run2 from1)
    (f, o, sums, run1, «from»)

/-- [seed_engine::check::bits::rows]: loop body 10:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.rows_loop1.body
  {M : Std.Usize} (sums : Array k.Wide M)
  (iter : core.ops.range.Range Std.Usize) (reduced : Array k.K M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K M)) (Array
    k.K M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reduced)
  | some c =>
    let w ← Array.index_usize sums c
    let k1 ← k.Wide.reduce w
    let a ← Array.update reduced c k1
    ok (cont (iter1, a))

/-- [seed_engine::check::bits::rows]: loop 10:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.rows_loop1
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Array k.Wide M) (reduced : Array k.K M) :
  Result (Array k.K M)
  := do
  loop
    (fun (iter1, reduced1) => check.bits.rows_loop1.body sums iter1 reduced1)
    (iter, reduced)

/-- [seed_engine::check::bits::rows]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.rows
  (M : Std.Usize) (plan : program.Plan) (store1 : store.Store)
  (line : program.Line) (weights : Slice k.K) (products : Bool) :
  Result k.K
  := do
  let groups ← core.num.Usize.div_ceil line.count 256#usize
  let w ← k.Wide.Insts.CoreDefaultDefault.default
  let sums := Array.repeat M w
  let a := Array.repeat 32#usize k.K.ZERO
  let run1 := Array.repeat M a
  let (sums1, run2) ←
    check.bits.rows_loop0 store1 line.form line.wire line.public weights
      products groups sums run1 0#usize
  let reduced := Array.repeat M k.K.ZERO
  let reduced1 ←
    check.bits.rows_loop1 { start := 0#usize, «end» := M } sums1 reduced
  let a1 ← check.bits.powers M plan
  let s ← lift (Array.to_slice a1)
  let s1 ← lift (Array.to_slice reduced1)
  let out ← k.K.dot s s1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.Wide.Insts.ZeroizeDefaultIsZeroes) sums1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes)) run2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) reduced1
  ok out

/-- [seed_engine::check::bits::column]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.column_loop.body
  (M : Std.Usize) (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : Slice k.K) (x : Slice k.K)
  (y : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K) × (Slice
    k.K) × (Slice k.K)) ((Slice k.K) × (Slice k.K) × (Slice k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, x, y))
  | some m =>
    let i2 ← m * i
    let i3 ← i2 + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) v
        i3
    let i4 ← M * m
    let i5 ← m + 1#usize
    let i6 ← M * i5
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice k.K) w
        { start := i4, «end» := i6 }
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) v1
        e.weight
    let s1 ← core.slice.Slice.fill k.K.Insts.CoreCloneClone s k1
    let i7 ← M * m
    let i8 ← m + 1#usize
    let i9 ← M * i8
    let (s2, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice k.K) x
        { start := i7, «end» := i9 }
    let a ← check.bits.planes M store1 e.left e.group
    let s3 ← lift (Array.to_slice a)
    let s4 ← core.slice.Slice.copy_from_slice k.K.Insts.CoreMarkerCopy s2 s3
    let i10 ← M * m
    let i11 ← m + 1#usize
    let i12 ← M * i11
    let (s5, index_mut_back2) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice k.K) y
        { start := i10, «end» := i12 }
    let a1 ← check.bits.planes M store1 e.right e.group
    let s6 ← lift (Array.to_slice a1)
    let s7 ← core.slice.Slice.copy_from_slice k.K.Insts.CoreMarkerCopy s5 s6
    let y1 := index_mut_back2 s7
    let x1 := index_mut_back1 s4
    let w1 := index_mut_back s1
    ok (cont (iter1, w1, x1, y1))

/-- [seed_engine::check::bits::column]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.column_loop
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (i1 : Std.Usize) (w : Slice k.K)
  (x : Slice k.K) (y : Slice k.K) :
  Result ((Slice k.K) × (Slice k.K) × (Slice k.K))
  := do
  loop
    (fun (iter1, w1, x1, y1) => check.bits.column_loop.body M store1 v v1 i i1
      iter1 w1 x1 y1)
    (iter, w, x, y)

/-- [seed_engine::check::bits::column]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.column
  (M : Std.Usize) (store1 : store.Store) (g : check.Groups k.K) (i : Std.Usize)
  (factors : Slice k.K) (w : Slice k.K) (x : Slice k.K) (y : Slice k.K) :
  Result ((Slice k.K) × (Slice k.K) × (Slice k.K))
  := do
  let here ←
    if i < g.size
    then
      do
      let i1 := alloc.vec.Vec.len g.entries
      let i2 ← i1 - i
      core.num.Usize.div_ceil i2 g.size
    else ok 0#usize
  let (w1, x1, y1) ←
    check.bits.column_loop M { start := 0#usize, «end» := here } store1
      g.entries g.weights g.size i w x y
  let i1 ← M * here
  let i2 ← 8#usize * M
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice k.K) w1
      { start := i1, «end» := i2 }
  let s1 ← core.slice.Slice.fill k.K.Insts.CoreCloneClone s k.K.ZERO
  let i3 ← M * here
  let i4 ← 8#usize * M
  let (s2, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice k.K) x1
      { start := i3, «end» := i4 }
  let s3 ← core.slice.Slice.fill k.K.Insts.CoreCloneClone s2 k.K.ZERO
  let i5 ← M * here
  let i6 ← 8#usize * M
  let (s4, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice k.K) y1
      { start := i5, «end» := i6 }
  let s5 ← core.slice.Slice.fill k.K.Insts.CoreCloneClone s4 k.K.ZERO
  let w2 := index_mut_back s1
  let i7 ← 8#usize * M
  let (s6, index_mut_back3) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K) w2 { «end» := i7 }
  let i8 ← 8#usize * M
  let s7 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      k.K) factors { «end» := i8 }
  let s8 ← k.times_each s6 s7
  let w3 := index_mut_back3 s8
  let x2 := index_mut_back1 s3
  let y2 := index_mut_back2 s5
  ok (w3, x2, y2)

/-- [seed_engine::check::bits::block]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.block
  (M : Std.Usize) (v : Slice k.K) (m : Std.Usize) : Result (Array k.K M) := do
  let out := Array.repeat M k.K.ZERO
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← M * m
  let i1 ← m + 1#usize
  let i2 ← M * i1
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      k.K) v { start := i, «end» := i2 }
  let s2 ← core.slice.Slice.copy_from_slice k.K.Insts.CoreMarkerCopy s s1
  ok (to_slice_mut_back s2)

/-- [seed_engine::check::bits::SIDE]
    Source: 'seed-engine/src/check/bits.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.check.bits.SIDE : Std.Usize := 32#usize

/-- [seed_engine::check::bits::cross]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.cross_loop0.body
  {M : Std.Usize} (z : Array k.K M) (iter : core.ops.range.Range Std.Usize)
  (factors : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize))
    (Array k.K 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some j =>
    let i ← j % M
    let k1 ← Array.index_usize z i
    let a ← Array.update factors j k1
    ok (cont (iter1, a))

/-- [seed_engine::check::bits::cross]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.cross_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (z : Array k.K M)
  (factors : Array k.K 64#usize) :
  Result (Array k.K 64#usize)
  := do
  loop
    (fun (iter1, factors1) => check.bits.cross_loop0.body z iter1 factors1)
    (iter, factors)

/-- [seed_engine::check::bits::cross]: loop body 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.cross_loop1_loop0.body
  (M : Std.Usize) (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (factors : Array k.K 64#usize)
  (run1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Array k.K 256#usize) (x : Array k.K 256#usize) (y : Array k.K 256#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 256#usize)
    × (Array k.K 256#usize) × (Array k.K 256#usize)) ((Array k.K 256#usize) ×
    (Array k.K 256#usize) × (Array k.K 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, x, y))
  | some i1 =>
    let i2 ← 8#usize * M
    let «at» ← i2 * i1
    let i3 ← check.bits.SIDE / M
    let i4 ← i3 * run1
    let i5 ← i4 + i1
    let s ← lift (Array.to_slice factors)
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)) w
        { start := «at» }
    let (s2, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)) x
        { start := «at» }
    let (s3, index_mut_back2) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)) y
        { start := «at» }
    let (s4, s5, s6) ←
      check.bits.column M store1 { entries := v, weights := v1, size := i } i5
        s s1 s2 s3
    let y1 := index_mut_back2 s6
    let x1 := index_mut_back1 s5
    let w1 := index_mut_back s4
    ok (cont (iter1, w1, x1, y1))

/-- [seed_engine::check::bits::cross]: loop 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.cross_loop1_loop0
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (factors : Array k.K 64#usize)
  (w : Array k.K 256#usize) (x : Array k.K 256#usize) (y : Array k.K 256#usize)
  (run1 : Std.Usize) :
  Result ((Array k.K 256#usize) × (Array k.K 256#usize) × (Array k.K
    256#usize))
  := do
  loop
    (fun (iter1, w1, x1, y1) => check.bits.cross_loop1_loop0.body M store1 v v1
      i factors run1 iter1 w1 x1 y1)
    (iter, w, x, y)

/-- [seed_engine::check::bits::cross]: loop body 4:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.cross_loop1_loop1_loop0.body
  (M : Std.Usize) (w : Array k.K 256#usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (left : Array k.K 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 32#usize))
    (Array k.K 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some i =>
    let i1 ← M * i
    let i2 ← i + 1#usize
    let i3 ← M * i2
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice k.K)) left
        { start := i1, «end» := i3 }
    let s1 ← lift (Array.to_slice w)
    let i4 ← 8#usize * i
    let i5 ← i4 + m
    let a ← check.bits.block M s1 i5
    let s2 ← lift (Array.to_slice a)
    let s3 ← core.slice.Slice.copy_from_slice k.K.Insts.CoreMarkerCopy s s2
    let left1 := index_mut_back s3
    ok (cont (iter1, left1))

/-- [seed_engine::check::bits::cross]: loop 4:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.cross_loop1_loop1_loop0
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Array k.K 256#usize) (left : Array k.K 32#usize) (m : Std.Usize) :
  Result (Array k.K 32#usize)
  := do
  loop
    (fun (iter1, left1) => check.bits.cross_loop1_loop1_loop0.body M w m iter1
      left1)
    (iter, left)

/-- [seed_engine::check::bits::cross]: loop body 6:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.cross_loop1_loop1_loop1_loop0.body
  (M : Std.Usize) (x : Array k.K 256#usize) (y : Array k.K 256#usize)
  (m : Std.Usize) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : Array k.K 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 32#usize))
    (Array k.K 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← M * i
    let i2 ← i + 1#usize
    let i3 ← M * i2
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice k.K)) p
        { start := i1, «end» := i3 }
    let s1 ← lift (Array.to_slice x)
    let i4 ← 8#usize * i
    let i5 ← i4 + m
    let a ← check.bits.block M s1 i5
    let s2 ← lift (Array.to_slice y)
    let i6 ← 8#usize * i
    let i7 ← i6 + n
    let a1 ← check.bits.block M s2 i7
    let a2 ← check.bits.product a a1
    let s3 ← lift (Array.to_slice a2)
    let s4 ← core.slice.Slice.copy_from_slice k.K.Insts.CoreMarkerCopy s s3
    let p1 := index_mut_back s4
    ok (cont (iter1, p1))

/-- [seed_engine::check::bits::cross]: loop 6:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.cross_loop1_loop1_loop1_loop0
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array k.K 256#usize) (y : Array k.K 256#usize) (p : Array k.K 32#usize)
  (m : Std.Usize) (n : Std.Usize) :
  Result (Array k.K 32#usize)
  := do
  loop
    (fun (iter1, p1) => check.bits.cross_loop1_loop1_loop1_loop0.body M x y m n
      iter1 p1)
    (iter, p)

/-- [seed_engine::check::bits::cross]: loop body 5:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.cross_loop1_loop1_loop1.body
  (M : Std.Usize) (x : Array k.K 256#usize) (y : Array k.K 256#usize)
  (left : Array k.K 32#usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Array k.Wide 64#usize)
  (p : Array k.K 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.Wide
    64#usize) × (Array k.K 32#usize)) ((Array k.Wide 64#usize) × (Array k.K
    32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, p))
  | some n =>
    let i ← check.bits.SIDE / M
    let p1 ←
      check.bits.cross_loop1_loop1_loop1_loop0 M
        { start := 0#usize, «end» := i } x y p m n
    let i1 ← 8#usize * m
    let i2 ← i1 + n
    let (w, index_mut_back) ← Array.index_mut_usize sums i2
    let s ← lift (Array.to_slice left)
    let s1 ← lift (Array.to_slice p1)
    let w1 ← k.Wide.add_dot w s s1
    let a := index_mut_back w1
    ok (cont (iter1, a, p1))

/-- [seed_engine::check::bits::cross]: loop 5:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.cross_loop1_loop1_loop1
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array k.Wide 64#usize) (x : Array k.K 256#usize)
  (y : Array k.K 256#usize) (left : Array k.K 32#usize)
  (p : Array k.K 32#usize) (m : Std.Usize) :
  Result ((Array k.Wide 64#usize) × (Array k.K 32#usize))
  := do
  loop
    (fun (iter1, sums1, p1) => check.bits.cross_loop1_loop1_loop1.body M x y
      left m iter1 sums1 p1)
    (iter, sums, p)

/-- [seed_engine::check::bits::cross]: loop body 3:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.cross_loop1_loop1.body
  (M : Std.Usize) (w : Array k.K 256#usize) (x : Array k.K 256#usize)
  (y : Array k.K 256#usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array k.Wide 64#usize) (left : Array k.K 32#usize)
  (p : Array k.K 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.Wide
    64#usize) × (Array k.K 32#usize) × (Array k.K 32#usize)) ((Array k.Wide
    64#usize) × (Array k.K 32#usize) × (Array k.K 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, left, p))
  | some m =>
    let i ← check.bits.SIDE / M
    let left1 ←
      check.bits.cross_loop1_loop1_loop0 M { start := 0#usize, «end» := i } w
        left m
    let (sums1, p1) ←
      check.bits.cross_loop1_loop1_loop1 M
        { start := 0#usize, «end» := 8#usize } sums x y left1 p m
    ok (cont (iter1, sums1, left1, p1))

/-- [seed_engine::check::bits::cross]: loop 3:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.cross_loop1_loop1
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array k.Wide 64#usize) (w : Array k.K 256#usize)
  (x : Array k.K 256#usize) (y : Array k.K 256#usize)
  (left : Array k.K 32#usize) (p : Array k.K 32#usize) :
  Result ((Array k.Wide 64#usize) × (Array k.K 32#usize) × (Array k.K
    32#usize))
  := do
  loop
    (fun (iter1, sums1, left1, p1) => check.bits.cross_loop1_loop1.body M w x y
      iter1 sums1 left1 p1)
    (iter, sums, left, p)

/-- [seed_engine::check::bits::cross]: loop body 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.cross_loop1.body
  (M : Std.Usize) (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (factors : Array k.K 64#usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Array k.Wide 64#usize)
  (w : Array k.K 256#usize) (x : Array k.K 256#usize) (y : Array k.K 256#usize)
  (left : Array k.K 32#usize) (p : Array k.K 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.Wide
    64#usize) × (Array k.K 256#usize) × (Array k.K 256#usize) × (Array k.K
    256#usize) × (Array k.K 32#usize) × (Array k.K 32#usize)) ((Array k.Wide
    64#usize) × (Array k.K 256#usize) × (Array k.K 256#usize) × (Array k.K
    32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, x, y, p))
  | some run1 =>
    let i1 ← check.bits.SIDE / M
    let (w1, x1, y1) ←
      check.bits.cross_loop1_loop0 M { start := 0#usize, «end» := i1 } store1 v
        v1 i factors w x y run1
    let (sums1, left1, p1) ←
      check.bits.cross_loop1_loop1 M { start := 0#usize, «end» := 8#usize }
        sums w1 x1 y1 left p
    ok (cont (iter1, sums1, w1, x1, y1, left1, p1))

/-- [seed_engine::check::bits::cross]: loop 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.cross_loop1
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (factors : Array k.K 64#usize)
  (sums : Array k.Wide 64#usize) (w : Array k.K 256#usize)
  (x : Array k.K 256#usize) (y : Array k.K 256#usize)
  (left : Array k.K 32#usize) (p : Array k.K 32#usize) :
  Result ((Array k.Wide 64#usize) × (Array k.K 256#usize) × (Array k.K
    256#usize) × (Array k.K 32#usize))
  := do
  loop
    (fun (iter1, sums1, w1, x1, y1, left1, p1) => check.bits.cross_loop1.body M
      store1 v v1 i factors iter1 sums1 w1 x1 y1 left1 p1)
    (iter, sums, w, x, y, left, p)

/-- [seed_engine::check::bits::cross]: loop body 7:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.cross_loop2.body
  (sums : Array k.Wide 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let w ← Array.index_usize sums m
    let k1 ← k.Wide.reduce w
    let out1 ← alloc.vec.Vec.push out k1
    ok (cont (iter1, out1))

/-- [seed_engine::check::bits::cross]: loop 7:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.cross_loop2
  (iter : core.ops.range.Range Std.Usize) (sums : Array k.Wide 64#usize)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => check.bits.cross_loop2.body sums iter1 out1)
    (iter, out)

/-- [seed_engine::check::bits::cross]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.cross
  (M : Std.Usize) (plan : program.Plan) (store1 : store.Store)
  (g : check.Groups k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  let z ← check.bits.powers M plan
  let factors := Array.repeat 64#usize k.K.ZERO
  let w ← k.Wide.Insts.CoreDefaultDefault.default
  let sums := Array.repeat 64#usize w
  let i ← 8#usize * M
  let factors1 ←
    check.bits.cross_loop0 { start := 0#usize, «end» := i } z factors
  let w1 := Array.repeat 256#usize k.K.ZERO
  let x := Array.repeat 256#usize k.K.ZERO
  let y := Array.repeat 256#usize k.K.ZERO
  let left := Array.repeat 32#usize k.K.ZERO
  let p := Array.repeat 32#usize k.K.ZERO
  let i1 ← check.bits.SIDE / M
  let i2 ← core.num.Usize.div_ceil g.size i1
  let (sums1, x1, y1, p1) ←
    check.bits.cross_loop1 M { start := 0#usize, «end» := i2 } store1 
      g.entries g.weights g.size factors1 sums w1 x y left p
  let out := alloc.vec.Vec.with_capacity k.K 64#usize
  let out1 ←
    check.bits.cross_loop2 { start := 0#usize, «end» := 64#usize } sums1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.Wide.Insts.ZeroizeDefaultIsZeroes) sums1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) x1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) y1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) p1
  ok out1

/-- [seed_engine::check::bits::swap]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.swap_loop.body
  (J : Std.Usize) (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (a : k.K) (b : k.K) (x : Array Std.U64 4#usize) (y : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K × k.K × (Array
    Std.U64 4#usize) × (Array Std.U64 4#usize)) ((Array Std.U64 4#usize) ×
    (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some w =>
    let i ← Array.index_usize a w
    let i1 ← i >>> J
    let i2 ← Array.index_usize b w
    let i3 ← lift (i1 ^^^ i2)
    let t ← lift (i3 &&& mask)
    let i4 ← Array.index_usize a w
    let i5 ← t <<< J
    let i6 ← lift (i4 ^^^ i5)
    let a1 ← Array.update x w i6
    let i7 ← Array.index_usize b w
    let i8 ← lift (i7 ^^^ t)
    let a2 ← Array.update y w i8
    ok (cont (iter1, a, b, a1, a2))

/-- [seed_engine::check::bits::swap]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.swap_loop
  (J : Std.Usize) (iter : core.ops.range.Range Std.Usize) (a : k.K) (b : k.K)
  (mask : Std.U64) (x : Array Std.U64 4#usize) (y : Array Std.U64 4#usize) :
  Result ((Array Std.U64 4#usize) × (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, a1, b1, x1, y1) => check.bits.swap_loop.body J mask iter1 a1
      b1 x1 y1)
    (iter, a, b, x, y)

/-- [seed_engine::check::bits::swap]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.swap
  (J : Std.Usize) (a : k.K) (b : k.K) : Result (k.K × k.K) := do
  let i ← 1#u64 <<< J
  let i1 ← i + 1#u64
  let mask ← core.num.U64.MAX / i1
  let x := Array.repeat 4#usize 0#u64
  let y := Array.repeat 4#usize 0#u64
  let (x1, y1) ←
    check.bits.swap_loop J { start := 0#usize, «end» := 4#usize } a b mask x y
  ok (x1, y1)

/-- [seed_engine::check::bits::steps]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.steps_loop.body
  (A : Std.Usize) (B : Std.Usize) (v : Array k.K 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize))
    (Array k.K 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some step =>
    let i ← core.hint.black_box step
    let i1 ← i % 16#usize
    let k1 ← Array.index_usize v i1
    let i2 ← i1 + 32#usize
    let k2 ← Array.index_usize v i2
    let p ← check.bits.swap A k1 k2
    let i3 ← i1 + 16#usize
    let k3 ← Array.index_usize v i3
    let i4 ← i1 + 48#usize
    let k4 ← Array.index_usize v i4
    let p1 ← check.bits.swap A k3 k4
    let (a, c) := p
    let (b, d) := p1
    let (k5, k6) ← check.bits.swap B a b
    let i5 ← 4#usize * i1
    let out1 ← Array.update out i5 k5
    let i6 ← 4#usize * i1
    let i7 ← i6 + 1#usize
    let out2 ← Array.update out1 i7 k6
    let (k7, k8) ← check.bits.swap B c d
    let i8 ← 4#usize * i1
    let i9 ← i8 + 2#usize
    let out3 ← Array.update out2 i9 k7
    let i10 ← 4#usize * i1
    let i11 ← i10 + 3#usize
    let a1 ← Array.update out3 i11 k8
    ok (cont (iter1, a1))

/-- [seed_engine::check::bits::steps]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.steps_loop
  (A : Std.Usize) (B : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : Array k.K 64#usize) (out : Array k.K 64#usize) :
  Result (Array k.K 64#usize)
  := do
  loop
    (fun (iter1, out1) => check.bits.steps_loop.body A B v iter1 out1)
    (iter, out)

/-- [seed_engine::check::bits::steps]:
    Source: 'seed-engine/src/check/bits.rs' -/
@[reducible]
def _root_.seed_engine.check.bits.steps
  (A : Std.Usize) (B : Std.Usize) (v : Array k.K 64#usize)
  (out : Array k.K 64#usize) :
  Result (Array k.K 64#usize)
  := do
  check.bits.steps_loop A B { start := 0#usize, «end» := 16#usize } v out

/-- [seed_engine::check::bits::transpose]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.transpose
  (v : Array k.K 64#usize) (out : Array k.K 64#usize) :
  Result ((Array k.K 64#usize) × (Array k.K 64#usize))
  := do
  let out1 ← check.bits.steps 32#usize 16#usize v out
  let v1 ← check.bits.steps 8#usize 4#usize out1 v
  let out2 ← check.bits.steps 2#usize 1#usize v1 out1
  ok (v1, out2)

/-- [seed_engine::check::bits::SPAN]
    Source: 'seed-engine/src/check/bits.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.check.bits.SPAN : Std.Usize := 6#usize

/-- [seed_engine::check::bits::TABLES]
    Source: 'seed-engine/src/check/bits.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.check.bits.TABLES : Result Std.Usize :=
  core.num.Usize.div_ceil 64#usize check.bits.SPAN

/-- [seed_engine::check::bits::{impl core::ops::drop::Drop for seed_engine::check::bits::Sums}::drop]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.Sums.Insts.CoreOpsDropDrop.drop
  (self : check.bits.Sums) : Result check.bits.Sums := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes)) self.rows
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes)) self.turned
  ok { rows := a, turned := a1 }

/-- Trait implementation: [seed_engine::check::bits::{impl core::ops::drop::Drop for seed_engine::check::bits::Sums}]
    Source: 'seed-engine/src/check/bits.rs' -/
@[reducible]
def _root_.seed_engine.check.bits.Sums.Insts.CoreOpsDropDrop : core.ops.drop.Drop check.bits.Sums
  := {
  drop := check.bits.Sums.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]: loop body 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.add_loop0_loop0_loop0.body
  (planes : Array k.K 64#usize) (t : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (tables : Array (Array k.K 64#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array k.K
    64#usize) 11#usize)) (Array (Array k.K 64#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tables)
  | some i =>
    let a ← Array.index_usize tables t
    let k1 ← Array.index_usize a i
    let i1 ← check.bits.SPAN * t
    let i2 ← i1 + j
    let k2 ← Array.index_usize planes i2
    let k3 ← k.K.plus k1 k2
    let i3 ← 1#usize <<< j
    let i4 ← i3 + i
    let (a1, index_mut_back) ← Array.index_mut_usize tables t
    let a2 ← Array.update a1 i4 k3
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]: loop 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.add_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (tables : Array (Array k.K 64#usize) 11#usize) (planes : Array k.K 64#usize)
  (t : Std.Usize) (j : Std.Usize) :
  Result (Array (Array k.K 64#usize) 11#usize)
  := do
  loop
    (fun (iter1, tables1) => check.bits.Sums.add_loop0_loop0_loop0.body planes
      t j iter1 tables1)
    (iter, tables)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]: loop body 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.add_loop0_loop0.body
  (planes : Array k.K 64#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (tables : Array (Array k.K 64#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array k.K
    64#usize) 11#usize)) (Array (Array k.K 64#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tables)
  | some j =>
    let i ← 1#usize <<< j
    let tables1 ←
      check.bits.Sums.add_loop0_loop0_loop0 { start := 0#usize, «end» := i }
        tables planes t j
    ok (cont (iter1, tables1))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]: loop 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (tables : Array (Array k.K 64#usize) 11#usize) (planes : Array k.K 64#usize)
  (t : Std.Usize) :
  Result (Array (Array k.K 64#usize) 11#usize)
  := do
  loop
    (fun (iter1, tables1) => check.bits.Sums.add_loop0_loop0.body planes t
      iter1 tables1)
    (iter, tables)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.add_loop0.body
  (planes : Array k.K 64#usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (tables : Array (Array k.K 64#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array k.K
    64#usize) 11#usize)) (Array (Array k.K 64#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tables)
  | some t =>
    let i ← check.bits.SPAN * t
    let i1 ← count - i
    let i2 ←
      if i1 < check.bits.SPAN
      then do
           let i3 ← check.bits.SPAN * t
           count - i3
      else ok check.bits.SPAN
    let tables1 ←
      check.bits.Sums.add_loop0_loop0 { start := 0#usize, «end» := i2 } tables
        planes t
    ok (cont (iter1, tables1))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.add_loop0
  (iter : core.ops.range.Range Std.Usize)
  (tables : Array (Array k.K 64#usize) 11#usize) (planes : Array k.K 64#usize)
  (count : Std.Usize) :
  Result (Array (Array k.K 64#usize) 11#usize)
  := do
  loop
    (fun (iter1, tables1) => check.bits.Sums.add_loop0.body planes count iter1
      tables1)
    (iter, tables)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]: loop body 4:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.add_loop1_loop0.body
  (tables : Array (Array k.K 64#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : k.K) (pick1 : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K × Std.U64) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let i ← lift (UScalar.cast .Usize pick1)
    let i1 ← 1#usize <<< check.bits.SPAN
    let i2 ← i % i1
    let a ← Array.index_usize tables t
    let k1 ← Array.index_usize a i2
    let sum1 ← k.K.plus sum k1
    let pick2 ← pick1 >>> check.bits.SPAN
    ok (cont (iter1, sum1, pick2))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]: loop 4:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.add_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (tables : Array (Array k.K 64#usize) 11#usize) (sum : k.K) (pick1 : Std.U64)
  :
  Result k.K
  := do
  loop
    (fun (iter1, sum1, pick2) => check.bits.Sums.add_loop1_loop0.body tables
      iter1 sum1 pick2)
    (iter, sum, pick1)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]: loop body 3:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.add_loop1.body
  (tables : Array (Array k.K 64#usize) 11#usize) (picks : Array k.K 64#usize)
  (keep : Std.U64) (used : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : check.bits.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.bits.Sums)
    check.bits.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k1 =>
    let i ← k1 % 4#usize
    let i1 ← k1 / 4#usize
    let a ← Array.index_usize self.rows i
    let k2 ← Array.index_usize a i1
    let a1 := Array.repeat 4#usize keep
    let sum ← check.bits.and k2 a1
    let i2 ← k1 / 4#usize
    let i3 ← k1 % 4#usize
    let k3 ← Array.index_usize picks i2
    let pick1 ← Array.index_usize k3 i3
    let sum1 ←
      check.bits.Sums.add_loop1_loop0 { start := 0#usize, «end» := used }
        tables sum pick1
    let i4 ← k1 % 4#usize
    let i5 ← k1 / 4#usize
    let (a2, index_mut_back) ← Array.index_mut_usize self.rows i4
    let a3 ← Array.update a2 i5 sum1
    let a4 := index_mut_back a3
    ok (cont (iter1, { self with rows := a4 }))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]: loop 3:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.add_loop1
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums)
  (tables : Array (Array k.K 64#usize) 11#usize) (picks : Array k.K 64#usize)
  (keep : Std.U64) (used : Std.Usize) :
  Result check.bits.Sums
  := do
  loop
    (fun (iter1, self1) => check.bits.Sums.add_loop1.body tables picks keep
      used iter1 self1)
    (iter, self)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::add]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.Sums.add
  (M : Std.Usize) (self : check.bits.Sums)
  (tables : Array (Array k.K 64#usize) 11#usize) (picks : Array k.K 64#usize)
  (planes : Array k.K 64#usize) (keep : Std.U64) :
  Result (check.bits.Sums × (Array (Array k.K 64#usize) 11#usize))
  := do
  let count ← 8#usize * M
  let i ← 8#usize * M
  let used ← core.num.Usize.div_ceil i check.bits.SPAN
  let tables1 ←
    check.bits.Sums.add_loop0 { start := 0#usize, «end» := used } tables planes
      count
  let self1 ←
    check.bits.Sums.add_loop1 { start := 0#usize, «end» := 256#usize } self
      tables1 picks keep used
  ok (self1, tables1)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::turn]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.turn_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.bits.Sums)
    check.bits.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some w =>
    let (a, index_mut_back) ← Array.index_mut_usize self.rows w
    let (a1, index_mut_back1) ← Array.index_mut_usize self.turned w
    let (a2, a3) ← check.bits.transpose a a1
    let a4 := index_mut_back1 a3
    let a5 := index_mut_back a2
    ok (cont (iter1, { rows := a5, turned := a4 }))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::turn]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.turn_loop
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums) :
  Result check.bits.Sums
  := do
  loop
    (fun (iter1, self1) => check.bits.Sums.turn_loop.body iter1 self1)
    (iter, self)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::turn]:
    Source: 'seed-engine/src/check/bits.rs' -/
@[reducible]
def _root_.seed_engine.check.bits.Sums.turn
  (self : check.bits.Sums) : Result check.bits.Sums := do
  check.bits.Sums.turn_loop { start := 0#usize, «end» := 4#usize } self

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop body 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop0_loop0.body
  (self : check.bits.Sums) (r : Std.Usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (y : Array k.K 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 6#usize))
    (check.bits.Sums × (Array k.K 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, y))
  | some q =>
    let a ← Array.index_usize self.turned w
    let _ ← Array.index_usize a r
    let a1 ← Array.index_usize self.turned w
    let k1 ← Array.index_usize a1 r
    let i ← Array.index_usize k1 q
    let i1 ← i <<< r
    let k2 ← Array.index_usize y w
    let i2 ← Array.index_usize k2 q
    let i3 ← lift (i2 ^^^ i1)
    let (k3, index_mut_back) ← Array.index_mut_usize y w
    let a2 ← Array.update k3 q i3
    let a3 ← Array.index_usize self.turned w
    let _ ← Array.index_usize a3 r
    let a4 ← Array.index_usize self.turned w
    let k4 ← Array.index_usize a4 r
    let i4 ← Array.index_usize k4 q
    let i5 ← i4 >>> 1#i32
    let i6 ← 63#usize - r
    let i7 ← w + 1#usize
    let y1 := index_mut_back a2
    let (k5, index_mut_back1) ← Array.index_mut_usize y1 i7
    let i8 ← i5 >>> i6
    let a5 ← Array.update k5 q i8
    let a6 := index_mut_back1 a5
    ok (cont (iter1, a6))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums)
  (r : Std.Usize) (y : Array k.K 6#usize) (w : Std.Usize) :
  Result (check.bits.Sums × (Array k.K 6#usize))
  := do
  loop
    (fun (iter1, y1) => check.bits.Sums.shift_loop0_loop0_loop0.body self r w
      iter1 y1)
    (iter, y)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop body 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop0.body
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : check.bits.Sums) (y : Array k.K 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.bits.Sums ×
    (Array k.K 6#usize)) (check.bits.Sums × (Array k.K 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, y))
  | some w =>
    let (self1, y1) ←
      check.bits.Sums.shift_loop0_loop0_loop0
        { start := 0#usize, «end» := 4#usize } self r y w
    ok (cont (iter1, self1, y1))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums)
  (r : Std.Usize) (y : Array k.K 6#usize) :
  Result (check.bits.Sums × (Array k.K 6#usize))
  := do
  loop
    (fun (iter1, self1, y1) => check.bits.Sums.shift_loop0_loop0.body r iter1
      self1 y1)
    (iter, self, y)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop body 3:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop1.body
  (odd : k.K) (y : Array k.K 6#usize) (iter : core.ops.range.Range Std.Usize)
  (moved : Array k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 8#usize))
    (Array k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done moved)
  | some w =>
    let k1 ← Array.index_usize y w
    let k2 ← Array.index_usize y w
    let i ← w - 1#usize
    let k3 ← Array.index_usize y i
    let k4 ← k.K.plus k2 k3
    let k5 ← check.bits.and k4 odd
    let k6 ← k.K.plus k1 k5
    let a ← Array.update moved w k6
    ok (cont (iter1, a))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop 3:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (odd : k.K) (y : Array k.K 6#usize)
  (moved : Array k.K 8#usize) :
  Result (Array k.K 8#usize)
  := do
  loop
    (fun (iter1, moved1) => check.bits.Sums.shift_loop0_loop1.body odd y iter1
      moved1)
    (iter, moved)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop body 4:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop2.body
  (high : k.K) (moved : Array k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize) (p : Array k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 8#usize))
    (Array k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some w =>
    let k1 ← Array.index_usize moved w
    let k2 ← Array.index_usize moved w
    let i ← w - 2#usize
    let k3 ← Array.index_usize moved i
    let k4 ← k.K.plus k2 k3
    let k5 ← check.bits.and k4 high
    let k6 ← k.K.plus k1 k5
    let a ← Array.update p w k6
    ok (cont (iter1, a))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop 4:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (high : k.K)
  (moved : Array k.K 8#usize) (p : Array k.K 8#usize) :
  Result (Array k.K 8#usize)
  := do
  loop
    (fun (iter1, p1) => check.bits.Sums.shift_loop0_loop2.body high moved iter1
      p1)
    (iter, p)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop body 6:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop3_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : Array k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 8#usize))
    (Array k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some q =>
    let i1 ← 7#usize - i
    let k1 ← Array.index_usize p i1
    let t ← Array.index_usize k1 q
    let i2 ← t <<< 2#i32
    let i3 ← lift (t ^^^ i2)
    let i4 ← t <<< 5#i32
    let i5 ← lift (i3 ^^^ i4)
    let i6 ← t <<< 10#i32
    let i7 ← lift (i5 ^^^ i6)
    let i8 ← 3#usize - i
    let k2 ← Array.index_usize p i8
    let i9 ← Array.index_usize k2 q
    let i10 ← lift (i9 ^^^ i7)
    let (k3, index_mut_back) ← Array.index_mut_usize p i8
    let a ← Array.update k3 q i10
    let i11 ← t >>> 62#i32
    let i12 ← t >>> 59#i32
    let i13 ← lift (i11 ^^^ i12)
    let i14 ← t >>> 54#i32
    let i15 ← lift (i13 ^^^ i14)
    let i16 ← 4#usize - i
    let p1 := index_mut_back a
    let k4 ← Array.index_usize p1 i16
    let i17 ← Array.index_usize k4 q
    let i18 ← lift (i17 ^^^ i15)
    let (k5, index_mut_back1) ← Array.index_mut_usize p1 i16
    let a1 ← Array.update k5 q i18
    let a2 := index_mut_back1 a1
    ok (cont (iter1, a2))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop 6:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Array k.K 8#usize)
  (i : Std.Usize) :
  Result (Array k.K 8#usize)
  := do
  loop
    (fun (iter1, p1) => check.bits.Sums.shift_loop0_loop3_loop0.body i iter1
      p1)
    (iter, p)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop body 5:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop3.body
  (iter : core.ops.range.Range Std.Usize) (p : Array k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 8#usize))
    (Array k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let p1 ←
      check.bits.Sums.shift_loop0_loop3_loop0
        { start := 0#usize, «end» := 4#usize } p i
    ok (cont (iter1, p1))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop 5:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop3
  (iter : core.ops.range.Range Std.Usize) (p : Array k.K 8#usize) :
  Result (Array k.K 8#usize)
  := do
  loop
    (fun (iter1, p1) => check.bits.Sums.shift_loop0_loop3.body iter1 p1)
    (iter, p)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop body 7:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop4.body
  (r : Std.Usize) (p : Array k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.bits.Sums)
    check.bits.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some w =>
    let k1 ← Array.index_usize p w
    let (a, index_mut_back) ← Array.index_mut_usize self.turned w
    let a1 ← Array.update a r k1
    let a2 := index_mut_back a1
    ok (cont (iter1, { self with turned := a2 }))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop 7:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.shift_loop0_loop4
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums)
  (r : Std.Usize) (p : Array k.K 8#usize) :
  Result check.bits.Sums
  := do
  loop
    (fun (iter1, self1) => check.bits.Sums.shift_loop0_loop4.body r p iter1
      self1)
    (iter, self)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.shift_loop0.body
  (odd : k.K) (high : k.K) (iter : core.ops.range.Range Std.Usize)
  (self : check.bits.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.bits.Sums)
    check.bits.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some step =>
    let i ← core.hint.black_box step
    let r ← i % 64#usize
    let y := Array.repeat 6#usize k.K.ZERO
    let moved := Array.repeat 8#usize k.K.ZERO
    let p := Array.repeat 8#usize k.K.ZERO
    let (self1, y1) ←
      check.bits.Sums.shift_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        self r y
    let k1 ← Array.index_usize y1 0#usize
    let k2 ← Array.index_usize y1 0#usize
    let k3 ← check.bits.and k2 odd
    let k4 ← k.K.plus k1 k3
    let a ← Array.update moved 0#usize k4
    let moved1 ←
      check.bits.Sums.shift_loop0_loop1 { start := 1#usize, «end» := 6#usize }
        odd y1 a
    let k5 ← Array.index_usize moved1 0#usize
    let k6 ← Array.index_usize moved1 0#usize
    let k7 ← check.bits.and k6 high
    let k8 ← k.K.plus k5 k7
    let p1 ← Array.update p 0#usize k8
    let k9 ← Array.index_usize moved1 1#usize
    let k10 ← Array.index_usize moved1 1#usize
    let k11 ← check.bits.and k10 high
    let k12 ← k.K.plus k9 k11
    let a1 ← Array.update p1 1#usize k12
    let p2 ←
      check.bits.Sums.shift_loop0_loop2 { start := 2#usize, «end» := 8#usize }
        high moved1 a1
    let p3 ←
      check.bits.Sums.shift_loop0_loop3 { start := 0#usize, «end» := 4#usize }
        p2
    let self2 ←
      check.bits.Sums.shift_loop0_loop4 { start := 0#usize, «end» := 4#usize }
        self1 r p3
    ok (cont (iter1, self2))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.shift_loop0
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums) (odd : k.K)
  (high : k.K) :
  Result check.bits.Sums
  := do
  loop
    (fun (iter1, self1) => check.bits.Sums.shift_loop0.body odd high iter1
      self1)
    (iter, self)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::shift]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.Sums.shift
  (self : check.bits.Sums) : Result check.bits.Sums := do
  let a ←
    core.hint.black_box
      (Array.make 2#usize [
         Array.make 4#usize [
           0#u64, core.num.U64.MAX, 0#u64, core.num.U64.MAX
           ],
         Array.make 4#usize [
           0#u64, 0#u64, core.num.U64.MAX, core.num.U64.MAX
           ]
         ] : Array k.K 2#usize)
  let odd ← Array.index_usize a 0#usize
  let high ← Array.index_usize a 1#usize
  check.bits.Sums.shift_loop0 { start := 0#usize, «end» := 64#usize } self odd
    high

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::take]: loop body 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.take_loop0_loop0.body
  (self : check.bits.Sums) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K))
    (check.bits.Sums × (Slice k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some q =>
    let a ← Array.index_usize self.turned 0#usize
    let _ ← Array.index_usize a r
    let a1 ← Array.index_usize self.turned 0#usize
    let k1 ← Array.index_usize a1 r
    let i ← Array.index_usize k1 q
    let a2 ← Array.index_usize self.turned 1#usize
    let _ ← Array.index_usize a2 r
    let a3 ← Array.index_usize self.turned 1#usize
    let k2 ← Array.index_usize a3 r
    let i1 ← Array.index_usize k2 q
    let a4 ← Array.index_usize self.turned 2#usize
    let _ ← Array.index_usize a4 r
    let a5 ← Array.index_usize self.turned 2#usize
    let k3 ← Array.index_usize a5 r
    let i2 ← Array.index_usize k3 q
    let a6 ← Array.index_usize self.turned 3#usize
    let _ ← Array.index_usize a6 r
    let a7 ← Array.index_usize self.turned 3#usize
    let k4 ← Array.index_usize a7 r
    let i3 ← Array.index_usize k4 q
    let i4 ← 64#usize * q
    let i5 ← i4 + r
    let s ←
      Slice.update out i5 (Array.make 4#usize [ i, i1, i2, i3 ] : Array Std.U64
        4#usize)
    ok (cont (iter1, s))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::take]: loop 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.take_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums)
  (out : Slice k.K) (r : Std.Usize) :
  Result (check.bits.Sums × (Slice k.K))
  := do
  loop
    (fun (iter1, out1) => check.bits.Sums.take_loop0_loop0.body self r iter1
      out1)
    (iter, out)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::take]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.Sums.take_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums)
  (out : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.bits.Sums ×
    (Slice k.K)) (Slice k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let (self1, out1) ←
      check.bits.Sums.take_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        self out r
    ok (cont (iter1, self1, out1))

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::take]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.Sums.take_loop0
  (iter : core.ops.range.Range Std.Usize) (self : check.bits.Sums)
  (out : Slice k.K) :
  Result (Slice k.K)
  := do
  loop
    (fun (iter1, self1, out1) => check.bits.Sums.take_loop0.body iter1 self1
      out1)
    (iter, self, out)

/-- [seed_engine::check::bits::{seed_engine::check::bits::Sums}::take]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.Sums.take
  (self : check.bits.Sums) (out : Slice k.K) : Result (Slice k.K) := do
  let (out1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K) out
      { «end» := 256#usize }
  let out2 ←
    check.bits.Sums.take_loop0 { start := 0#usize, «end» := 64#usize } self
      out1
  ok (index_mut_back out2)

/-- [seed_engine::check::bits::{impl core::ops::drop::Drop for seed_engine::check::bits::Room}::drop]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.Room.Insts.CoreOpsDropDrop.drop
  (self : check.bits.Room) : Result check.bits.Room := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes)) self.tables
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) self.x
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) self.y
  ok { self with tables := a, x := a1, y := a2 }

/-- Trait implementation: [seed_engine::check::bits::{impl core::ops::drop::Drop for seed_engine::check::bits::Room}]
    Source: 'seed-engine/src/check/bits.rs' -/
@[reducible]
def _root_.seed_engine.check.bits.Room.Insts.CoreOpsDropDrop : core.ops.drop.Drop check.bits.Room
  := {
  drop := check.bits.Room.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::check::bits::factors]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.factors_loop.body
  {M : Std.Usize} («at» : Slice k.K) (scale : k.K) (z : Array k.K M)
  (iter : core.ops.range.Range Std.Usize) (list : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize))
    (Array k.K 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some j =>
    let i ← j / M
    let k1 ← Slice.index_usize «at» i
    let i1 ← j % M
    let k2 ← Array.index_usize z i1
    let k3 ← k.K.times k1 k2
    let k4 ← k.K.times k3 scale
    let a ← Array.update list j k4
    ok (cont (iter1, a))

/-- [seed_engine::check::bits::factors]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.factors_loop
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) («at» : Slice k.K)
  (scale : k.K) (z : Array k.K M) (list : Array k.K 64#usize) :
  Result (Array k.K 64#usize)
  := do
  loop
    (fun (iter1, list1) => check.bits.factors_loop.body «at» scale z iter1
      list1)
    (iter, list)

/-- [seed_engine::check::bits::factors]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.factors
  (M : Std.Usize) (plan : program.Plan) («at» : Slice k.K) (scale : k.K) :
  Result check.bits.Factors
  := do
  let z ← check.bits.powers M plan
  let list := Array.repeat 64#usize k.K.ZERO
  let i ← 8#usize * M
  let list1 ←
    check.bits.factors_loop { start := 0#usize, «end» := i } «at» scale z list
  let (_, list2) ← check.bits.transpose list1 list1
  ok { list := list1, picks := list2 }

/-- [seed_engine::check::bits::{seed_engine::check::bits::Room}::new]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.Room.new : Result check.bits.Room := do
  let a := Array.repeat 64#usize k.K.ZERO
  let zero := Array.repeat 4#usize a
  let a1 := Array.repeat 64#usize k.K.ZERO
  let a2 := Array.repeat 11#usize a1
  let a3 := Array.repeat 64#usize k.K.ZERO
  let a4 := Array.repeat 64#usize k.K.ZERO
  ok
    {
      tables := a2,
      left := { rows := zero, turned := zero },
      right := { rows := zero, turned := zero },
      x := a3,
      y := a4
    }

/-- [seed_engine::check::bits::{seed_engine::check::bits::Room}::add]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.Room.add
  (M : Std.Usize) (self : check.bits.Room) (store1 : store.Store)
  (g : check.Groups k.K) (i : Std.Usize) (f : check.bits.Factors)
  (start : Bool) :
  Result check.bits.Room
  := do
  let keep ← if start
             then ok 0#u64
             else ok core.num.U64.MAX
  let w := Array.repeat 64#usize k.K.ZERO
  let picks := Array.repeat 64#usize k.K.ZERO
  let s ← lift (Array.to_slice f.list)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut w)
  let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut self.x)
  let (s3, to_slice_mut_back2) ← lift (Array.to_slice_mut self.y)
  let (s4, s5, s6) ← check.bits.column M store1 g i s s1 s2 s3
  let w1 := to_slice_mut_back s4
  let (_, picks1) ← check.bits.transpose w1 picks
  let a := to_slice_mut_back1 s5
  let (s7, a1) ← check.bits.Sums.add M self.left self.tables picks1 a keep
  let a2 := to_slice_mut_back2 s6
  let (s8, a3) ← check.bits.Sums.add M self.right a1 f.picks a2 keep
  ok { tables := a3, left := s7, right := s8, x := a, y := a2 }

/-- [seed_engine::check::bits::{seed_engine::check::bits::Room}::take]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.Room.take
  (self : check.bits.Room) (x : Slice k.K) (y : Slice k.K) :
  Result (check.bits.Room × (Slice k.K) × (Slice k.K))
  := do
  let s ← check.bits.Sums.turn self.left
  let s1 ← check.bits.Sums.shift s
  let x1 ← check.bits.Sums.take s1 x
  let s2 ← check.bits.Sums.turn self.right
  let y1 ← check.bits.Sums.take s2 y
  ok ({ self with left := s1, right := s2 }, x1, y1)

/-- [seed_engine::check::bits::fold]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.fold_loop0.body
  (M : Std.Usize) (plan : program.Plan) («at» : Slice k.K) («then» : Slice k.K)
  (iter : core.ops.range.Range Std.Usize)
  (f : alloc.vec.Vec check.bits.Factors) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.bits.Factors)) (alloc.vec.Vec check.bits.Factors))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some n =>
    let k1 ← Slice.index_usize «then» n
    let f1 ← check.bits.factors M plan «at» k1
    let f2 ← alloc.vec.Vec.push f f1
    ok (cont (iter1, f2))

/-- [seed_engine::check::bits::fold]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.fold_loop0
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  («at» : Slice k.K) («then» : Slice k.K)
  (f : alloc.vec.Vec check.bits.Factors) :
  Result (alloc.vec.Vec check.bits.Factors)
  := do
  loop
    (fun (iter1, f1) => check.bits.fold_loop0.body M plan «at» «then» iter1 f1)
    (iter, f)

/-- [seed_engine::check::bits::fold]: loop body 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.fold_loop1_loop0.body
  (M : Std.Usize) (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize)
  (f : alloc.vec.Vec check.bits.Factors) (size : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (room : check.bits.Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.bits.Room)
    check.bits.Room)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done room)
  | some n =>
    let i2 ← n * size
    let i3 ← i2 + i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.bits.Factors) f n
    let room1 ←
      check.bits.Room.add M room store1
        { entries := v, weights := v1, size := i } i3 f1 (n = 0#usize)
    ok (cont (iter1, room1))

/-- [seed_engine::check::bits::fold]: loop 2:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.fold_loop1_loop0
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (room : check.bits.Room)
  (f : alloc.vec.Vec check.bits.Factors) (size : Std.Usize) (i1 : Std.Usize) :
  Result check.bits.Room
  := do
  loop
    (fun (iter1, room1) => check.bits.fold_loop1_loop0.body M store1 v v1 i f
      size i1 iter1 room1)
    (iter, room)

/-- [seed_engine::check::bits::fold]: loop body 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.fold_loop1.body
  (M : Std.Usize) (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize)
  (f : alloc.vec.Vec check.bits.Factors) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec k.K)
  (y : alloc.vec.Vec k.K) (room : check.bits.Room) (left : Array k.K 256#usize)
  (right : Array k.K 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec k.K) × check.bits.Room × (Array k.K 256#usize) × (Array k.K
    256#usize)) ((alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) × (Array k.K
    256#usize) × (Array k.K 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, left, right))
  | some i1 =>
    let i2 ← i - i1
    let i3 ← core.num.Usize.div_ceil i2 size
    let room1 ←
      check.bits.fold_loop1_loop0 M { start := 0#usize, «end» := i3 } store1 v
        v1 i room f size i1
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut left)
    let (s1, to_slice_mut_back1) ← lift (Array.to_slice_mut right)
    let (room2, s2, s3) ← check.bits.Room.take room1 s s1
    let left1 := to_slice_mut_back s2
    let s4 ← lift (Array.to_slice left1)
    let x1 ← alloc.vec.Vec.extend_from_slice k.K.Insts.CoreCloneClone x s4
    let right1 := to_slice_mut_back1 s3
    let s5 ← lift (Array.to_slice right1)
    let y1 ← alloc.vec.Vec.extend_from_slice k.K.Insts.CoreCloneClone y s5
    ok (cont (iter1, x1, y1, room2, left1, right1))

/-- [seed_engine::check::bits::fold]: loop 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.fold_loop1
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (x : alloc.vec.Vec k.K)
  (y : alloc.vec.Vec k.K) (room : check.bits.Room)
  (f : alloc.vec.Vec check.bits.Factors) (size : Std.Usize)
  (left : Array k.K 256#usize) (right : Array k.K 256#usize) :
  Result ((alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) × (Array k.K 256#usize) ×
    (Array k.K 256#usize))
  := do
  loop
    (fun (iter1, x1, y1, room1, left1, right1) => check.bits.fold_loop1.body M
      store1 v v1 i f size iter1 x1 y1 room1 left1 right1)
    (iter, x, y, room, left, right)

/-- [seed_engine::check::bits::fold]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.fold
  (M : Std.Usize) (plan : program.Plan) (store1 : store.Store)
  (g : check.Groups k.K) («at» : Slice k.K) («then» : Slice k.K)
  (x : alloc.vec.Vec k.K) (y : alloc.vec.Vec k.K) :
  Result ((alloc.vec.Vec k.K) × (alloc.vec.Vec k.K))
  := do
  let room ← check.bits.Room.new
  let i := Slice.len «then»
  let size ← core.num.Usize.div_ceil g.size i
  let left := Array.repeat 256#usize k.K.ZERO
  let right := Array.repeat 256#usize k.K.ZERO
  let i1 := Slice.len «then»
  let f ←
    check.bits.fold_loop0 M { start := 0#usize, «end» := i1 } plan «at» «then»
      (alloc.vec.Vec.new check.bits.Factors)
  let (x1, y1, left1, right1) ←
    check.bits.fold_loop1 M { start := 0#usize, «end» := size } store1
      g.entries g.weights g.size x y room f size left right
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) left1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) right1
  ok (x1, y1)

/-- [seed_engine::check::RUN]
    Source: 'seed-engine/src/check.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.check.RUN : Std.Usize := 64#usize

/-- [seed_engine::check::part]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.part
  {T : Type} (v : Slice T) («from» : Std.Usize) (count : Std.Usize) :
  Result (Slice T)
  := do
  let i := Slice.len v
  let start ← if «from» < i
              then ok «from»
              else ok (Slice.len v)
  let i1 := Slice.len v
  let i2 ← i1 - start
  let «end» ← if i2 < count
              then ok (Slice.len v)
              else start + count
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) v
    { start, «end» }

/-- [seed_engine::check::add_pairs]: loop body 3:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_pairs_loop0_loop0_loop0_loop0.body
  {T : Type} (WholeInst : check.Whole T) (a : Slice T) (b : Slice T)
  (c : Slice T) (d : Slice T) (iter : core.ops.range.Range Std.Usize)
  (u : Array T 64#usize) (v : Array T 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array T 64#usize) ×
    (Array T 64#usize)) ((Array T 64#usize) × (Array T 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (u, v))
  | some i =>
    let t ← Slice.index_usize a i
    let t1 ← Slice.index_usize c i
    let t2 ← WholeInst.plus t t1
    let a1 ← Array.update u i t2
    let t3 ← Slice.index_usize b i
    let t4 ← Slice.index_usize d i
    let t5 ← WholeInst.plus t3 t4
    let a2 ← Array.update v i t5
    ok (cont (iter1, a1, a2))

/-- [seed_engine::check::add_pairs]: loop 3:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_pairs_loop0_loop0_loop0_loop0
  {T : Type} (WholeInst : check.Whole T)
  (iter : core.ops.range.Range Std.Usize) (u : Array T 64#usize)
  (v : Array T 64#usize) (a : Slice T) (b : Slice T) (c : Slice T)
  (d : Slice T) :
  Result ((Array T 64#usize) × (Array T 64#usize))
  := do
  loop
    (fun (iter1, u1, v1) => check.add_pairs_loop0_loop0_loop0_loop0.body
      WholeInst a b c d iter1 u1 v1)
    (iter, u, v)

/-- [seed_engine::check::add_pairs]: loop body 2:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_pairs_loop0_loop0_loop0.body
  {T : Type} (WholeInst : check.Whole T) (x : Slice T) (y : Slice T)
  (blocks : Std.Usize) (size : Std.Usize) («from» : Std.Usize)
  (here : Std.Usize) (m : Std.Usize) (a : Slice T) (b : Slice T)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice T)
  (u : Array T 64#usize) (v : Array T 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T) × (Array T
    64#usize) × (Array T 64#usize)) ((Slice T) × (Array T 64#usize) × (Array T
    64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, u, v))
  | some n =>
    let i ← n * size
    let i1 ← i + «from»
    let c ← check.part x i1 here
    let i2 ← n * size
    let i3 ← i2 + «from»
    let d ← check.part y i3 here
    let i4 := Slice.len c
    let (u1, v1) ←
      check.add_pairs_loop0_loop0_loop0_loop0 WholeInst
        { start := 0#usize, «end» := i4 } u v a b c d
    let i5 := Slice.len c
    let i6 := Slice.len a
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice T)) u1
        { start := i5, «end» := i6 }
    let i7 := Slice.len c
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice T) a { start := i7 }
    let s2 ← core.slice.Slice.copy_from_slice WholeInst.coremarkerCopyInst s s1
    let i8 := Slice.len c
    let i9 := Slice.len a
    let (s3, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice T)) v1
        { start := i8, «end» := i9 }
    let i10 := Slice.len c
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice T) b { start := i10 }
    let s5 ←
      core.slice.Slice.copy_from_slice WholeInst.coremarkerCopyInst s3 s4
    let i11 ← m * blocks
    let i12 ← i11 + n
    let t ← Slice.index_usize sums i12
    let u2 := index_mut_back s2
    let i13 := Slice.len a
    let s6 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice T)) u2 { «end» := i13 }
    let v2 := index_mut_back1 s5
    let i14 := Slice.len a
    let s7 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice T)) v2 { «end» := i14 }
    let t1 ← WholeInst.dot s6 s7
    let t2 ← WholeInst.plus t t1
    let i15 ← m * blocks
    let i16 ← i15 + n
    let s8 ← Slice.update sums i16 t2
    ok (cont (iter1, s8, u2, v2))

/-- [seed_engine::check::add_pairs]: loop 2:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_pairs_loop0_loop0_loop0
  {T : Type} (WholeInst : check.Whole T)
  (iter : core.ops.range.Range Std.Usize) (x : Slice T) (y : Slice T)
  (blocks : Std.Usize) (size : Std.Usize) (sums : Slice T)
  (u : Array T 64#usize) (v : Array T 64#usize) («from» : Std.Usize)
  (here : Std.Usize) (m : Std.Usize) (a : Slice T) (b : Slice T) :
  Result ((Slice T) × (Array T 64#usize) × (Array T 64#usize))
  := do
  loop
    (fun (iter1, sums1, u1, v1) => check.add_pairs_loop0_loop0_loop0.body
      WholeInst x y blocks size «from» here m a b iter1 sums1 u1 v1)
    (iter, sums, u, v)

/-- [seed_engine::check::add_pairs]: loop body 1:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_pairs_loop0_loop0.body
  {T : Type} (WholeInst : check.Whole T) (x : Slice T) (y : Slice T)
  (blocks : Std.Usize) (size : Std.Usize) («from» : Std.Usize)
  (here : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sums : Slice T)
  (u : Array T 64#usize) (v : Array T 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T) × (Array T
    64#usize) × (Array T 64#usize)) ((Slice T) × (Array T 64#usize) × (Array T
    64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, u, v))
  | some m =>
    let i ← m * size
    let i1 ← i + «from»
    let a ← check.part x i1 here
    let i2 ← m * size
    let i3 ← i2 + «from»
    let b ← check.part y i3 here
    let i4 ← m * blocks
    let i5 ← i4 + m
    let t ← Slice.index_usize sums i5
    let t1 ← WholeInst.dot a b
    let t2 ← WholeInst.plus t t1
    let i6 ← m * blocks
    let i7 ← i6 + m
    let s ← Slice.update sums i7 t2
    let i8 ← m + 1#usize
    let (sums1, u1, v1) ←
      check.add_pairs_loop0_loop0_loop0 WholeInst
        { start := i8, «end» := blocks } x y blocks size s u v «from» here m a
        b
    ok (cont (iter1, sums1, u1, v1))

/-- [seed_engine::check::add_pairs]: loop 1:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_pairs_loop0_loop0
  {T : Type} (WholeInst : check.Whole T)
  (iter : core.ops.range.Range Std.Usize) (x : Slice T) (y : Slice T)
  (blocks : Std.Usize) (size : Std.Usize) (sums : Slice T)
  (u : Array T 64#usize) (v : Array T 64#usize) («from» : Std.Usize)
  (here : Std.Usize) :
  Result ((Slice T) × (Array T 64#usize) × (Array T 64#usize))
  := do
  loop
    (fun (iter1, sums1, u1, v1) => check.add_pairs_loop0_loop0.body WholeInst x
      y blocks size «from» here iter1 sums1 u1 v1)
    (iter, sums, u, v)

/-- [seed_engine::check::add_pairs]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_pairs_loop0.body
  {T : Type} (WholeInst : check.Whole T) (x : Slice T) (y : Slice T)
  (blocks : Std.Usize) (size : Std.Usize) (sums : Slice T)
  (u : Array T 64#usize) (v : Array T 64#usize) («from» : Std.Usize) :
  Result (ControlFlow ((Slice T) × (Array T 64#usize) × (Array T 64#usize) ×
    Std.Usize) ((Slice T) × (Array T 64#usize) × (Array T 64#usize)))
  := do
  if «from» < size
  then
    let i ← size - «from»
    let here ← if i < check.RUN
               then size - «from»
               else ok check.RUN
    let (sums1, u1, v1) ←
      check.add_pairs_loop0_loop0 WholeInst
        { start := 0#usize, «end» := blocks } x y blocks size sums u v «from»
        here
    let from1 ← «from» + here
    ok (cont (sums1, u1, v1, from1))
  else ok (done (sums, u, v))

/-- [seed_engine::check::add_pairs]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_pairs_loop0
  {T : Type} (WholeInst : check.Whole T) (x : Slice T) (y : Slice T)
  (blocks : Std.Usize) (size : Std.Usize) (sums : Slice T)
  (u : Array T 64#usize) (v : Array T 64#usize) («from» : Std.Usize) :
  Result ((Slice T) × (Array T 64#usize) × (Array T 64#usize))
  := do
  loop
    (fun (sums1, u1, v1, from1) => check.add_pairs_loop0.body WholeInst x y
      blocks size sums1 u1 v1 from1)
    (sums, u, v, «from»)

/-- [seed_engine::check::add_pairs]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.add_pairs
  {T : Type} (WholeInst : check.Whole T) (x : Slice T) (y : Slice T)
  (blocks : Std.Usize) (size : Std.Usize) (sums : Slice T) :
  Result (Slice T)
  := do
  let t ← WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let u := Array.repeat 64#usize t
  let t1 ← WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let v := Array.repeat 64#usize t1
  let (sums1, u1, v1) ←
    check.add_pairs_loop0 WholeInst x y blocks size sums u v 0#usize
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      WholeInst.zeroizeDefaultIsZeroesInst) u1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      WholeInst.zeroizeDefaultIsZeroesInst) v1
  ok sums1

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::mix]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.mix
  (v : Slice k.K) (w : Slice k.K) (size : Std.Usize) (count : Std.Usize) :
  Result (Slice k.K)
  := do
  clmul.mix (clmul.Element.Blanket k.K.Insts.CoreConvertAsRefArrayU644
    k.K.Insts.CoreConvertAsMutArrayU644) v w size count

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::wrap]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.wrap
  (v : alloc.vec.Vec k.K) : Result store.Data := do
  ok (store.Data.K v)

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::of]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.of
  (data : store.Data) : Result (Slice k.K) := do
  store.Data.k data

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::dot]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.dot
  (a : Slice k.K) (b : Slice k.K) : Result k.K := do
  k.K.dot a b

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::basis]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.basis
  (n : Std.Usize) («at» : k.K) : Result (alloc.vec.Vec k.K) := do
  k.K.basis n «at»

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::is_node]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.is_node (self : k.K) : Result Bool := do
  k.K.is_node self

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::node]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.node (m : Std.Usize) : Result k.K := do
  k.K.node m

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::draw_many]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.draw_many_loop.body
  (bytes : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← 32#usize * i
    let i3 ← i2 + 32#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        bytes { start := i1, «end» := i3 }
    let k1 ← k.K.decode s
    let out1 ← alloc.vec.Vec.push out k1
    ok (cont (iter1, out1))

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::draw_many]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.draw_many_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec k.K)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => k.K.Insts.Seed_engineCheckWhole.draw_many_loop.body
      bytes iter1 out1)
    (iter, out)

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::draw_many]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.draw_many
  (s : mldsa.keccak.Stream) (count : Std.Usize) (out : alloc.vec.Vec k.K) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec k.K))
  := do
  let i ← 32#usize * count
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let bytes1 := deref_mut_back s3
  let out1 ←
    k.K.Insts.Seed_engineCheckWhole.draw_many_loop
      { start := 0#usize, «end» := count } out bytes1
  ok (s2, out1)

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::times]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.times
  (self : k.K) (b : k.K) : Result k.K := do
  k.K.times self b

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::minus]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.minus
  (self : k.K) (b : k.K) : Result k.K := do
  k.K.plus self b

/-- [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}::plus]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole.plus
  (self : k.K) (b : k.K) : Result k.K := do
  k.K.plus self b

/-- Trait implementation: [seed_engine::check::bits::{impl seed_engine::check::Whole for seed_engine::k::K}]
    Source: 'seed-engine/src/check/bits.rs' -/
@[reducible]
def _root_.seed_engine.k.K.Insts.Seed_engineCheckWhole : check.Whole k.K := {
  coremarkerCopyInst := k.K.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := k.K.Insts.ZeroizeDefaultIsZeroes
  plus := k.K.Insts.Seed_engineCheckWhole.plus
  minus := k.K.Insts.Seed_engineCheckWhole.minus
  times := k.K.Insts.Seed_engineCheckWhole.times
  draw_many := k.K.Insts.Seed_engineCheckWhole.draw_many
  node := k.K.Insts.Seed_engineCheckWhole.node
  is_node := k.K.Insts.Seed_engineCheckWhole.is_node
  basis := k.K.Insts.Seed_engineCheckWhole.basis
  dot := k.K.Insts.Seed_engineCheckWhole.dot
  of := k.K.Insts.Seed_engineCheckWhole.of
  wrap := k.K.Insts.Seed_engineCheckWhole.wrap
  mix := k.K.Insts.Seed_engineCheckWhole.mix
}

/-- [seed_engine::check::bits::second]: loop body 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.second_loop0_loop0.body
  (M : Std.Usize) (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (f : check.bits.Factors)
  (size : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (room : check.bits.Room) (x : alloc.vec.Vec k.K) (y : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.bits.Room ×
    (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K)) (check.bits.Room ×
    (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, x, y))
  | some n =>
    let i2 ← n * size
    let i3 ← i2 + i1
    let room1 ←
      check.bits.Room.add M room store1
        { entries := v, weights := v1, size := i } i3 f true
    let i4 ← 256#usize * n
    let i5 ← n + 1#usize
    let i6 ← 256#usize * i5
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K)
        x { start := i4, «end» := i6 }
    let i7 ← 256#usize * n
    let i8 ← n + 1#usize
    let i9 ← 256#usize * i8
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K)
        y { start := i7, «end» := i9 }
    let (room2, s2, s3) ← check.bits.Room.take room1 s s1
    let y1 := index_mut_back1 s3
    let x1 := index_mut_back s2
    ok (cont (iter1, room2, x1, y1))

/-- [seed_engine::check::bits::second]: loop 1:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.second_loop0_loop0
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (room : check.bits.Room)
  (f : check.bits.Factors) (size : Std.Usize) (x : alloc.vec.Vec k.K)
  (y : alloc.vec.Vec k.K) (i1 : Std.Usize) :
  Result (check.bits.Room × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K))
  := do
  loop
    (fun (iter1, room1, x1, y1) => check.bits.second_loop0_loop0.body M store1
      v v1 i f size i1 iter1 room1 x1 y1)
    (iter, room, x, y)

/-- [seed_engine::check::bits::second]: loop body 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.bits.second_loop0.body
  (M : Std.Usize) (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (f : check.bits.Factors)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sums : Slice k.K)
  (room : check.bits.Room) (x : alloc.vec.Vec k.K) (y : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K) ×
    check.bits.Room × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K)) ((Slice k.K) ×
    (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, x, y))
  | some i1 =>
    let i2 ← i - i1
    let here ← core.num.Usize.div_ceil i2 size
    let (room1, x1, y1) ←
      check.bits.second_loop0_loop0 M { start := 0#usize, «end» := here }
        store1 v v1 i room f size x y i1
    let i3 ← 256#usize * here
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice k.K) x1
        { «end» := i3 }
    let i4 ← 256#usize * here
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice k.K) y1
        { «end» := i4 }
    let sums1 ←
      check.add_pairs k.K.Insts.Seed_engineCheckWhole s s1 8#usize 256#usize
        sums
    ok (cont (iter1, sums1, room1, x1, y1))

/-- [seed_engine::check::bits::second]: loop 0:
    Source: 'seed-engine/src/check/bits.rs' -/
@[rust_loop]
def _root_.seed_engine.check.bits.second_loop0
  (M : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec k.K) (i : Std.Usize) (sums : Slice k.K)
  (room : check.bits.Room) (f : check.bits.Factors) (size : Std.Usize)
  (x : alloc.vec.Vec k.K) (y : alloc.vec.Vec k.K) :
  Result ((Slice k.K) × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K))
  := do
  loop
    (fun (iter1, sums1, room1, x1, y1) => check.bits.second_loop0.body M store1
      v v1 i f size iter1 sums1 room1 x1 y1)
    (iter, sums, room, x, y)

/-- [seed_engine::check::bits::second]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.check.bits.second
  (M : Std.Usize) (plan : program.Plan) (store1 : store.Store)
  (g : check.Groups k.K) («at» : Slice k.K) (sums : Slice k.K) :
  Result (Slice k.K)
  := do
  let room ← check.bits.Room.new
  let f ← check.bits.factors M plan «at» k.K.ONE
  let size ← core.num.Usize.div_ceil g.size 8#usize
  let i ← 8#usize * 256#usize
  let x ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i
  let i1 ← 8#usize * 256#usize
  let y ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i1
  let (sums1, x1, y1) ←
    check.bits.second_loop0 M { start := 0#usize, «end» := size } store1
      g.entries g.weights g.size sums room f size x y
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) x1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) y1
  ok sums1

/-- [seed_engine::check::Big::pairs]:
    Source: 'seed-engine/src/check.rs' -/
@[trait_default]
def _root_.seed_engine.check.Big.pairs.default
  {Self : Type} (BigInst : check.Big Self) (x : Slice Self) (y : Slice Self)
  (blocks : Std.Usize) (size : Std.Usize) (sums : Slice Self) :
  Result (Slice Self)
  := do
  check.add_pairs BigInst.WholeInst x y blocks size sums

/-- [seed_engine::check::Big::starred]:
    Source: 'seed-engine/src/check.rs' -/
@[trait_default]
def _root_.seed_engine.check.Big.starred.default
  {Self : Type} (p : program.Plan) (s : store.Store) (l : program.Line)
  (s1 : Slice Self) (v : alloc.vec.Vec Self) (v1 : alloc.vec.Vec Self) :
  Result ((alloc.vec.Vec Self) × (alloc.vec.Vec Self))
  := do
  ok (v, v1)

/-- [seed_engine::check::Big::lower]:
    Source: 'seed-engine/src/check.rs' -/
@[trait_default]
def _root_.seed_engine.check.Big.lower.default
  {Self : Type} (s : Slice Self) (r : program.Ring) (r1 : program.Ring) :
  Result (Slice Self)
  := do
  ok s

/-- [seed_engine::check::Big::star]:
    Source: 'seed-engine/src/check.rs' -/
@[trait_default]
def _root_.seed_engine.check.Big.star.default
  {Self : Type} (s : store.Store) (l : program.Line) (s1 : Slice Self)
  (v : alloc.vec.Vec Self) (v1 : alloc.vec.Vec Self) :
  Result ((alloc.vec.Vec Self) × (alloc.vec.Vec Self))
  := do
  ok (v, v1)

/-- [seed_engine::check::bits::{impl seed_engine::check::Big for seed_engine::k::K}::second]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckBig.second
  (plan : program.Plan) (store1 : store.Store) (g : check.Groups k.K)
  («at» : Slice k.K) (sums : Slice k.K) :
  Result (Slice k.K)
  := do
  let s ← keys.Terms.small plan.terms
  match s.m.val with
  | 2 => check.bits.second 2#usize plan store1 g «at» sums
  | 4 => check.bits.second 4#usize plan store1 g «at» sums
  | _ => check.bits.second 8#usize plan store1 g «at» sums

/-- [seed_engine::check::bits::{impl seed_engine::check::Big for seed_engine::k::K}::fold]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckBig.fold
  (plan : program.Plan) (store1 : store.Store) (g : check.Groups k.K)
  («at» : Slice k.K) («then» : Slice k.K) (x : alloc.vec.Vec k.K)
  (y : alloc.vec.Vec k.K) :
  Result ((alloc.vec.Vec k.K) × (alloc.vec.Vec k.K))
  := do
  let s ← keys.Terms.small plan.terms
  match s.m.val with
  | 2 => check.bits.fold 2#usize plan store1 g «at» «then» x y
  | 4 => check.bits.fold 4#usize plan store1 g «at» «then» x y
  | _ => check.bits.fold 8#usize plan store1 g «at» «then» x y

/-- [seed_engine::check::bits::{impl seed_engine::check::Big for seed_engine::k::K}::cross]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckBig.cross
  (plan : program.Plan) (store1 : store.Store) (g : check.Groups k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  let s ← keys.Terms.small plan.terms
  match s.m.val with
  | 2 => check.bits.cross 2#usize plan store1 g
  | 4 => check.bits.cross 4#usize plan store1 g
  | _ => check.bits.cross 8#usize plan store1 g

/-- [seed_engine::check::dots::add_words]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.add_words_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize sum i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update sum i i3
    ok (cont (iter1, s))

/-- [seed_engine::check::dots::add_words]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.add_words_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => check.dots.add_words_loop.body x iter1 sum1)
    (iter, sum)

/-- [seed_engine::check::dots::add_words]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.add_words
  (sum : Slice Std.U64) (x : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  check.dots.add_words_loop { start := 0#usize, «end» := i } sum x

/-- [seed_engine::check::dots::plain_bits]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.plain_bits
  (store1 : store.Store) (line : program.Line) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← core.num.Usize.div_ceil line.count 64#usize
  let i1 ← m * i
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let out1 ←
    match line.form.linear with
    | none => ok out
    | some a =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let d ← store.Store.point store1 a
      let s1 ← store.Data.words d
      let s2 ← check.dots.add_words s s1
      ok (deref_mut_back s2)
  let out2 ←
    match line.wire with
    | none => ok out1
    | some a =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
      let d ← store.Store.point store1 a
      let s1 ← store.Data.words d
      let s2 ← check.dots.add_words s s1
      ok (deref_mut_back s2)
  match line.public with
  | none => ok out2
  | some a =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out2)
    let d ← store.Store.public store1 a
    let s1 ← store.Data.words d
    let s2 ← check.dots.add_words s s1
    ok (deref_mut_back s2)

/-- [seed_engine::check::dots::RUN]
    Source: 'seed-engine/src/check/dots.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.check.dots.RUN : Std.Usize := 8#usize

/-- [seed_engine::check::dots::factors]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.factors_loop0.body
  (z : Array k.K 8#usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (right : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done right)
  | some i =>
    let i1 ← i % m
    let k1 ← Array.index_usize z i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) right
        i
    let right1 := index_mut_back k1
    ok (cont (iter1, right1))

/-- [seed_engine::check::dots::factors]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.factors_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Array k.K 8#usize)
  (m : Std.Usize) (right : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, right1) => check.dots.factors_loop0.body z m iter1 right1)
    (iter, right)

/-- [seed_engine::check::dots::factors]: loop body 2:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.factors_loop1_loop0.body
  (w : Slice k.K) (m : Std.Usize) (outer : Std.Usize) (o : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (left : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done left)
  | some i =>
    let i1 ← i / m
    let i2 ← i1 * outer
    let i3 ← i2 + o
    let k1 ← Slice.index_usize w i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) left
        i
    let left1 := index_mut_back k1
    ok (cont (iter1, left1))

/-- [seed_engine::check::dots::factors]: loop 2:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.factors_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice k.K) (m : Std.Usize)
  (outer : Std.Usize) (left : alloc.vec.Vec k.K) (o : Std.Usize) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, left1) => check.dots.factors_loop1_loop0.body w m outer o
      iter1 left1)
    (iter, left)

/-- [seed_engine::check::dots::factors]: loop body 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.factors_loop1.body
  (w : Slice k.K) (m : Std.Usize) (rows : Std.Usize) (outer : Std.Usize)
  (right : alloc.vec.Vec k.K) (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec k.K) (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec k.K)) (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some o1 =>
    let i ← rows * m
    let left1 ←
      check.dots.factors_loop1_loop0 { start := 0#usize, «end» := i } w m outer
        left o1
    let i1 ← rows * m
    let i2 ← o1 * i1
    let i3 ← o1 + 1#usize
    let i4 ← rows * m
    let i5 ← i3 * i4
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice k.K)
        out { start := i2, «end» := i5 }
    let s1 := alloc.vec.Vec.deref left1
    let s2 := alloc.vec.Vec.deref right
    let s3 ← k.times_into s s1 s2
    let out1 := index_mut_back s3
    ok (cont (iter1, left1, out1))

/-- [seed_engine::check::dots::factors]: loop 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.factors_loop1
  (iter : core.ops.range.Range Std.Usize) (w : Slice k.K) (m : Std.Usize)
  (rows : Std.Usize) (outer : Std.Usize) (left : alloc.vec.Vec k.K)
  (right : alloc.vec.Vec k.K) (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, left1, out1) => check.dots.factors_loop1.body w m rows outer
      right iter1 left1 out1)
    (iter, left, out)

/-- [seed_engine::check::dots::factors]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.factors
  (w : Slice k.K) (z : Array k.K 8#usize) (m : Std.Usize) (rows : Std.Usize)
  (outer : Std.Usize) :
  Result (alloc.vec.Vec k.K)
  := do
  let i ← rows * m
  let left ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i
  let i1 ← rows * m
  let right ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i1
  let i2 ← rows * m
  let i3 ← outer * i2
  let i4 ← i3 + check.dots.RUN
  let out ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i4
  let i5 ← rows * m
  let right1 ←
    check.dots.factors_loop0 { start := 0#usize, «end» := i5 } z m right
  check.dots.factors_loop1 { start := 0#usize, «end» := outer } w m rows outer
    left right1 out

/-- [seed_engine::check::dots::turn]: loop body 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.turn_loop0_loop0.body
  (turned : Array k.K 64#usize) (first : Std.Usize) (q : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : Array k.K 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K
    512#usize)) (Array k.K 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some a =>
    let k1 ← Array.index_usize turned a
    let i ← Array.index_usize k1 w
    let i1 ← first + w
    let i2 ← 64#usize * i1
    let i3 ← i2 + a
    let (k2, index_mut_back) ← Array.index_mut_usize parts i3
    let a1 ← Array.update k2 q i
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [seed_engine::check::dots::turn]: loop 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.turn_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (turned : Array k.K 64#usize)
  (first : Std.Usize) (q : Std.Usize) (parts : Array k.K 512#usize)
  (w : Std.Usize) :
  Result (Array k.K 512#usize)
  := do
  loop
    (fun (iter1, parts1) => check.dots.turn_loop0_loop0.body turned first q w
      iter1 parts1)
    (iter, parts)

/-- [seed_engine::check::dots::turn]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.turn_loop0.body
  (turned : Array k.K 64#usize) (first : Std.Usize) (q : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (parts : Array k.K 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K
    512#usize)) (Array k.K 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some w =>
    let parts1 ←
      check.dots.turn_loop0_loop0 { start := 0#usize, «end» := 64#usize }
        turned first q parts w
    ok (cont (iter1, parts1))

/-- [seed_engine::check::dots::turn]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.turn_loop0
  (iter : core.ops.range.Range Std.Usize) (turned : Array k.K 64#usize)
  (first : Std.Usize) (q : Std.Usize) (parts : Array k.K 512#usize) :
  Result (Array k.K 512#usize)
  := do
  loop
    (fun (iter1, parts1) => check.dots.turn_loop0.body turned first q iter1
      parts1)
    (iter, parts)

/-- [seed_engine::check::dots::turn]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.turn
  (v : Array k.K 64#usize) (len : Std.Usize) (turned : Array k.K 64#usize)
  (t : (Std.Usize × Std.Usize × Std.Usize)) (parts : Array k.K 512#usize) :
  Result ((Array k.K 64#usize) × (Array k.K 64#usize) × (Array k.K 512#usize))
  := do
  let (first, count, q) := t
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)) v { start := len }
  let s1 ← core.slice.Slice.fill k.K.Insts.CoreCloneClone s k.K.ZERO
  let v1 := index_mut_back s1
  let (v2, turned1) ← check.bits.transpose v1 turned
  let parts1 ←
    check.dots.turn_loop0 { start := 0#usize, «end» := count } turned1 first q
      parts
  ok (v2, turned1, parts1)

/-- [seed_engine::check::dots::{seed_engine::check::dots::Side}::entries]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.Side.entries
  (self : check.dots.Side) (planes : Slice Std.U64) : Result Std.Usize := do
  let i := Slice.len planes
  let i1 ← i / self.m
  let i2 ← 64#usize * i1
  i2 / self.outer

/-- [seed_engine::check::dots::add_run]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.add_run_loop.body
  (planes : Slice Std.U64) («from» : Std.Usize) (len : Std.Usize)
  («at» : Std.Usize) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * w
    let i1 ← 64#usize * i
    let i2 ← i1 + «from»
    let i3 ← terms.dot.take planes i2 len
    let i4 ← i3 <<< «at»
    let i5 ← Slice.index_usize out c
    let i6 ← lift (i5 ||| i4)
    let s ← Slice.update out c i6
    ok (cont (iter1, s))

/-- [seed_engine::check::dots::add_run]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.add_run_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  («from» : Std.Usize) (len : Std.Usize) («at» : Std.Usize)
  (out : Slice Std.U64) (w : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => check.dots.add_run_loop.body planes «from» len «at» w
      iter1 out1)
    (iter, out)

/-- [seed_engine::check::dots::add_run]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.add_run
  (planes : Slice Std.U64) (m : Std.Usize) («from» : Std.Usize)
  (len : Std.Usize) («at» : Std.Usize) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len planes
  let w ← i / m
  check.dots.add_run_loop { start := 0#usize, «end» := m } planes «from» len
    «at» out w

/-- [seed_engine::check::dots::{seed_engine::check::dots::Side}::read]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.Side.read_loop.body
  (self : check.dots.Side) (planes : Slice Std.U64) (i : Std.Usize)
  (entries : Std.Usize) (runs : Slice (Array Std.Usize 4#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let run1 ← Slice.index_usize runs k1
    let i1 ← Array.index_usize run1 0#usize
    let o1 ← program.View.entry self.view i i1 entries
    match o1 with
    | none => ok (cont (iter1, out))
    | some e =>
      let i2 ← e * self.outer
      let i3 ← Array.index_usize run1 1#usize
      let i4 ← i2 + i3
      let i5 ← Array.index_usize run1 2#usize
      let i6 ← Array.index_usize run1 3#usize
      let out1 ← check.dots.add_run planes self.m i4 i5 i6 out
      ok (cont (iter1, out1))

/-- [seed_engine::check::dots::{seed_engine::check::dots::Side}::read]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.Side.read_loop
  (iter : core.ops.range.Range Std.Usize) (self : check.dots.Side)
  (planes : Slice Std.U64) (i : Std.Usize) (entries : Std.Usize)
  (runs : Slice (Array Std.Usize 4#usize)) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => check.dots.Side.read_loop.body self planes i entries
      runs iter1 out1)
    (iter, out)

/-- [seed_engine::check::dots::{seed_engine::check::dots::Side}::read]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.Side.read
  (self : check.dots.Side) (planes : Slice Std.U64) (i : Std.Usize)
  (entries : Std.Usize) (runs : Slice (Array Std.Usize 4#usize))
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let out1 ← core.slice.Slice.fill core.clone.CloneU64 out 0#u64
  let i1 := Slice.len runs
  check.dots.Side.read_loop { start := 0#usize, «end» := i1 } self planes i
    entries runs out1

/-- [seed_engine::check::dots::least]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.least (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  if a < b
  then ok a
  else ok b

/-- [seed_engine::check::dots::cut]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.cut_loop.body
  (outer : Std.Usize) (len : Std.Usize)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize)) (b : Std.Usize)
  (o : Std.Usize) (done1 : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.Usize 4#usize)) × Std.Usize ×
    Std.Usize × Std.Usize) (alloc.vec.Vec (Array Std.Usize 4#usize)))
  := do
  if done1 < len
  then
    let i ← outer - o
    let i1 ← len - done1
    let here ← check.dots.least i i1
    let runs1 ←
      alloc.vec.Vec.push runs (Array.make 4#usize [ b, o, here, done1 ] : Array
        Std.Usize 4#usize)
    let b1 ← b + 1#usize
    let done2 ← done1 + here
    ok (cont (runs1, b1, 0#usize, done2))
  else ok (done runs)

/-- [seed_engine::check::dots::cut]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.cut_loop
  (outer : Std.Usize) (len : Std.Usize)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize)) (b : Std.Usize)
  (o : Std.Usize) (done1 : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 4#usize))
  := do
  loop
    (fun (runs1, b1, o1, done2) => check.dots.cut_loop.body outer len runs1 b1
      o1 done2)
    (runs, b, o, done1)

/-- [seed_engine::check::dots::cut]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.cut
  (outer : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 4#usize))
  := do
  let b ← «from» / outer
  let o ← «from» % outer
  let runs1 ← alloc.vec.Vec.clear Global runs
  check.dots.cut_loop outer len runs1 b o 0#usize

/-- [seed_engine::check::dots::many]: loop body 2:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.many_loop0_loop0_loop0.body
  (side : check.dots.Side) (planes : Slice Std.U64) (m : Std.Usize)
  (v : program.View) (i : Std.Usize) (entries : Std.Usize)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize)) (q : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (low : Array k.K 64#usize)
  (high : Array k.K 64#usize) (words : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize)
    × (Array k.K 64#usize) × (Array Std.U64 8#usize)) ((Array k.K 64#usize) ×
    (Array k.K 64#usize) × (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high, words))
  | some i1 =>
    let i2 ← 64#usize * q
    let i3 ← i2 + i1
    let s := alloc.vec.Vec.deref runs
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) words
        { «end» := side.m }
    let s2 ←
      check.dots.Side.read { m, view := v, outer := i } planes i3 entries s s1
    let words1 := index_mut_back s2
    let i4 ← Array.index_usize words1 0#usize
    let i5 ← Array.index_usize words1 1#usize
    let i6 ← Array.index_usize words1 2#usize
    let i7 ← Array.index_usize words1 3#usize
    let a ←
      Array.update low i1 (Array.make 4#usize [ i4, i5, i6, i7 ] : Array
        Std.U64 4#usize)
    let i8 ← Array.index_usize words1 4#usize
    let i9 ← Array.index_usize words1 5#usize
    let i10 ← Array.index_usize words1 6#usize
    let i11 ← Array.index_usize words1 7#usize
    let a1 ←
      Array.update high i1 (Array.make 4#usize [ i8, i9, i10, i11 ] : Array
        Std.U64 4#usize)
    ok (cont (iter1, a, a1, words1))

/-- [seed_engine::check::dots::many]: loop 2:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.many_loop0_loop0_loop0
  (side : check.dots.Side) (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) (m : Std.Usize) (v : program.View) (i : Std.Usize)
  (low : Array k.K 64#usize) (high : Array k.K 64#usize) (entries : Std.Usize)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize))
  (words : Array Std.U64 8#usize) (q : Std.Usize) :
  Result ((Array k.K 64#usize) × (Array k.K 64#usize) × (Array Std.U64
    8#usize))
  := do
  loop
    (fun (iter1, low1, high1, words1) => check.dots.many_loop0_loop0_loop0.body
      side planes m v i entries runs q iter1 low1 high1 words1)
    (iter, low, high, words)

/-- [seed_engine::check::dots::many]: loop body 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.many_loop0_loop0.body
  (side : check.dots.Side) (planes : Slice Std.U64) (m : Std.Usize)
  (v : program.View) (i : Std.Usize) (cols : Std.Usize) (entries : Std.Usize)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize))
  (iter : core.ops.range.Range Std.Usize) (low : Array k.K 64#usize)
  (high : Array k.K 64#usize) (turned : Array k.K 64#usize)
  (parts : Array k.K 512#usize) (words : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize)
    × (Array k.K 64#usize) × (Array k.K 64#usize) × (Array k.K 512#usize) ×
    (Array Std.U64 8#usize)) ((Array k.K 64#usize) × (Array k.K 64#usize) ×
    (Array k.K 64#usize) × (Array k.K 512#usize) × (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high, turned, parts, words))
  | some q =>
    let i1 ← 64#usize * q
    let i2 ← cols - i1
    let len ← check.dots.least i2 64#usize
    let (low1, high1, words1) ←
      check.dots.many_loop0_loop0_loop0 side { start := 0#usize, «end» := len }
        planes m v i low high entries runs words q
    let i3 ← check.dots.least side.m 4#usize
    let (low2, turned1, parts1) ←
      check.dots.turn low1 len turned (0#usize, i3, q) parts
    if side.m > 4#usize
    then
      let (high2, turned2, parts2) ←
        check.dots.turn high1 len turned1 (4#usize, 4#usize, q) parts1
      ok (cont (iter1, low2, high2, turned2, parts2, words1))
    else ok (cont (iter1, low2, high1, turned1, parts1, words1))

/-- [seed_engine::check::dots::many]: loop 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.many_loop0_loop0
  (side : check.dots.Side) (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) (m : Std.Usize) (v : program.View) (i : Std.Usize)
  (cols : Std.Usize) (low : Array k.K 64#usize) (high : Array k.K 64#usize)
  (turned : Array k.K 64#usize) (parts : Array k.K 512#usize)
  (entries : Std.Usize) (runs : alloc.vec.Vec (Array Std.Usize 4#usize))
  (words : Array Std.U64 8#usize) :
  Result ((Array k.K 64#usize) × (Array k.K 64#usize) × (Array k.K 64#usize) ×
    (Array k.K 512#usize) × (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, low1, high1, turned1, parts1, words1) =>
      check.dots.many_loop0_loop0.body side planes m v i cols entries runs
      iter1 low1 high1 turned1 parts1 words1)
    (iter, low, high, turned, parts, words)

/-- [seed_engine::check::dots::many]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.many_loop0.body
  (side : check.dots.Side) (planes : Slice Std.U64) (m : Std.Usize)
  (v : program.View) (i : Std.Usize) (cols : Std.Usize) (count : Std.Usize)
  (z : Array k.K 8#usize) (entries : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec k.K)
  (low : Array k.K 64#usize) (high : Array k.K 64#usize)
  (turned : Array k.K 64#usize) (parts : Array k.K 512#usize)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize))
  (words : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    (Array k.K 64#usize) × (Array k.K 64#usize) × (Array k.K 64#usize) × (Array
    k.K 512#usize) × (alloc.vec.Vec (Array Std.Usize 4#usize)) × (Array Std.U64
    8#usize)) ((alloc.vec.Vec k.K) × (Array k.K 64#usize) × (Array k.K
    64#usize) × (Array k.K 64#usize) × (Array k.K 512#usize) × (Array Std.U64
    8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, low, high, turned, parts, words))
  | some block =>
    let i1 ← 64#usize * block
    let i2 ← count - i1
    let here ← check.dots.least i2 64#usize
    let i3 ← 64#usize * block
    let runs1 ← check.dots.cut i i3 here runs
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) parts
        { «end» := 64#usize }
    let s1 ← core.slice.Slice.fill k.K.Insts.CoreCloneClone s k.K.ZERO
    let i4 ← core.num.Usize.div_ceil cols 64#usize
    let parts1 := index_mut_back s1
    let (low1, high1, turned1, parts2, words1) ←
      check.dots.many_loop0_loop0 side { start := 0#usize, «end» := i4 } planes
        m v i cols low high turned parts1 entries runs1 words
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut parts2)
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) z
        { «end» := side.m }
    let s4 ←
      clmul.mix (clmul.Element.Blanket k.K.Insts.CoreConvertAsRefArrayU644
        k.K.Insts.CoreConvertAsMutArrayU644) s2 s3 64#usize here
    let parts3 := to_slice_mut_back s4
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) parts3
        { «end» := here }
    let out1 ← alloc.vec.Vec.extend_from_slice k.K.Insts.CoreCloneClone out s5
    ok (cont (iter1, out1, low1, high1, turned1, parts3, runs1, words1))

/-- [seed_engine::check::dots::many]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.many_loop0
  (side : check.dots.Side) (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) (m : Std.Usize) (v : program.View) (i : Std.Usize)
  (cols : Std.Usize) (count : Std.Usize) (z : Array k.K 8#usize)
  (out : alloc.vec.Vec k.K) (low : Array k.K 64#usize)
  (high : Array k.K 64#usize) (turned : Array k.K 64#usize)
  (parts : Array k.K 512#usize) (entries : Std.Usize)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize))
  (words : Array Std.U64 8#usize) :
  Result ((alloc.vec.Vec k.K) × (Array k.K 64#usize) × (Array k.K 64#usize) ×
    (Array k.K 64#usize) × (Array k.K 512#usize) × (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1, low1, high1, turned1, parts1, runs1, words1) =>
      check.dots.many_loop0.body side planes m v i cols count z entries iter1
      out1 low1 high1 turned1 parts1 runs1 words1)
    (iter, out, low, high, turned, parts, runs, words)

/-- [seed_engine::check::dots::many]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.many
  (planes : Slice Std.U64) (side : check.dots.Side) (cols : Std.Usize)
  (count : Std.Usize) (z : Array k.K 8#usize) (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  let low := Array.repeat 64#usize k.K.ZERO
  let high := Array.repeat 64#usize k.K.ZERO
  let turned := Array.repeat 64#usize k.K.ZERO
  let parts := Array.repeat 512#usize k.K.ZERO
  let entries ← check.dots.Side.entries side planes
  let runs := alloc.vec.Vec.with_capacity (Array Std.Usize 4#usize) 64#usize
  let words := Array.repeat 8#usize 0#u64
  let i ← core.num.Usize.div_ceil count 64#usize
  let (out1, low1, high1, turned1, parts1, words1) ←
    check.dots.many_loop0 side { start := 0#usize, «end» := i } planes 
      side.m side.view side.outer cols count z out low high turned parts
      entries runs words
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) low1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) high1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) turned1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      k.K.Insts.ZeroizeDefaultIsZeroes) parts1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) words1
  ok out1

/-- [seed_engine::check::dots::few]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.few_loop.body
  (m : Std.Usize) (z : Array k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize) (factors : Array k.K 8#usize)
  (power : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 8#usize) ×
    k.K) (Array k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some i =>
    let i1 ← i % m
    let k1 ← Array.index_usize z i1
    let k2 ← k.K.times power k1
    let (_, index_mut_back) ← Array.index_mut_usize factors i
    let i2 ← i + 1#usize
    let i3 ← i2 % m
    if i3 = 0#usize
    then
      let power1 ← k.K.times power k.K.GENERATOR
      let a := index_mut_back k2
      ok (cont (iter1, a, power1))
    else let a := index_mut_back k2
         ok (cont (iter1, a, power))

/-- [seed_engine::check::dots::few]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.few_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (z : Array k.K 8#usize) (factors : Array k.K 8#usize) (power : k.K) :
  Result (Array k.K 8#usize)
  := do
  loop
    (fun (iter1, factors1, power1) => check.dots.few_loop.body m z iter1
      factors1 power1)
    (iter, factors, power)

/-- [seed_engine::check::dots::few]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.few
  (m : Std.Usize) (cols : Std.Usize) (z : Array k.K 8#usize) :
  Result (Array k.K 8#usize)
  := do
  let factors := Array.repeat 8#usize k.K.ZERO
  let i ← cols * m
  check.dots.few_loop { start := 0#usize, «end» := i } m z factors k.K.ONE

/-- [seed_engine::check::dots::kept]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.kept (x : k.K) (mask : Std.U64) : Result k.K := do
  let i ← Array.index_usize x 0#usize
  let i1 ← lift (i &&& mask)
  let i2 ← Array.index_usize x 1#usize
  let i3 ← lift (i2 &&& mask)
  let i4 ← Array.index_usize x 2#usize
  let i5 ← lift (i4 &&& mask)
  let i6 ← Array.index_usize x 3#usize
  let i7 ← lift (i6 &&& mask)
  ok (Array.make 4#usize [ i1, i3, i5, i7 ])

/-- [seed_engine::check::dots::masked]: loop body 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.masked_loop0_loop0.body
  (a : Std.Usize) (bits : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (masks : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some k1 =>
    let i ← Slice.index_usize bits k1
    let i1 ← i >>> a
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← core.num.U64.wrapping_neg i2
    let a1 ← Array.update masks k1 i3
    ok (cont (iter1, a1))

/-- [seed_engine::check::dots::masked]: loop 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.masked_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize)
  (bits : Slice Std.U64) (masks : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, masks1) => check.dots.masked_loop0_loop0.body a bits iter1
      masks1)
    (iter, masks)

/-- [seed_engine::check::dots::masked]: loop body 2:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.masked_loop0_loop1.body
  (these : Slice k.K) (masks : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k1 =>
    let k2 ← Slice.index_usize these k1
    let i ← Array.index_usize masks k1
    let k3 ← check.dots.kept k2 i
    let sum1 ← k.K.plus sum k3
    ok (cont (iter1, sum1))

/-- [seed_engine::check::dots::masked]: loop 2:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.masked_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : k.K) (these : Slice k.K)
  (masks : Array Std.U64 8#usize) :
  Result k.K
  := do
  loop
    (fun (iter1, sum1) => check.dots.masked_loop0_loop1.body these masks iter1
      sum1)
    (iter, sum)

/-- [seed_engine::check::dots::masked]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.masked_loop0.body
  (factors : Slice k.K) (words : Slice Std.U64) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← check.dots.RUN * i
    let i2 ← i + 1#usize
    let i3 ← check.dots.RUN * i2
    let these ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        k.K) factors { start := i1, «end» := i3 }
    let i4 ← check.dots.RUN * i
    let i5 ← i + 1#usize
    let i6 ← check.dots.RUN * i5
    let bits ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) words { start := i4, «end» := i6 }
    let masks := Array.repeat 8#usize 0#u64
    let masks1 ←
      check.dots.masked_loop0_loop0
        { start := 0#usize, «end» := check.dots.RUN } a bits masks
    let masks2 ← core.hint.black_box masks1
    let sum1 ←
      check.dots.masked_loop0_loop1
        { start := 0#usize, «end» := check.dots.RUN } sum these masks2
    ok (cont (iter1, sum1))

/-- [seed_engine::check::dots::masked]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.masked_loop0
  (iter : core.ops.range.Range Std.Usize) (factors : Slice k.K)
  (words : Slice Std.U64) (a : Std.Usize) (sum : k.K) :
  Result k.K
  := do
  loop
    (fun (iter1, sum1) => check.dots.masked_loop0.body factors words a iter1
      sum1)
    (iter, sum)

/-- [seed_engine::check::dots::masked]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.masked
  (factors : Slice k.K) (words : Slice Std.U64) (a : Std.Usize) :
  Result k.K
  := do
  let i := Slice.len words
  let i1 ← i / check.dots.RUN
  check.dots.masked_loop0 { start := 0#usize, «end» := i1 } factors words a
    k.K.ZERO

/-- [seed_engine::check::dots::weighed]: loop body 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.weighed_loop0_loop0.body
  (side : check.dots.Side) (planes : Slice Std.U64) (m : Std.Usize)
  (v : program.View) (i : Std.Usize) (entries : Std.Usize)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize))
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i1 =>
    let s := alloc.vec.Vec.deref runs
    let i2 ← i1 * side.m
    let i3 ← i1 + 1#usize
    let i4 ← i3 * side.m
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) words { start := i2, «end» := i4 }
    let s2 ←
      check.dots.Side.read { m, view := v, outer := i } planes i1 entries s s1
    let words1 := index_mut_back s2
    ok (cont (iter1, words1))

/-- [seed_engine::check::dots::weighed]: loop 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.weighed_loop0_loop0
  (side : check.dots.Side) (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) (m : Std.Usize) (v : program.View) (i : Std.Usize)
  (entries : Std.Usize) (runs : alloc.vec.Vec (Array Std.Usize 4#usize))
  (words : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words1) => check.dots.weighed_loop0_loop0.body side planes m v
      i entries runs iter1 words1)
    (iter, words)

/-- [seed_engine::check::dots::weighed]: loop body 2:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.weighed_loop0_loop1.body
  (i : Std.Usize) (factors : Slice k.K) (each : Std.Usize)
  (words : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) (o : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    Std.Usize) (alloc.vec.Vec k.K))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some a =>
    let i1 ← o * each
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice k.K) factors
        { start := i1 }
    let s1 := alloc.vec.Vec.deref words
    let k1 ← check.dots.masked s s1 a
    let out1 ← alloc.vec.Vec.push out k1
    let i2 ← o + 1#usize
    if i2 = i
    then ok (cont (iter1, out1, 0#usize))
    else let o2 ← o + 1#usize
         ok (cont (iter1, out1, o2))

/-- [seed_engine::check::dots::weighed]: loop 2:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.weighed_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (factors : Slice k.K)
  (each : Std.Usize) (out : alloc.vec.Vec k.K) (words : alloc.vec.Vec Std.U64)
  (o : Std.Usize) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1, o1) => check.dots.weighed_loop0_loop1.body i factors
      each words iter1 out1 o1)
    (iter, out, o)

/-- [seed_engine::check::dots::weighed]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.weighed_loop0.body
  (side : check.dots.Side) (planes : Slice Std.U64) (m : Std.Usize)
  (v : program.View) (i : Std.Usize) (rows : Std.Usize) (count : Std.Usize)
  (factors : Slice k.K) (each : Std.Usize) (entries : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec k.K)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize))
  (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec (Array Std.Usize 4#usize)) × (alloc.vec.Vec Std.U64))
    ((alloc.vec.Vec k.K) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, words))
  | some block =>
    let i1 ← 64#usize * block
    let i2 ← count - i1
    let here ← check.dots.least i2 64#usize
    let i3 ← 64#usize * block
    let runs1 ← check.dots.cut i i3 here runs
    let words1 ←
      check.dots.weighed_loop0_loop0 side { start := 0#usize, «end» := rows }
        planes m v i entries runs1 words
    let i4 ← 64#usize * block
    let o1 ← i4 % i
    let out1 ←
      check.dots.weighed_loop0_loop1 { start := 0#usize, «end» := here } i
        factors each out words1 o1
    ok (cont (iter1, out1, runs1, words1))

/-- [seed_engine::check::dots::weighed]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.weighed_loop0
  (side : check.dots.Side) (iter : core.ops.range.Range Std.Usize)
  (planes : Slice Std.U64) (m : Std.Usize) (v : program.View) (i : Std.Usize)
  (rows : Std.Usize) (count : Std.Usize) (factors : Slice k.K)
  (each : Std.Usize) (out : alloc.vec.Vec k.K) (entries : Std.Usize)
  (runs : alloc.vec.Vec (Array Std.Usize 4#usize))
  (words : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec k.K) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1, runs1, words1) => check.dots.weighed_loop0.body side
      planes m v i rows count factors each entries iter1 out1 runs1 words1)
    (iter, out, runs, words)

/-- [seed_engine::check::dots::weighed]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.weighed
  (planes : Slice Std.U64) (side : check.dots.Side)
  (p : (Std.Usize × Std.Usize)) (factors : Slice k.K) (each : Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  let (rows, count) := p
  let entries ← check.dots.Side.entries side planes
  let runs := alloc.vec.Vec.with_capacity (Array Std.Usize 4#usize) 64#usize
  let i ← rows * side.m
  let i1 ← core.num.Usize.div_ceil i check.dots.RUN
  let i2 ← check.dots.RUN * i1
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 ← core.num.Usize.div_ceil count 64#usize
  let (out1, words1) ←
    check.dots.weighed_loop0 side { start := 0#usize, «end» := i3 } planes
      side.m side.view side.outer rows count factors each out entries runs
      words
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) words1
  ok out1

/-- [seed_engine::check::dots::packed]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.packed
  (planes : Slice Std.U64) (side : check.dots.Side) (cols : Std.Usize)
  (count : Std.Usize) (z : Array k.K 8#usize) (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  let i ← cols * side.m
  if i <= check.dots.RUN
  then
    let a ← check.dots.few side.m cols z
    let s ← lift (Array.to_slice a)
    check.dots.weighed planes side (cols, count) s 0#usize out
  else check.dots.many planes side cols count z out

/-- [seed_engine::check::dots::bits]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.bits
  (plan : program.Plan) (store1 : store.Store) (line : program.Line)
  (w : Slice k.K) (x : alloc.vec.Vec k.K) (y : alloc.vec.Vec k.K) :
  Result (k.K × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K))
  := do
  match line.dot with
  | none => ok (k.K.ZERO, x, y)
  | some d =>
    let p ← program.Dot.checked d 256#usize
    let e ← keys.Terms.small plan.terms
    let (d1, own) := p
    let z ← k.K.powers e
    let factors ← check.dots.factors w z e.m d1.rows d.outer
    let d2 ← store.Store.point store1 d1.left.wire
    let s ← store.Data.words d2
    let i ← d1.inner * d.outer
    let s1 := alloc.vec.Vec.deref factors
    let i1 ← d1.rows * e.m
    let x1 ←
      check.dots.weighed s { m := e.m, view := d1.left, outer := d.outer }
        (d1.rows, i) s1 i1 x
    let d3 ← store.Store.point store1 d1.right.wire
    let s2 ← store.Data.words d3
    let i2 ← d1.inner * d.outer
    let y1 ←
      check.dots.packed s2 { m := e.m, view := d1.right, outer := d.outer }
        d1.cols i2 z y
    let plain ← check.dots.plain_bits store1 line e.m
    let i3 ← d1.rows * d.outer
    let rows := alloc.vec.Vec.with_capacity k.K i3
    let s3 := alloc.vec.Vec.deref plain
    let i4 ← d1.rows * d.outer
    let rows1 ←
      check.dots.packed s3 { m := e.m, view := own, outer := d.outer } 
        d1.cols i4 z rows
    let i5 := alloc.vec.Vec.len rows1
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K) w { «end» := i5 }
    let s5 := alloc.vec.Vec.deref rows1
    let out ← k.K.dot s4 s5
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) plain
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        k.K.Insts.ZeroizeDefaultIsZeroes) rows1
    ok (out, x1, y1)

/-- [seed_engine::check::bits::{impl seed_engine::check::Big for seed_engine::k::K}::joined]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckBig.joined
  (plan : program.Plan) (store1 : store.Store) (line : program.Line)
  (w : Slice k.K) (x : alloc.vec.Vec k.K) (y : alloc.vec.Vec k.K) :
  Result (k.K × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K))
  := do
  check.dots.bits plan store1 line w x y

/-- [seed_engine::check::bits::{impl seed_engine::check::Big for seed_engine::k::K}::rows]:
    Source: 'seed-engine/src/check/bits.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineCheckBig.rows
  (plan : program.Plan) (store1 : store.Store) (line : program.Line)
  (weights : Slice k.K) (products : Bool) :
  Result k.K
  := do
  let s ← keys.Terms.small plan.terms
  match s.m.val with
  | 2 => check.bits.rows 2#usize plan store1 line weights products
  | 4 => check.bits.rows 4#usize plan store1 line weights products
  | _ => check.bits.rows 8#usize plan store1 line weights products

/-- [seed_engine::check::bits::{impl seed_engine::check::Big for seed_engine::k::K}::PACK]
    Source: 'seed-engine/src/check/bits.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.k.K.Insts.Seed_engineCheckBig.PACK : Std.Usize := 256#usize

/-- Trait implementation: [seed_engine::check::bits::{impl seed_engine::check::Big for seed_engine::k::K}]
    Source: 'seed-engine/src/check/bits.rs' -/
@[reducible]
impl_def k.K.Insts.Seed_engineCheckBig : check.Big k.K := {
  PACK := ok k.K.Insts.Seed_engineCheckBig.PACK
  WholeInst := k.K.Insts.Seed_engineCheckWhole
  rows := k.K.Insts.Seed_engineCheckBig.rows
  joined := k.K.Insts.Seed_engineCheckBig.joined
  star := check.Big.star.default
  lower := check.Big.lower.default
  starred := check.Big.starred.default
  pairs := check.Big.pairs.default k.K.Insts.Seed_engineCheckBig
  cross := k.K.Insts.Seed_engineCheckBig.cross
  fold := k.K.Insts.Seed_engineCheckBig.fold
  second := k.K.Insts.Seed_engineCheckBig.second
}

/-- [seed_engine::check::dots::columns]: loop body 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.columns_loop0_loop0.body
  (laid : Slice Std.U32) (len : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 26#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    26#usize)) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some c =>
    let i ← c * len
    let i1 ← i + n
    let i2 ← Slice.index_usize laid i1
    let a ← Array.update x c i2
    ok (cont (iter1, a))

/-- [seed_engine::check::dots::columns]: loop 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.columns_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (laid : Slice Std.U32)
  (len : Std.Usize) (n : Std.Usize) (x : Array Std.U32 26#usize) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, x1) => check.dots.columns_loop0_loop0.body laid len n iter1
      x1)
    (iter, x)

/-- [seed_engine::check::dots::columns]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.columns_loop0.body
  (laid : Slice Std.U32) (cols : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P))
    (alloc.vec.Vec fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let x := Array.repeat 26#usize 0#u32
    let x1 ←
      check.dots.columns_loop0_loop0 { start := 0#usize, «end» := cols } laid
        len n x
    let out1 ← alloc.vec.Vec.push out x1
    ok (cont (iter1, out1))

/-- [seed_engine::check::dots::columns]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.columns_loop0
  (iter : core.ops.range.Range Std.Usize) (laid : Slice Std.U32)
  (cols : Std.Usize) (out : alloc.vec.Vec fp.P) (len : Std.Usize) :
  Result (alloc.vec.Vec fp.P)
  := do
  loop
    (fun (iter1, out1) => check.dots.columns_loop0.body laid cols len iter1
      out1)
    (iter, out)

/-- [seed_engine::check::dots::columns]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.columns
  (laid : Slice Std.U32) (cols : Std.Usize) (out : alloc.vec.Vec fp.P) :
  Result (alloc.vec.Vec fp.P)
  := do
  let i := Slice.len laid
  let len ← i / cols
  check.dots.columns_loop0 { start := 0#usize, «end» := len } laid cols out len

/-- [seed_engine::check::dots::add_scaled]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.add_scaled_loop.body
  (a : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U32 26#usize) (weight : fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    26#usize) × fp.P) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k1 =>
    let i ← Array.index_usize sum k1
    let i1 ← Array.index_usize weight k1
    let i2 ← lift (core.num.U32.wrapping_mul a i1)
    let i3 ← lift (core.num.U32.wrapping_add i i2)
    let a1 ← Array.update sum k1 i3
    ok (cont (iter1, a1, weight))

/-- [seed_engine::check::dots::add_scaled]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 26#usize)
  (a : Std.U32) (weight : fp.P) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, sum1, weight1) => check.dots.add_scaled_loop.body a iter1 sum1
      weight1)
    (iter, sum, weight)

/-- [seed_engine::check::dots::add_scaled]:
    Source: 'seed-engine/src/check/dots.rs' -/
@[reducible]
def _root_.seed_engine.check.dots.add_scaled
  (sum : Array Std.U32 26#usize) (a : Std.U32) (weight : fp.P) :
  Result (Array Std.U32 26#usize)
  := do
  check.dots.add_scaled_loop { start := 0#usize, «end» := fp.DEGREE } sum a
    weight

/-- [seed_engine::check::dots::reduce_all]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.reduce_all_loop.body
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 26#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    26#usize)) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k1 =>
    let i ← Array.index_usize sum k1
    let i1 ← fp.reduce i
    let a ← Array.update sum k1 i1
    ok (cont (iter1, a))

/-- [seed_engine::check::dots::reduce_all]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.reduce_all_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 26#usize) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, sum1) => check.dots.reduce_all_loop.body iter1 sum1)
    (iter, sum)

/-- [seed_engine::check::dots::reduce_all]:
    Source: 'seed-engine/src/check/dots.rs' -/
@[reducible]
def _root_.seed_engine.check.dots.reduce_all
  (sum : Array Std.U32 26#usize) : Result (Array Std.U32 26#usize) := do
  check.dots.reduce_all_loop { start := 0#usize, «end» := fp.DEGREE } sum

/-- [seed_engine::check::dots::scaled]: loop body 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.scaled_loop0_loop0.body
  (laid : Slice Std.U32) (i : Std.Usize) (i1 : Std.Usize) (w : Slice fp.P)
  (len : Std.Usize) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U32 26#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    26#usize)) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let i2 ← r * len
    let i3 ← i2 + n
    let i4 ← Slice.index_usize laid i3
    let i5 ← r * i
    let i6 ← n % i
    let i7 ← i5 + i6
    let p ← Slice.index_usize w i7
    let sum1 ← check.dots.add_scaled sum i4 p
    let i8 ← r + 1#usize
    let i9 ← i8 % fp.ROOM
    if i9 = 0#usize
    then let sum2 ← check.dots.reduce_all sum1
         ok (cont (iter1, sum2))
    else
      let i10 ← r + 1#usize
      if i10 = i1
      then let sum2 ← check.dots.reduce_all sum1
           ok (cont (iter1, sum2))
      else ok (cont (iter1, sum1))

/-- [seed_engine::check::dots::scaled]: loop 1:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.scaled_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (laid : Slice Std.U32)
  (i : Std.Usize) (i1 : Std.Usize) (w : Slice fp.P) (len : Std.Usize)
  (n : Std.Usize) (sum : Array Std.U32 26#usize) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, sum1) => check.dots.scaled_loop0_loop0.body laid i i1 w len n
      iter1 sum1)
    (iter, sum)

/-- [seed_engine::check::dots::scaled]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.scaled_loop0.body
  (laid : Slice Std.U32) (i : Std.Usize) (i1 : Std.Usize) (w : Slice fp.P)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P))
    (alloc.vec.Vec fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let sum := Array.repeat 26#usize 0#u32
    let sum1 ←
      check.dots.scaled_loop0_loop0 { start := 0#usize, «end» := i1 } laid i i1
        w len n sum
    let out1 ← alloc.vec.Vec.push out sum1
    ok (cont (iter1, out1))

/-- [seed_engine::check::dots::scaled]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.scaled_loop0
  (iter : core.ops.range.Range Std.Usize) (laid : Slice Std.U32)
  (i : Std.Usize) (i1 : Std.Usize) (w : Slice fp.P) (out : alloc.vec.Vec fp.P)
  (len : Std.Usize) :
  Result (alloc.vec.Vec fp.P)
  := do
  loop
    (fun (iter1, out1) => check.dots.scaled_loop0.body laid i i1 w len iter1
      out1)
    (iter, out)

/-- [seed_engine::check::dots::scaled]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.scaled
  (laid : Slice Std.U32) (d : program.Dot) (w : Slice fp.P)
  (out : alloc.vec.Vec fp.P) :
  Result (alloc.vec.Vec fp.P)
  := do
  let len ← d.inner * d.outer
  check.dots.scaled_loop0 { start := 0#usize, «end» := len } laid d.outer
    d.rows w out len

/-- [seed_engine::check::dots::take_off]: loop body 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.dots.take_off_loop.body
  (less : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize less i
    let i3 ← fp.sub i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::check::dots::take_off]: loop 0:
    Source: 'seed-engine/src/check/dots.rs' -/
@[rust_loop]
def _root_.seed_engine.check.dots.take_off_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (less : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => check.dots.take_off_loop.body less iter1 x1)
    (iter, x)

/-- [seed_engine::check::dots::take_off]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.take_off
  (x : Slice Std.U32) (less : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len less
  check.dots.take_off_loop { start := 0#usize, «end» := i } x less

/-- [seed_engine::check::dots::plain_shorts]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.plain_shorts
  (store1 : store.Store) (line : program.Line) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 line.count
  let out1 ←
    match line.form.linear with
    | none => ok out
    | some a =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let d ← store.Store.point store1 a
      let s1 ← store.Data.residues d
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
      ok (deref_mut_back s2)
  match line.public with
  | none =>
    match line.wire with
    | none => ok out1
    | some a =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
      let d ← store.Store.point store1 a
      let s1 ← store.Data.residues d
      let s2 ← check.dots.take_off s s1
      ok (deref_mut_back s2)
  | some a =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
    let d ← store.Store.public store1 a
    let s1 ← store.Data.residues d
    let s2 ← check.dots.take_off s s1
    ok (deref_mut_back s2)

/-- [seed_engine::check::dots::shorts]:
    Source: 'seed-engine/src/check/dots.rs' -/
def _root_.seed_engine.check.dots.shorts
  (store1 : store.Store) (line : program.Line) (w : Slice fp.P)
  (x : alloc.vec.Vec fp.P) (y : alloc.vec.Vec fp.P) :
  Result (fp.P × (alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.P))
  := do
  match line.dot with
  | none => ok (fp.P.ZERO, x, y)
  | some d =>
    let (d1, own) ← program.Dot.checked d fp.DEGREE
    let d2 ← store.Store.point store1 d1.left.wire
    let s ← store.Data.residues d2
    let z ← terms.dot.side s d1.left d1.rows d1
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v
    let x1 ← check.dots.scaled s1 d1 w x
    let d3 ← store.Store.point store1 d1.right.wire
    let s2 ← store.Data.residues d3
    let z1 ← terms.dot.side s2 d1.right d1.cols d1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let s3 := alloc.vec.Vec.deref v1
    let y1 ← check.dots.columns s3 d1.cols y
    let plain ← check.dots.plain_shorts store1 line
    let i ← d1.rows * d1.outer
    let rows := alloc.vec.Vec.with_capacity fp.P i
    let s4 := alloc.vec.Vec.deref plain
    let z2 ← terms.dot.side s4 own d1.cols { d1 with inner := d1.rows }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z2
    let s5 := alloc.vec.Vec.deref v2
    let rows1 ← check.dots.columns s5 d1.cols rows
    let i1 := alloc.vec.Vec.len rows1
    let s6 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice fp.P) w { «end» := i1 }
    let s7 := alloc.vec.Vec.deref rows1
    let out ← fp.P.dot s6 s7
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) plain
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fp.P.Insts.ZeroizeDefaultIsZeroes) rows1
    ok (out, x1, y1)

/-- [seed_engine::check::large::weight]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.large.weight_loop.body
  (i : Std.Usize) («at» : large.Six) (iter : core.ops.range.Range Std.Usize)
  («over» : large.Six) (under : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six × Std.U64)
    (large.Six × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («over», under))
  | some m =>
    if m != i
    then
      let i1 ← lift (UScalar.cast .U64 m)
      let s ← large.Six.embed i1
      let s1 ← large.Six.minus «at» s
      let over1 ← large.Six.times «over» s1
      let i2 ← lift (UScalar.cast .U64 i)
      let i3 ← lift (UScalar.cast .U64 m)
      let i4 ← large.sub i2 i3
      let under1 ← large.mul under i4
      ok (cont (iter1, over1, under1))
    else ok (cont (iter1, «over», under))

/-- [seed_engine::check::large::weight]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.check.large.weight_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) («at» : large.Six)
  («over» : large.Six) (under : Std.U64) :
  Result (large.Six × Std.U64)
  := do
  loop
    (fun (iter1, over1, under1) => check.large.weight_loop.body i «at» iter1
      over1 under1)
    (iter, «over», under)

/-- [seed_engine::check::large::weight]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.check.large.weight
  (n : Std.Usize) (i : Std.Usize) («at» : large.Six) : Result large.Six := do
  let «over» ← large.Six.embed 1#u64
  let (over1, under) ←
    check.large.weight_loop { start := 0#usize, «end» := n } i «at» «over» 1#u64
  let i1 ← large.inverse under
  large.Six.scale over1 i1

/-- [seed_engine::check::large::mixed]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.large.mixed_loop.body
  (v : Slice large.Six) (w : Slice large.Six) (size : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six) large.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let i1 ← m * size
    let i2 ← i1 + i
    let s ← Slice.index_usize v i2
    let s1 ← Slice.index_usize w m
    let s2 ← large.Six.times s s1
    let sum1 ← large.Six.plus sum s2
    ok (cont (iter1, sum1))

/-- [seed_engine::check::large::mixed]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.check.large.mixed_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice large.Six)
  (w : Slice large.Six) (size : Std.Usize) (i : Std.Usize) (sum : large.Six) :
  Result large.Six
  := do
  loop
    (fun (iter1, sum1) => check.large.mixed_loop.body v w size i iter1 sum1)
    (iter, sum)

/-- [seed_engine::check::large::mixed]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.check.large.mixed
  (v : Slice large.Six) (w : Slice large.Six) (size : Std.Usize)
  (i : Std.Usize) :
  Result large.Six
  := do
  let sum ← large.Six.Insts.CoreDefaultDefault.default
  let i1 := Slice.len w
  check.large.mixed_loop { start := 0#usize, «end» := i1 } v w size i sum

/-- [seed_engine::check::large::products]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.large.products_loop.body
  (w : Slice large.Six) (a : Slice Std.U64) (b : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec large.Six)
  (y : alloc.vec.Vec large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    large.Six) × (alloc.vec.Vec large.Six)) ((alloc.vec.Vec large.Six) ×
    (alloc.vec.Vec large.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some i =>
    let s ← Slice.index_usize w i
    let i1 ← Slice.index_usize a i
    let s1 ← large.Six.scale s i1
    let x1 ← alloc.vec.Vec.push x s1
    let i2 ← Slice.index_usize b i
    let s2 ← large.Six.embed i2
    let y1 ← alloc.vec.Vec.push y s2
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::large::products]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.check.large.products_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice large.Six)
  (a : Slice Std.U64) (b : Slice Std.U64) (x : alloc.vec.Vec large.Six)
  (y : alloc.vec.Vec large.Six) :
  Result ((alloc.vec.Vec large.Six) × (alloc.vec.Vec large.Six))
  := do
  loop
    (fun (iter1, x1, y1) => check.large.products_loop.body w a b iter1 x1 y1)
    (iter, x, y)

/-- [seed_engine::check::large::products]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.check.large.products
  (w : Slice large.Six) (a : Slice Std.U64) (b : Slice Std.U64)
  (x : alloc.vec.Vec large.Six) (y : alloc.vec.Vec large.Six) :
  Result ((alloc.vec.Vec large.Six) × (alloc.vec.Vec large.Six))
  := do
  let i := Slice.len w
  check.large.products_loop { start := 0#usize, «end» := i } w a b x y

/-- [seed_engine::check::large::meets]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.large.meets_loop.body
  (w : Slice large.Six) (left : Slice Std.U64) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six) large.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let s ← Slice.index_usize w i
    let i1 ← b % 256#usize
    let i2 ← b - i1
    let i3 ← b + i
    let i4 ← i3 % 256#usize
    let i5 ← i2 + i4
    let i6 ← Slice.index_usize left i5
    let term ← large.Six.scale s i6
    let i7 ← b % 256#usize
    let i8 ← i7 + i
    if i8 < 256#usize
    then let sum1 ← large.Six.plus sum term
         ok (cont (iter1, sum1))
    else let sum1 ← large.Six.minus sum term
         ok (cont (iter1, sum1))

/-- [seed_engine::check::large::meets]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.check.large.meets_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice large.Six)
  (left : Slice Std.U64) (b : Std.Usize) (sum : large.Six) :
  Result large.Six
  := do
  loop
    (fun (iter1, sum1) => check.large.meets_loop.body w left b iter1 sum1)
    (iter, sum)

/-- [seed_engine::check::large::meets]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.check.large.meets
  (w : Slice large.Six) (left : Slice Std.U64) (b : Std.Usize) :
  Result large.Six
  := do
  let sum ← large.Six.Insts.CoreDefaultDefault.default
  let i := Slice.len w
  check.large.meets_loop { start := 0#usize, «end» := i } w left b sum

/-- [seed_engine::check::large::star]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.large.star_loop.body
  (w : Slice large.Six) (left : Slice Std.U64) (right : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec large.Six)
  (y : alloc.vec.Vec large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    large.Six) × (alloc.vec.Vec large.Six)) ((alloc.vec.Vec large.Six) ×
    (alloc.vec.Vec large.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some b =>
    let s ← check.large.meets w left b
    let x1 ← alloc.vec.Vec.push x s
    let i ← Slice.index_usize right b
    let s1 ← large.Six.embed i
    let y1 ← alloc.vec.Vec.push y s1
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::large::star]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.check.large.star_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice large.Six)
  (left : Slice Std.U64) (right : Slice Std.U64) (x : alloc.vec.Vec large.Six)
  (y : alloc.vec.Vec large.Six) :
  Result ((alloc.vec.Vec large.Six) × (alloc.vec.Vec large.Six))
  := do
  loop
    (fun (iter1, x1, y1) => check.large.star_loop.body w left right iter1 x1
      y1)
    (iter, x, y)

/-- [seed_engine::check::large::star]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.check.large.star
  (w : Slice large.Six) (left : Slice Std.U64) (right : Slice Std.U64)
  (x : alloc.vec.Vec large.Six) (y : alloc.vec.Vec large.Six) :
  Result ((alloc.vec.Vec large.Six) × (alloc.vec.Vec large.Six))
  := do
  let i := Slice.len right
  check.large.star_loop { start := 0#usize, «end» := i } w left right x y

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::mix]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.mix_loop.body
  (w : Slice large.Six) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : Slice large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice large.Six))
    (Slice large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let s ← check.large.mixed v w size i
    let s1 ← Slice.update v i s
    ok (cont (iter1, s1))

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::mix]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.mix_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice large.Six)
  (w : Slice large.Six) (size : Std.Usize) :
  Result (Slice large.Six)
  := do
  loop
    (fun (iter1, v1) => large.Six.Insts.Seed_engineCheckWhole.mix_loop.body w
      size iter1 v1)
    (iter, v)

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::mix]:
    Source: 'seed-engine/src/check/large.rs' -/
@[reducible]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.mix
  (v : Slice large.Six) (w : Slice large.Six) (size : Std.Usize)
  (count : Std.Usize) :
  Result (Slice large.Six)
  := do
  large.Six.Insts.Seed_engineCheckWhole.mix_loop
    { start := 0#usize, «end» := count } v w size

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::wrap]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.wrap
  (v : alloc.vec.Vec large.Six) : Result store.Data := do
  ok (store.Data.Large v)

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::of]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.of
  (data : store.Data) : Result (Slice large.Six) := do
  store.Data.large data

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::dot]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.dot_loop.body
  (a : Slice large.Six) (b : Slice large.Six)
  (iter : core.ops.range.Range Std.Usize) (out : large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six) large.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← Slice.index_usize a i
    let s1 ← Slice.index_usize b i
    let s2 ← large.Six.times s s1
    let out1 ← large.Six.plus out s2
    ok (cont (iter1, out1))

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::dot]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice large.Six)
  (b : Slice large.Six) (out : large.Six) :
  Result large.Six
  := do
  loop
    (fun (iter1, out1) => large.Six.Insts.Seed_engineCheckWhole.dot_loop.body a
      b iter1 out1)
    (iter, out)

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::dot]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.dot
  (a : Slice large.Six) (b : Slice large.Six) : Result large.Six := do
  let out ← large.Six.Insts.CoreDefaultDefault.default
  let i := Slice.len a
  large.Six.Insts.Seed_engineCheckWhole.dot_loop
    { start := 0#usize, «end» := i } a b out

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::basis]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.basis_loop.body
  (n : Std.Usize) («at» : large.Six) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    large.Six)) (alloc.vec.Vec large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← check.large.weight n i «at»
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, out1))

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::basis]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.basis_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) («at» : large.Six)
  (out : alloc.vec.Vec large.Six) :
  Result (alloc.vec.Vec large.Six)
  := do
  loop
    (fun (iter1, out1) => large.Six.Insts.Seed_engineCheckWhole.basis_loop.body
      n «at» iter1 out1)
    (iter, out)

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::basis]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.basis
  (n : Std.Usize) («at» : large.Six) : Result (alloc.vec.Vec large.Six) := do
  let out := alloc.vec.Vec.with_capacity large.Six n
  large.Six.Insts.Seed_engineCheckWhole.basis_loop
    { start := 0#usize, «end» := n } n «at» out

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::is_node]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.is_node
  (self : large.Six) : Result Bool := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize self 1#usize
  let i2 ← Array.index_usize self 2#usize
  let i3 ← lift (i1 ||| i2)
  let i4 ← Array.index_usize self 3#usize
  let i5 ← lift (i3 ||| i4)
  let i6 ← Array.index_usize self 4#usize
  let i7 ← lift (i5 ||| i6)
  let i8 ← Array.index_usize self 5#usize
  let i9 ← lift (i7 ||| i8)
  ok ((i < 15#u64) && (i9 = 0#u64))

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::node]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.node
  (m : Std.Usize) : Result large.Six := do
  let i ← lift (UScalar.cast .U64 m)
  large.Six.embed i

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::draw_many]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.draw_many_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec large.Six)) (mldsa.keccak.Stream × (alloc.vec.Vec
    large.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some _ =>
    let (s1, s2) ← large.Six.draw s
    let out1 ← alloc.vec.Vec.push out s1
    ok (cont (iter1, s2, out1))

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::draw_many]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.draw_many_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec large.Six) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec large.Six))
  := do
  loop
    (fun (iter1, s1, out1) =>
      large.Six.Insts.Seed_engineCheckWhole.draw_many_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::draw_many]:
    Source: 'seed-engine/src/check/large.rs' -/
@[reducible]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.draw_many
  (s : mldsa.keccak.Stream) (count : Std.Usize) (out : alloc.vec.Vec large.Six)
  :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec large.Six))
  := do
  large.Six.Insts.Seed_engineCheckWhole.draw_many_loop
    { start := 0#usize, «end» := count } s out

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::times]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.times
  (self : large.Six) (b : large.Six) : Result large.Six := do
  large.Six.times self b

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::minus]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.minus
  (self : large.Six) (b : large.Six) : Result large.Six := do
  large.Six.minus self b

/-- [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}::plus]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole.plus
  (self : large.Six) (b : large.Six) : Result large.Six := do
  large.Six.plus self b

/-- Trait implementation: [seed_engine::check::large::{impl seed_engine::check::Whole for seed_engine::large::Six}]
    Source: 'seed-engine/src/check/large.rs' -/
@[reducible]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckWhole : check.Whole large.Six := {
  coremarkerCopyInst := large.Six.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := large.Six.Insts.ZeroizeDefaultIsZeroes
  plus := large.Six.Insts.Seed_engineCheckWhole.plus
  minus := large.Six.Insts.Seed_engineCheckWhole.minus
  times := large.Six.Insts.Seed_engineCheckWhole.times
  draw_many := large.Six.Insts.Seed_engineCheckWhole.draw_many
  node := large.Six.Insts.Seed_engineCheckWhole.node
  is_node := large.Six.Insts.Seed_engineCheckWhole.is_node
  basis := large.Six.Insts.Seed_engineCheckWhole.basis
  dot := large.Six.Insts.Seed_engineCheckWhole.dot
  of := large.Six.Insts.Seed_engineCheckWhole.of
  wrap := large.Six.Insts.Seed_engineCheckWhole.wrap
  mix := large.Six.Insts.Seed_engineCheckWhole.mix
}

/-- [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}::second]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckBig.second
  (p : program.Plan) (s : store.Store) (g : check.Groups large.Six)
  (s1 : Slice large.Six) (s2 : Slice large.Six) :
  Result (Slice large.Six)
  := do
  ok s2

/-- [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}::fold]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckBig.fold
  (p : program.Plan) (s : store.Store) (g : check.Groups large.Six)
  (s1 : Slice large.Six) (s2 : Slice large.Six) (v : alloc.vec.Vec large.Six)
  (v1 : alloc.vec.Vec large.Six) :
  Result ((alloc.vec.Vec large.Six) × (alloc.vec.Vec large.Six))
  := do
  ok (v, v1)

/-- [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}::cross]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckBig.cross
  (p : program.Plan) (s : store.Store) (g : check.Groups large.Six) :
  Result (alloc.vec.Vec large.Six)
  := do
  ok (alloc.vec.Vec.new large.Six)

/-- [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}::joined]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckBig.joined_loop.body
  (store1 : store.Store) (i : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (w : Slice large.Six)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec large.Six)
  (y : alloc.vec.Vec large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    large.Six) × (alloc.vec.Vec large.Six)) ((alloc.vec.Vec large.Six) ×
    (alloc.vec.Vec large.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some t =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice large.Six) w
        { «end» := i }
    let d ← store.Store.point store1 a
    let s1 ← store.Data.wide d
    let d1 ← store.Store.point store1 b
    let s2 ← store.Data.wide d1
    let (x1, y1) ← check.large.products s s1 s2 x y
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}::joined]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckBig.joined_loop
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (i : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (w : Slice large.Six) (x : alloc.vec.Vec large.Six)
  (y : alloc.vec.Vec large.Six) :
  Result ((alloc.vec.Vec large.Six) × (alloc.vec.Vec large.Six))
  := do
  loop
    (fun (iter1, x1, y1) =>
      large.Six.Insts.Seed_engineCheckBig.joined_loop.body store1 i v w iter1
      x1 y1)
    (iter, x, y)

/-- [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}::joined]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckBig.joined
  (p : program.Plan) (store1 : store.Store) (line : program.Line)
  (w : Slice large.Six) (x : alloc.vec.Vec large.Six)
  (y : alloc.vec.Vec large.Six) :
  Result (large.Six × (alloc.vec.Vec large.Six) × (alloc.vec.Vec large.Six))
  := do
  let i := alloc.vec.Vec.len line.form.products
  let (x1, y1) ←
    large.Six.Insts.Seed_engineCheckBig.joined_loop
      { start := 0#usize, «end» := i } store1 line.count line.form.products w x
      y
  let (x2, y2) ←
    match line.form.star with
    | none => ok (x1, y1)
    | some p1 =>
      do
      let (left, right) := p1
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice large.Six) w
          { «end» := line.count }
      let d ← store.Store.point store1 left
      let s1 ← store.Data.wide d
      let d1 ← store.Store.point store1 right
      let s2 ← store.Data.wide d1
      check.large.star s s1 s2 x1 y1
  let s ← large.Six.Insts.CoreDefaultDefault.default
  ok (s, x2, y2)

/-- [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}::rows]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckBig.rows_loop.body
  (weights : Slice large.Six) (rows : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six) large.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← Slice.index_usize weights i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) rows
        i
    let s1 ← large.Six.scale s i1
    let out1 ← large.Six.plus out s1
    ok (cont (iter1, out1))

/-- [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}::rows]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckBig.rows_loop
  (iter : core.ops.range.Range Std.Usize) (weights : Slice large.Six)
  (rows : alloc.vec.Vec Std.U64) (out : large.Six) :
  Result large.Six
  := do
  loop
    (fun (iter1, out1) => large.Six.Insts.Seed_engineCheckBig.rows_loop.body
      weights rows iter1 out1)
    (iter, out)

/-- [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}::rows]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckBig.rows
  (p : program.Plan) (store1 : store.Store) (line : program.Line)
  (weights : Slice large.Six) (products : Bool) :
  Result large.Six
  := do
  let rows ← terms.large.evaluate store1 line.count line.form products
  let out ← large.Six.Insts.CoreDefaultDefault.default
  let rows1 ←
    match line.wire with
    | none => ok rows
    | some a =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
      let d ← store.Store.point store1 a
      let s1 ← store.Data.wide d
      let s2 ← terms.large.take_residues s s1
      ok (deref_mut_back s2)
  let rows2 ←
    match line.public with
    | none => ok rows1
    | some a =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows1)
      let d ← store.Store.public store1 a
      let s1 ← store.Data.wide d
      let s2 ← terms.large.take_residues s s1
      ok (deref_mut_back s2)
  let i := alloc.vec.Vec.len rows2
  let out1 ←
    large.Six.Insts.Seed_engineCheckBig.rows_loop
      { start := 0#usize, «end» := i } weights rows2 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) rows2
  ok out1

/-- [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}::PACK]
    Source: 'seed-engine/src/check/large.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.large.Six.Insts.Seed_engineCheckBig.PACK : Std.Usize := 1#usize

/-- Trait implementation: [seed_engine::check::large::{impl seed_engine::check::Big for seed_engine::large::Six}]
    Source: 'seed-engine/src/check/large.rs' -/
@[reducible]
impl_def large.Six.Insts.Seed_engineCheckBig : check.Big large.Six := {
  PACK := ok large.Six.Insts.Seed_engineCheckBig.PACK
  WholeInst := large.Six.Insts.Seed_engineCheckWhole
  rows := large.Six.Insts.Seed_engineCheckBig.rows
  joined := large.Six.Insts.Seed_engineCheckBig.joined
  star := check.Big.star.default
  lower := check.Big.lower.default
  starred := check.Big.starred.default
  pairs := check.Big.pairs.default large.Six.Insts.Seed_engineCheckBig
  cross := large.Six.Insts.Seed_engineCheckBig.cross
  fold := large.Six.Insts.Seed_engineCheckBig.fold
  second := large.Six.Insts.Seed_engineCheckBig.second
}

/-- [seed_engine::check::large::entries]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.check.large.entries
  (plan : program.Plan) (line : program.Line) : Result Std.Usize := do
  let lanes1 ←
    match line.form.star with
    | none => ok 0#usize
    | some p => let (_, s) := p
                program.Plan.count plan s
  let i := alloc.vec.Vec.len line.form.products
  let i1 ← line.count * i
  i1 + lanes1

/-- [seed_engine::check::large::weights]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.check.large.weights
  (line : program.Line) (coins : mldsa.keccak.Stream) (without : Std.U64) :
  Result ((alloc.vec.Vec large.Six) × mldsa.keccak.Stream)
  := do
  let (coins1, w) ←
    large.Six.Insts.Seed_engineCheckWhole.draw_many coins line.count
      (alloc.vec.Vec.new large.Six)
  let i ← rule.ROW_WEIGHTS
  let i1 ← lift (i ||| line.rule)
  let b ← rule.off without i1
  if b
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
    let i2 ← lift (without &&& line.rule)
    let i3 ← lift (UScalar.cast_fromBool .U64 (i2 = 0#u64))
    let s1 ← large.Six.embed i3
    let s2 ← core.slice.Slice.fill large.Six.Insts.CoreCloneClone s s1
    let w1 := deref_mut_back s2
    ok (w1, coins1)
  else ok (w, coins1)

/-- [seed_engine::check::large::last]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.check.large.last
  (store1 : store.Store) (mask : program.Wire) (without : Std.U64) :
  Result large.Six
  := do
  let i ← rule.LAST_MASK
  let b ← rule.off without i
  if b
  then large.Six.Insts.CoreDefaultDefault.default
  else
    let d ← store.Store.point store1 mask
    let s ← store.Data.large d
    Slice.index_usize s 0#usize

/-- [seed_engine::check::large::batch]: loop body 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.large.batch_loop0.body
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (room : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize)
    (program.Plan × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, room))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 ← check.large.entries plan l
    let room1 ← room + i2
    ok (cont (iter1, room1))

/-- [seed_engine::check::large::batch]: loop 0:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.check.large.batch_loop0
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (room : Std.Usize) :
  Result (program.Plan × Std.Usize)
  := do
  loop
    (fun (iter1, room1) => check.large.batch_loop0.body plan v iter1 room1)
    (iter, room)

/-- [seed_engine::check::large::batch]: loop body 1:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.large.batch_loop1.body
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (without : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (folded : Bool) (sum : large.Six)
  (x : alloc.vec.Vec large.Six) (y : alloc.vec.Vec large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    Bool × large.Six × (alloc.vec.Vec large.Six) × (alloc.vec.Vec large.Six))
    (mldsa.keccak.Stream × large.Six × (alloc.vec.Vec large.Six) ×
    (alloc.vec.Vec large.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, sum, x, y))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let (w, coins1) ← check.large.weights line coins without
    let s := alloc.vec.Vec.deref w
    let s1 ←
      large.Six.Insts.Seed_engineCheckBig.rows plan store1 line s (¬ folded)
    let sum1 ← large.Six.plus sum s1
    if folded
    then
      let s2 := alloc.vec.Vec.deref w
      let (_, x1, y1) ←
        large.Six.Insts.Seed_engineCheckBig.joined plan store1 line s2 x y
      ok (cont (iter1, coins1, true, sum1, x1, y1))
    else ok (cont (iter1, coins1, false, sum1, x, y))

/-- [seed_engine::check::large::batch]: loop 1:
    Source: 'seed-engine/src/check/large.rs' -/
@[rust_loop]
def _root_.seed_engine.check.large.batch_loop1
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (coins : mldsa.keccak.Stream) (without : Std.U64) (folded : Bool)
  (sum : large.Six) (x : alloc.vec.Vec large.Six) (y : alloc.vec.Vec large.Six)
  :
  Result (mldsa.keccak.Stream × large.Six × (alloc.vec.Vec large.Six) ×
    (alloc.vec.Vec large.Six))
  := do
  loop
    (fun (iter1, coins1, folded1, sum1, x1, y1) => check.large.batch_loop1.body
      plan v store1 without iter1 coins1 folded1 sum1 x1 y1)
    (iter, coins, folded, sum, x, y)

/-- [seed_engine::check::large::batch]:
    Source: 'seed-engine/src/check/large.rs' -/
def _root_.seed_engine.check.large.batch
  (plan : program.Plan) (folds : program.Folds) (store1 : store.Store)
  (coins : mldsa.keccak.Stream) (without : Std.U64) :
  Result ((check.Side large.Six) × mldsa.keccak.Stream)
  := do
  let b ← alloc.vec.Vec.is_empty Global folds.blocks
  let sum ← large.Six.Insts.CoreDefaultDefault.default
  let (folded, i) ←
    if ¬ b
    then let i1 := alloc.vec.Vec.len folds.small
         ok (true, i1)
    else ok (false, 0#usize)
  let (plan1, room) ←
    check.large.batch_loop0 { start := 0#usize, «end» := i } plan folds.small
      1#usize
  let x := alloc.vec.Vec.with_capacity large.Six room
  let y := alloc.vec.Vec.with_capacity large.Six room
  let i1 := alloc.vec.Vec.len folds.small
  let (coins1, sum1, x1, y1) ←
    check.large.batch_loop1 { start := 0#usize, «end» := i1 } plan1 folds.small
      store1 coins without folded sum x y
  let (x2, y2) ←
    match folds.last with
    | none => ok (x1, y1)
    | some p =>
      do
      let (mask, _) := p
      let s ← check.large.last store1 mask without
      let x3 ← alloc.vec.Vec.push x1 s
      let s1 ← large.Six.Insts.CoreDefaultDefault.default
      let y3 ← alloc.vec.Vec.push y1 s1
      ok (x3, y3)
  let s ← large.Six.Insts.CoreDefaultDefault.default
  let z ← large.Six.minus s sum1
  let _ ←
    zeroize.Zeroize.Blanket.zeroize large.Six.Insts.ZeroizeDefaultIsZeroes sum1
  ok
    ({
       groups :=
         {
           entries := (alloc.vec.Vec.new check.Entry),
           weights := (alloc.vec.Vec.new large.Six),
           size := 0#usize
         },
       first := (alloc.vec.Vec.new large.Six),
       x := x2,
       y := y2,
       z,
       others := (alloc.vec.Vec.new large.Six)
     }, coins1)

/-- [seed_engine::check::primes::group]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.group
  (values : Slice Std.U64) («at» : Std.Usize) : Result prime.Six := do
  let out ← prime.Six.Insts.CoreDefaultDefault.default
  let i := Slice.len values
  let i1 ← 6#usize * «at»
  let i2 ← i - i1
  let len ←
    if i2 < 6#usize
    then do
         let i3 := Slice.len values
         let i4 ← 6#usize * «at»
         i3 - i4
    else ok 6#usize
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) out
      { «end» := len }
  let i3 ← 6#usize * «at»
  let i4 ← 6#usize * «at»
  let i5 ← i4 + len
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) values { start := i3, «end» := i5 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  let a := index_mut_back s2
  ok a

/-- [seed_engine::check::primes::lanes]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.lanes
  (store1 : store.Store) (w : program.Wire) («at» : Std.Usize) :
  Result prime.Six
  := do
  let d ← store.Store.point store1 w
  let s ← store.Data.wide d
  check.primes.group s «at»

/-- [seed_engine::check::primes::products]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.primes.products_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : prime.Six) (y : prime.Six)
  (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six × prime.Six
    × (Array Std.U64 6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Array.index_usize x a
    let i1 ← Array.index_usize y a
    let i2 ← prime.mul i i1
    let a1 ← Array.update out a i2
    ok (cont (iter1, x, y, a1))

/-- [seed_engine::check::primes::products]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.check.primes.products_loop
  (iter : core.ops.range.Range Std.Usize) (x : prime.Six) (y : prime.Six)
  (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, x1, y1, out1) => check.primes.products_loop.body iter1 x1 y1
      out1)
    (iter, x, y, out)

/-- [seed_engine::check::primes::products]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.products
  (x : prime.Six) (y : prime.Six) : Result prime.Six := do
  let out := Array.repeat 6#usize 0#u64
  let out1 ←
    check.primes.products_loop { start := 0#usize, «end» := 6#usize } x y out
  ok out1

/-- [seed_engine::check::primes::unit]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.unit (a : Std.Usize) : Result prime.Six := do
  let out ← prime.Six.Insts.CoreDefaultDefault.default
  let a1 ← Array.update out a 1#u64
  ok a1

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::node]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.node
  (m : Std.Usize) : Result prime.Six := do
  let s ← check.primes.unit 0#usize
  let i ← lift (UScalar.cast .U64 m)
  prime.Six.scale s i

/-- [seed_engine::check::primes::weight]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.primes.weight_loop.body
  (i : Std.Usize) («at» : prime.Six) (iter : core.ops.range.Range Std.Usize)
  (above : prime.Six) (below : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six × Std.U64)
    (prime.Six × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some m =>
    if m != i
    then
      let s ← prime.Six.Insts.Seed_engineCheckWhole.node m
      let s1 ← prime.Six.minus «at» s
      let above1 ← prime.Six.times above s1
      let i1 ← lift (UScalar.cast .U64 i)
      let i2 ← lift (UScalar.cast .U64 m)
      let i3 ← prime.sub i1 i2
      let below1 ← prime.mul below i3
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [seed_engine::check::primes::weight]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.check.primes.weight_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) («at» : prime.Six)
  (above : prime.Six) (below : Std.U64) :
  Result (prime.Six × Std.U64)
  := do
  loop
    (fun (iter1, above1, below1) => check.primes.weight_loop.body i «at» iter1
      above1 below1)
    (iter, above, below)

/-- [seed_engine::check::primes::weight]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.weight
  (n : Std.Usize) (i : Std.Usize) («at» : prime.Six) : Result prime.Six := do
  let above ← check.primes.unit 0#usize
  let (above1, below) ←
    check.primes.weight_loop { start := 0#usize, «end» := n } i «at» above
      1#u64
  let i1 ← prime.inverse below
  prime.Six.scale above1 i1

/-- [seed_engine::check::primes::lanes_of]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.lanes_of
  (store1 : store.Store) (w : Option program.Wire) («at» : Std.Usize) :
  Result prime.Six
  := do
  match w with
  | none => prime.Six.Insts.CoreDefaultDefault.default
  | some w1 => check.primes.lanes store1 w1 «at»

/-- [seed_engine::check::primes::shown]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.shown
  (store1 : store.Store) (p : Option program.Public) («at» : Std.Usize) :
  Result prime.Six
  := do
  match p with
  | none => prime.Six.Insts.CoreDefaultDefault.default
  | some p1 =>
    let d ← store.Store.public store1 p1
    let s ← store.Data.wide d
    check.primes.group s «at»

/-- [seed_engine::check::primes::row]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.primes.row_loop.body
  (store1 : store.Store) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six) prime.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (x, y) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let s ← check.primes.lanes store1 x g
    let s1 ← check.primes.lanes store1 y g
    let s2 ← check.primes.products s s1
    let out1 ← prime.Six.plus out s2
    ok (cont (iter1, out1))

/-- [seed_engine::check::primes::row]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.check.primes.row_loop
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (g : Std.Usize)
  (out : prime.Six) :
  Result prime.Six
  := do
  loop
    (fun (iter1, out1) => check.primes.row_loop.body store1 v g iter1 out1)
    (iter, out)

/-- [seed_engine::check::primes::row]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.row
  (store1 : store.Store) (line : program.Line) (g : Std.Usize)
  (count : Std.Usize) :
  Result prime.Six
  := do
  let s ← check.primes.lanes_of store1 line.form.linear g
  let s1 ← check.primes.lanes_of store1 line.wire g
  let out ← prime.Six.minus s s1
  let s2 ← check.primes.shown store1 line.public g
  let out1 ← prime.Six.minus out s2
  check.primes.row_loop { start := 0#usize, «end» := count } store1
    line.form.products g out1

/-- [seed_engine::check::primes::weighed]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.primes.weighed_loop.body
  (store1 : store.Store) (line : program.Line) (weights : Slice prime.Six)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : prime.Six)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six) prime.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let s ← check.primes.row store1 line g count
    let s1 ← Slice.index_usize weights g
    let s2 ← prime.Six.times s s1
    let out1 ← prime.Six.plus out s2
    ok (cont (iter1, out1))

/-- [seed_engine::check::primes::weighed]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.check.primes.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (line : program.Line) (weights : Slice prime.Six) (count : Std.Usize)
  (out : prime.Six) :
  Result prime.Six
  := do
  loop
    (fun (iter1, out1) => check.primes.weighed_loop.body store1 line weights
      count iter1 out1)
    (iter, out)

/-- [seed_engine::check::primes::weighed]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.weighed
  (store1 : store.Store) (line : program.Line) (weights : Slice prime.Six)
  (groups : Std.Usize) (count : Std.Usize) :
  Result prime.Six
  := do
  let out ← prime.Six.Insts.CoreDefaultDefault.default
  check.primes.weighed_loop { start := 0#usize, «end» := groups } store1 line
    weights count out

/-- [seed_engine::check::primes::met]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.met
  (x : Slice Std.U64) (b : Std.Usize) (i : Std.Usize) : Result Std.U64 := do
  let i1 ← b + i
  let i2 ← i1 % 256#usize
  let lane ← Slice.index_usize x i2
  let i3 ← b + i
  if i3 < 256#usize
  then ok lane
  else let i4 ← prime.P
       ok (core.num.U64.wrapping_sub i4 lane)

/-- [seed_engine::check::primes::turned]: loop body 1:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.primes.turned_loop0_loop0.body
  (each : Slice prime.Six) (i : Std.Usize) (lane : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U128 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    6#usize)) (Array Std.U128 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some a =>
    let i1 ← Array.index_usize sums a
    let s ← Slice.index_usize each i
    let i2 ← Array.index_usize s a
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← lift (core.num.U128.wrapping_mul lane i3)
    let i5 ← lift (core.num.U128.wrapping_add i1 i4)
    let a1 ← Array.update sums a i5
    ok (cont (iter1, a1))

/-- [seed_engine::check::primes::turned]: loop 1:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.check.primes.turned_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (each : Slice prime.Six)
  (sums : Array Std.U128 6#usize) (i : Std.Usize) (lane : Std.U128) :
  Result (Array Std.U128 6#usize)
  := do
  loop
    (fun (iter1, sums1) => check.primes.turned_loop0_loop0.body each i lane
      iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::primes::turned]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.primes.turned_loop0.body
  (x : Slice Std.U64) (b : Std.Usize) (each : Slice prime.Six)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U128 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    6#usize)) (Array Std.U128 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← check.primes.met x b i
    let lane ← lift (UScalar.cast .U128 i1)
    let sums1 ←
      check.primes.turned_loop0_loop0 { start := 0#usize, «end» := 6#usize }
        each sums i lane
    ok (cont (iter1, sums1))

/-- [seed_engine::check::primes::turned]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.check.primes.turned_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (b : Std.Usize)
  (each : Slice prime.Six) (sums : Array Std.U128 6#usize) :
  Result (Array Std.U128 6#usize)
  := do
  loop
    (fun (iter1, sums1) => check.primes.turned_loop0.body x b each iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::primes::turned]: loop body 2:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.primes.turned_loop1.body
  (sums : Array Std.U128 6#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Array.index_usize sums a
    let i1 ← prime.reduce i
    let a1 ← Array.update out a i1
    ok (cont (iter1, a1))

/-- [seed_engine::check::primes::turned]: loop 2:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.check.primes.turned_loop1
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U128 6#usize)
  (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, out1) => check.primes.turned_loop1.body sums iter1 out1)
    (iter, out)

/-- [seed_engine::check::primes::turned]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.turned
  (x : Slice Std.U64) (b : Std.Usize) (each : Slice prime.Six) :
  Result prime.Six
  := do
  let sums := Array.repeat 6#usize 0#u128
  let out := Array.repeat 6#usize 0#u64
  let i := Slice.len each
  let sums1 ←
    check.primes.turned_loop0 { start := 0#usize, «end» := i } x b each sums
  let out1 ←
    check.primes.turned_loop1 { start := 0#usize, «end» := 6#usize } sums1 out
  ok out1

/-- [seed_engine::check::primes::add_entry]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.primes.add_entry_loop.body
  (x : prime.Six) (y : Slice prime.Six) (w : prime.Six)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice prime.Six))
    (Slice prime.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some n =>
    let s ← Slice.index_usize sums n
    let s1 ← Slice.index_usize y n
    let s2 ← check.primes.products x s1
    let s3 ← prime.Six.times s2 w
    let s4 ← prime.Six.plus s s3
    let s5 ← Slice.update sums n s4
    ok (cont (iter1, s5))

/-- [seed_engine::check::primes::add_entry]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.check.primes.add_entry_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice prime.Six)
  (x : prime.Six) (y : Slice prime.Six) (w : prime.Six) :
  Result (Slice prime.Six)
  := do
  loop
    (fun (iter1, sums1) => check.primes.add_entry_loop.body x y w iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::primes::add_entry]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.check.primes.add_entry
  (sums : Slice prime.Six) (x : prime.Six) (y : Slice prime.Six)
  (w : prime.Six) :
  Result (Slice prime.Six)
  := do
  let i := Slice.len y
  check.primes.add_entry_loop { start := 0#usize, «end» := i } sums x y w

/-- [seed_engine::check::primes::add_lanes]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.primes.add_lanes_loop.body
  (w : prime.Six) (iter : core.ops.range.Range Std.Usize)
  (sums : Array prime.Six 6#usize) (u : prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array prime.Six
    6#usize) × prime.Six) (Array prime.Six 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some a =>
    let s ← Array.index_usize sums a
    let i ← Array.index_usize u a
    let s1 ← prime.Six.scale w i
    let s2 ← prime.Six.plus s s1
    let a1 ← Array.update sums a s2
    ok (cont (iter1, a1, u))

/-- [seed_engine::check::primes::add_lanes]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.check.primes.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Array prime.Six 6#usize)
  (u : prime.Six) (w : prime.Six) :
  Result (Array prime.Six 6#usize)
  := do
  loop
    (fun (iter1, sums1, u1) => check.primes.add_lanes_loop.body w iter1 sums1
      u1)
    (iter, sums, u)

/-- [seed_engine::check::primes::add_lanes]:
    Source: 'seed-engine/src/check/primes.rs' -/
@[reducible]
def _root_.seed_engine.check.primes.add_lanes
  (sums : Array prime.Six 6#usize) (u : prime.Six) (w : prime.Six) :
  Result (Array prime.Six 6#usize)
  := do
  check.primes.add_lanes_loop { start := 0#usize, «end» := 6#usize } sums u w

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::mix]: loop body 1:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.mix_loop0_loop0.body
  (v : Slice prime.Six) (w : Slice prime.Six) (size : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six) prime.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let i1 ← m * size
    let i2 ← i1 + i
    let s ← Slice.index_usize v i2
    let s1 ← Slice.index_usize w m
    let s2 ← prime.Six.times s s1
    let sum1 ← prime.Six.plus sum s2
    ok (cont (iter1, sum1))

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::mix]: loop 1:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.mix_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice prime.Six)
  (w : Slice prime.Six) (size : Std.Usize) (i : Std.Usize) (sum : prime.Six) :
  Result prime.Six
  := do
  loop
    (fun (iter1, sum1) =>
      prime.Six.Insts.Seed_engineCheckWhole.mix_loop0_loop0.body v w size i
      iter1 sum1)
    (iter, sum)

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::mix]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.mix_loop0.body
  (w : Slice prime.Six) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : Slice prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice prime.Six))
    (Slice prime.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let sum ← prime.Six.Insts.CoreDefaultDefault.default
    let i1 := Slice.len w
    let sum1 ←
      prime.Six.Insts.Seed_engineCheckWhole.mix_loop0_loop0
        { start := 0#usize, «end» := i1 } v w size i sum
    let s ← Slice.update v i sum1
    ok (cont (iter1, s))

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::mix]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.mix_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice prime.Six)
  (w : Slice prime.Six) (size : Std.Usize) :
  Result (Slice prime.Six)
  := do
  loop
    (fun (iter1, v1) => prime.Six.Insts.Seed_engineCheckWhole.mix_loop0.body w
      size iter1 v1)
    (iter, v)

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::mix]:
    Source: 'seed-engine/src/check/primes.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.mix
  (v : Slice prime.Six) (w : Slice prime.Six) (size : Std.Usize)
  (count : Std.Usize) :
  Result (Slice prime.Six)
  := do
  prime.Six.Insts.Seed_engineCheckWhole.mix_loop0
    { start := 0#usize, «end» := count } v w size

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::wrap]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.wrap
  (v : alloc.vec.Vec prime.Six) : Result store.Data := do
  ok (store.Data.Six v)

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::of]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.of
  (data : store.Data) : Result (Slice prime.Six) := do
  store.Data.six data

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::dot]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.dot_loop.body
  (a : Slice prime.Six) (b : Slice prime.Six)
  (iter : core.ops.range.Range Std.Usize) (out : prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six) prime.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← Slice.index_usize a i
    let s1 ← Slice.index_usize b i
    let s2 ← prime.Six.times s s1
    let out1 ← prime.Six.plus out s2
    ok (cont (iter1, out1))

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::dot]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice prime.Six)
  (b : Slice prime.Six) (out : prime.Six) :
  Result prime.Six
  := do
  loop
    (fun (iter1, out1) => prime.Six.Insts.Seed_engineCheckWhole.dot_loop.body a
      b iter1 out1)
    (iter, out)

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::dot]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.dot
  (a : Slice prime.Six) (b : Slice prime.Six) : Result prime.Six := do
  let out ← prime.Six.Insts.CoreDefaultDefault.default
  let i := Slice.len a
  prime.Six.Insts.Seed_engineCheckWhole.dot_loop
    { start := 0#usize, «end» := i } a b out

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::basis]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.basis_loop.body
  (n : Std.Usize) («at» : prime.Six) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    prime.Six)) (alloc.vec.Vec prime.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← check.primes.weight n i «at»
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, out1))

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::basis]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.basis_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) («at» : prime.Six)
  (out : alloc.vec.Vec prime.Six) :
  Result (alloc.vec.Vec prime.Six)
  := do
  loop
    (fun (iter1, out1) => prime.Six.Insts.Seed_engineCheckWhole.basis_loop.body
      n «at» iter1 out1)
    (iter, out)

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::basis]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.basis
  (n : Std.Usize) («at» : prime.Six) : Result (alloc.vec.Vec prime.Six) := do
  let out := alloc.vec.Vec.with_capacity prime.Six n
  prime.Six.Insts.Seed_engineCheckWhole.basis_loop
    { start := 0#usize, «end» := n } n «at» out

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::is_node]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.is_node
  (self : prime.Six) : Result Bool := do
  let i ← Array.index_usize self 0#usize
  if i < 15#u64
  then
    let i1 ← Array.index_usize self 0#usize
    let i2 ← lift (UScalar.cast .Usize i1)
    let s ← prime.Six.Insts.Seed_engineCheckWhole.node i2
    prime.Six.Insts.CoreCmpPartialEqSix.eq self s
  else ok false

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::draw_many]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.draw_many_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec prime.Six)) (mldsa.keccak.Stream × (alloc.vec.Vec
    prime.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some _ =>
    let (s1, s2) ← prime.Six.draw s
    let out1 ← alloc.vec.Vec.push out s1
    ok (cont (iter1, s2, out1))

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::draw_many]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.draw_many_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec prime.Six) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec prime.Six))
  := do
  loop
    (fun (iter1, s1, out1) =>
      prime.Six.Insts.Seed_engineCheckWhole.draw_many_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::draw_many]:
    Source: 'seed-engine/src/check/primes.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.draw_many
  (s : mldsa.keccak.Stream) (count : Std.Usize) (out : alloc.vec.Vec prime.Six)
  :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec prime.Six))
  := do
  prime.Six.Insts.Seed_engineCheckWhole.draw_many_loop
    { start := 0#usize, «end» := count } s out

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::times]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.times
  (self : prime.Six) (b : prime.Six) : Result prime.Six := do
  prime.Six.times self b

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::minus]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.minus
  (self : prime.Six) (b : prime.Six) : Result prime.Six := do
  prime.Six.minus self b

/-- [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}::plus]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole.plus
  (self : prime.Six) (b : prime.Six) : Result prime.Six := do
  prime.Six.plus self b

/-- Trait implementation: [seed_engine::check::primes::{impl seed_engine::check::Whole for seed_engine::prime::Six}]
    Source: 'seed-engine/src/check/primes.rs' -/
@[reducible]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckWhole : check.Whole prime.Six := {
  coremarkerCopyInst := prime.Six.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := prime.Six.Insts.ZeroizeDefaultIsZeroes
  plus := prime.Six.Insts.Seed_engineCheckWhole.plus
  minus := prime.Six.Insts.Seed_engineCheckWhole.minus
  times := prime.Six.Insts.Seed_engineCheckWhole.times
  draw_many := prime.Six.Insts.Seed_engineCheckWhole.draw_many
  node := prime.Six.Insts.Seed_engineCheckWhole.node
  is_node := prime.Six.Insts.Seed_engineCheckWhole.is_node
  basis := prime.Six.Insts.Seed_engineCheckWhole.basis
  dot := prime.Six.Insts.Seed_engineCheckWhole.dot
  of := prime.Six.Insts.Seed_engineCheckWhole.of
  wrap := prime.Six.Insts.Seed_engineCheckWhole.wrap
  mix := prime.Six.Insts.Seed_engineCheckWhole.mix
}

/-- [seed_engine::check::Big::joined]:
    Source: 'seed-engine/src/check.rs' -/
@[trait_default]
def _root_.seed_engine.check.Big.joined.default
  {Self : Type} (BigInst : check.Big Self) (p : program.Plan) (s : store.Store)
  (l : program.Line) (s1 : Slice Self) (v : alloc.vec.Vec Self)
  (v1 : alloc.vec.Vec Self) :
  Result (Self × (alloc.vec.Vec Self) × (alloc.vec.Vec Self))
  := do
  let t ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  ok (t, v, v1)

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::fold]: loop body 1:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec prime.Six) (i : Std.Usize) («at» : Slice prime.Six)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (left : Array prime.Six 6#usize) (right : Array prime.Six 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array prime.Six
    6#usize) × (Array prime.Six 6#usize)) ((Array prime.Six 6#usize) × (Array
    prime.Six 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right))
  | some m =>
    let i2 ← m * i
    let i3 ← i2 + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) v
        i3
    let s ← check.primes.lanes store1 e.left e.group
    let s1 ← Slice.index_usize «at» m
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prime.Six) v1
        e.weight
    let s3 ← prime.Six.times s1 s2
    let left1 ← check.primes.add_lanes left s s3
    let s4 ← check.primes.lanes store1 e.right e.group
    let s5 ← Slice.index_usize «at» m
    let right1 ← check.primes.add_lanes right s4 s5
    ok (cont (iter1, left1, right1))

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::fold]: loop 1:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec prime.Six)
  (i : Std.Usize) («at» : Slice prime.Six) (left : Array prime.Six 6#usize)
  (right : Array prime.Six 6#usize) (i1 : Std.Usize) :
  Result ((Array prime.Six 6#usize) × (Array prime.Six 6#usize))
  := do
  loop
    (fun (iter1, left1, right1) =>
      prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop0.body store1 v v1 i
      «at» i1 iter1 left1 right1)
    (iter, left, right)

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::fold]: loop body 2:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop1.body
  (left : Array prime.Six 6#usize) (right : Array prime.Six 6#usize)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec prime.Six)
  (y : alloc.vec.Vec prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    prime.Six) × (alloc.vec.Vec prime.Six)) ((alloc.vec.Vec prime.Six) ×
    (alloc.vec.Vec prime.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some a =>
    let s ← Array.index_usize left a
    let s1 ← check.primes.unit a
    let s2 ← prime.Six.times s s1
    let x1 ← alloc.vec.Vec.push x s2
    let s3 ← Array.index_usize right a
    let y1 ← alloc.vec.Vec.push y s3
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::fold]: loop 2:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec prime.Six)
  (y : alloc.vec.Vec prime.Six) (left : Array prime.Six 6#usize)
  (right : Array prime.Six 6#usize) :
  Result ((alloc.vec.Vec prime.Six) × (alloc.vec.Vec prime.Six))
  := do
  loop
    (fun (iter1, x1, y1) =>
      prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop1.body left right
      iter1 x1 y1)
    (iter, x, y)

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::fold]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.fold_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec prime.Six) (i : Std.Usize) («at» : Slice prime.Six)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec prime.Six)
  (y : alloc.vec.Vec prime.Six) (left : Array prime.Six 6#usize)
  (right : Array prime.Six 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    prime.Six) × (alloc.vec.Vec prime.Six) × (Array prime.Six 6#usize) × (Array
    prime.Six 6#usize)) ((alloc.vec.Vec prime.Six) × (alloc.vec.Vec prime.Six)
    × (Array prime.Six 6#usize) × (Array prime.Six 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, left, right))
  | some i1 =>
    let s ← prime.Six.Insts.CoreDefaultDefault.default
    let left1 := Array.repeat 6#usize s
    let s1 ← prime.Six.Insts.CoreDefaultDefault.default
    let right1 := Array.repeat 6#usize s1
    let i2 := alloc.vec.Vec.len v
    let i3 ← i2 - i1
    let i4 ← core.num.Usize.div_ceil i3 i
    let (left2, right2) ←
      prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop0
        { start := 0#usize, «end» := i4 } store1 v v1 i «at» left1 right1 i1
    let (x1, y1) ←
      prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop1
        { start := 0#usize, «end» := 6#usize } x y left2 right2
    ok (cont (iter1, x1, y1, left2, right2))

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::fold]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.fold_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec prime.Six)
  (i : Std.Usize) («at» : Slice prime.Six) (x : alloc.vec.Vec prime.Six)
  (y : alloc.vec.Vec prime.Six) (left : Array prime.Six 6#usize)
  (right : Array prime.Six 6#usize) :
  Result ((alloc.vec.Vec prime.Six) × (alloc.vec.Vec prime.Six) × (Array
    prime.Six 6#usize) × (Array prime.Six 6#usize))
  := do
  loop
    (fun (iter1, x1, y1, left1, right1) =>
      prime.Six.Insts.Seed_engineCheckBig.fold_loop0.body store1 v v1 i «at»
      iter1 x1 y1 left1 right1)
    (iter, x, y, left, right)

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::fold]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.fold
  (p : program.Plan) (store1 : store.Store) (g : check.Groups prime.Six)
  («at» : Slice prime.Six) (s : Slice prime.Six) (x : alloc.vec.Vec prime.Six)
  (y : alloc.vec.Vec prime.Six) :
  Result ((alloc.vec.Vec prime.Six) × (alloc.vec.Vec prime.Six))
  := do
  let s1 ← prime.Six.Insts.CoreDefaultDefault.default
  let left := Array.repeat 6#usize s1
  let s2 ← prime.Six.Insts.CoreDefaultDefault.default
  let right := Array.repeat 6#usize s2
  let (x1, y1, left1, right1) ←
    prime.Six.Insts.Seed_engineCheckBig.fold_loop0
      { start := 0#usize, «end» := g.size } store1 g.entries g.weights 
      g.size «at» x y left right
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      prime.Six.Insts.ZeroizeDefaultIsZeroes) left1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      prime.Six.Insts.ZeroizeDefaultIsZeroes) right1
  ok (x1, y1)

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::second]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.second
  (p : program.Plan) (s : store.Store) (g : check.Groups prime.Six)
  (s1 : Slice prime.Six) (s2 : Slice prime.Six) :
  Result (Slice prime.Six)
  := do
  ok s2

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::cross]: loop body 1:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry) (i : Std.Usize)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (y : Array prime.Six 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array prime.Six
    8#usize)) (Array prime.Six 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some m =>
    let i2 ← m * i
    let i3 ← i2 + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) v
        i3
    let s ← check.primes.lanes store1 e.right e.group
    let a ← Array.update y m s
    ok (cont (iter1, a))

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::cross]: loop 1:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (i : Std.Usize) (y : Array prime.Six 8#usize)
  (i1 : Std.Usize) :
  Result (Array prime.Six 8#usize)
  := do
  loop
    (fun (iter1, y1) =>
      prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop0.body store1 v i i1
      iter1 y1)
    (iter, y)

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::cross]: loop body 2:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop1.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec prime.Six) (i : Std.Usize) (y : Array prime.Six 8#usize)
  (i1 : Std.Usize) (here : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    prime.Six)) (alloc.vec.Vec prime.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i2 ← m * i
    let i3 ← i2 + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) v
        i3
    let i4 ← 8#usize * m
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        prime.Six) out { start := i4 }
    let s1 ← check.primes.lanes store1 e.left e.group
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice prime.Six)) y
        { «end» := here }
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prime.Six) v1
        e.weight
    let s4 ← check.primes.add_entry s s1 s2 s3
    let out1 := index_mut_back s4
    ok (cont (iter1, out1))

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::cross]: loop 2:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec prime.Six)
  (i : Std.Usize) (out : alloc.vec.Vec prime.Six) (y : Array prime.Six 8#usize)
  (i1 : Std.Usize) (here : Std.Usize) :
  Result (alloc.vec.Vec prime.Six)
  := do
  loop
    (fun (iter1, out1) =>
      prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop1.body store1 v v1 i
      y i1 here iter1 out1)
    (iter, out)

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::cross]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.cross_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec prime.Six) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec prime.Six)
  (y : Array prime.Six 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    prime.Six) × (Array prime.Six 8#usize)) ((alloc.vec.Vec prime.Six) × (Array
    prime.Six 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, y))
  | some i1 =>
    let i2 := alloc.vec.Vec.len v
    let i3 ← i2 - i1
    let here ← core.num.Usize.div_ceil i3 i
    let y1 ←
      prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop0
        { start := 0#usize, «end» := here } store1 v i y i1
    let out1 ←
      prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop1
        { start := 0#usize, «end» := here } store1 v v1 i out y1 i1 here
    ok (cont (iter1, out1, y1))

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::cross]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.cross_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec prime.Six)
  (i : Std.Usize) (out : alloc.vec.Vec prime.Six) (y : Array prime.Six 8#usize)
  :
  Result ((alloc.vec.Vec prime.Six) × (Array prime.Six 8#usize))
  := do
  loop
    (fun (iter1, out1, y1) =>
      prime.Six.Insts.Seed_engineCheckBig.cross_loop0.body store1 v v1 i iter1
      out1 y1)
    (iter, out, y)

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::cross]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.cross
  (p : program.Plan) (store1 : store.Store) (g : check.Groups prime.Six) :
  Result (alloc.vec.Vec prime.Six)
  := do
  let s ← prime.Six.Insts.CoreDefaultDefault.default
  let out ← alloc.vec.from_elem prime.Six.Insts.CoreCloneClone s 64#usize
  let s1 ← prime.Six.Insts.CoreDefaultDefault.default
  let y := Array.repeat 8#usize s1
  let (out1, y1) ←
    prime.Six.Insts.Seed_engineCheckBig.cross_loop0
      { start := 0#usize, «end» := g.size } store1 g.entries g.weights 
      g.size out y
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      prime.Six.Insts.ZeroizeDefaultIsZeroes) y1
  ok out1

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::star]: loop body 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.star_loop0.body
  (weights : Slice prime.Six) (iter : core.ops.range.Range Std.Usize)
  (each : alloc.vec.Vec prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    prime.Six)) (alloc.vec.Vec prime.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done each)
  | some i =>
    let i1 ← i / 6#usize
    let s ← Slice.index_usize weights i1
    let i2 ← i % 6#usize
    let s1 ← check.primes.unit i2
    let s2 ← prime.Six.times s s1
    let each1 ← alloc.vec.Vec.push each s2
    ok (cont (iter1, each1))

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::star]: loop 0:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.star_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice prime.Six)
  (each : alloc.vec.Vec prime.Six) :
  Result (alloc.vec.Vec prime.Six)
  := do
  loop
    (fun (iter1, each1) => prime.Six.Insts.Seed_engineCheckBig.star_loop0.body
      weights iter1 each1)
    (iter, each)

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::star]: loop body 1:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.star_loop1.body
  (left : Slice Std.U64) (right : Slice Std.U64)
  (each : alloc.vec.Vec prime.Six) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec prime.Six) (y : alloc.vec.Vec prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    prime.Six) × (alloc.vec.Vec prime.Six)) ((alloc.vec.Vec prime.Six) ×
    (alloc.vec.Vec prime.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some «at» =>
    let i ← «at» % 256#usize
    let i1 ← «at» - i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) left
        { start := i1 }
    let i2 ← «at» % 256#usize
    let s1 := alloc.vec.Vec.deref each
    let s2 ← check.primes.turned s i2 s1
    let x1 ← alloc.vec.Vec.push x s2
    let s3 ← check.primes.unit 0#usize
    let i3 ← Slice.index_usize right «at»
    let s4 ← prime.Six.scale s3 i3
    let y1 ← alloc.vec.Vec.push y s4
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::star]: loop 1:
    Source: 'seed-engine/src/check/primes.rs' -/
@[rust_loop]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.star_loop1
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec prime.Six)
  (y : alloc.vec.Vec prime.Six) (left : Slice Std.U64) (right : Slice Std.U64)
  (each : alloc.vec.Vec prime.Six) :
  Result ((alloc.vec.Vec prime.Six) × (alloc.vec.Vec prime.Six))
  := do
  loop
    (fun (iter1, x1, y1) => prime.Six.Insts.Seed_engineCheckBig.star_loop1.body
      left right each iter1 x1 y1)
    (iter, x, y)

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::star]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.star
  (store1 : store.Store) (line : program.Line) (weights : Slice prime.Six)
  (x : alloc.vec.Vec prime.Six) (y : alloc.vec.Vec prime.Six) :
  Result ((alloc.vec.Vec prime.Six) × (alloc.vec.Vec prime.Six))
  := do
  match line.form.star with
  | none => ok (x, y)
  | some p =>
    let (left, right) := p
    let d ← store.Store.point store1 left
    let left1 ← store.Data.wide d
    let d1 ← store.Store.point store1 right
    let right1 ← store.Data.wide d1
    let each ←
      prime.Six.Insts.Seed_engineCheckBig.star_loop0
        { start := 0#usize, «end» := line.count } weights (alloc.vec.Vec.new
        prime.Six)
    let i := Slice.len right1
    prime.Six.Insts.Seed_engineCheckBig.star_loop1
      { start := 0#usize, «end» := i } x y left1 right1 each

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::rows]:
    Source: 'seed-engine/src/check/primes.rs' -/
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.rows
  (p : program.Plan) (store1 : store.Store) (line : program.Line)
  (weights : Slice prime.Six) (all : Bool) :
  Result prime.Six
  := do
  let i ← core.num.Usize.div_ceil line.count 6#usize
  let i1 ← lift (UScalar.cast_fromBool .Usize all)
  let i2 := alloc.vec.Vec.len line.form.products
  let i3 ← i1 * i2
  check.primes.weighed store1 line weights i i3

/-- [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}::PACK]
    Source: 'seed-engine/src/check/primes.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.prime.Six.Insts.Seed_engineCheckBig.PACK : Std.Usize := 6#usize

/-- Trait implementation: [seed_engine::check::primes::{impl seed_engine::check::Big for seed_engine::prime::Six}]
    Source: 'seed-engine/src/check/primes.rs' -/
@[reducible]
impl_def prime.Six.Insts.Seed_engineCheckBig : check.Big prime.Six := {
  PACK := ok prime.Six.Insts.Seed_engineCheckBig.PACK
  WholeInst := prime.Six.Insts.Seed_engineCheckWhole
  rows := prime.Six.Insts.Seed_engineCheckBig.rows
  joined := check.Big.joined.default prime.Six.Insts.Seed_engineCheckBig
  star := prime.Six.Insts.Seed_engineCheckBig.star
  lower := check.Big.lower.default
  starred := check.Big.starred.default
  pairs := check.Big.pairs.default prime.Six.Insts.Seed_engineCheckBig
  cross := prime.Six.Insts.Seed_engineCheckBig.cross
  fold := prime.Six.Insts.Seed_engineCheckBig.fold
  second := prime.Six.Insts.Seed_engineCheckBig.second
}

/-- [seed_engine::check::residues::group]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.check.residues.group
  (values : Slice Std.U32) («at» : Std.Usize) : Result fq.F := do
  let i ← «at» + 1#usize
  let i1 ← fq.DEGREE * i
  let i2 := Slice.len values
  if i1 <= i2
  then
    let a := fq.F.ZERO
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i3 ← fq.DEGREE * «at»
    let i4 ← «at» + 1#usize
    let i5 ← fq.DEGREE * i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := i3, «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    ok a1
  else
    let a := fq.F.ZERO
    let i3 := Slice.len values
    let i4 ← fq.DEGREE * «at»
    let i5 ← i3 - i4
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a
        { «end» := i5 }
    let i6 ← fq.DEGREE * «at»
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) values
        { start := i6 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := index_mut_back s2
    ok a1

/-- [seed_engine::check::residues::lanes]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.check.residues.lanes
  (store1 : store.Store) (w : program.Wire) («at» : Std.Usize) :
  Result fq.F
  := do
  let d ← store.Store.point store1 w
  let s ← store.Data.residues d
  check.residues.group s «at»

/-- [seed_engine::check::residues::ROOM]
    Source: 'seed-engine/src/check/residues.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.check.residues.ROOM : Result Std.Usize := 1#usize <<< 13#i32

/-- [seed_engine::check::residues::add_row]: loop body 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.residues.add_row_loop.body
  (rows : Array fq.F 8#usize) (w : fq.Wrapped)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice fq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fq.Sum))
    (Slice fq.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some n =>
    let (s, index_mut_back) ← Slice.index_mut_usize sums n
    let f ← Array.index_usize rows n
    let s1 ← fq.Sum.add_product s f w
    let s2 := index_mut_back s1
    ok (cont (iter1, s2))

/-- [seed_engine::check::residues::add_row]: loop 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.check.residues.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice fq.Sum)
  (rows : Array fq.F 8#usize) (w : fq.Wrapped) :
  Result (Slice fq.Sum)
  := do
  loop
    (fun (iter1, sums1) => check.residues.add_row_loop.body rows w iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::residues::add_row]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.check.residues.add_row
  (sums : Slice fq.Sum) (rows : Array fq.F 8#usize) (w : fq.Wrapped) :
  Result (Slice fq.Sum)
  := do
  let i := Slice.len sums
  check.residues.add_row_loop { start := 0#usize, «end» := i } sums rows w

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::mix]: loop body 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.mix_loop0.body
  (w : Slice fq.F) (iter : core.ops.range.Range Std.Usize)
  (weights : Array fq.Wrapped 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fq.Wrapped
    8#usize)) (Array fq.Wrapped 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some m =>
    let f ← Slice.index_usize w m
    let w1 ← fq.F.wrapped f
    let a ← Array.update weights m w1
    ok (cont (iter1, a))

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::mix]: loop 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.mix_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice fq.F)
  (weights : Array fq.Wrapped 8#usize) :
  Result (Array fq.Wrapped 8#usize)
  := do
  loop
    (fun (iter1, weights1) => fq.F.Insts.Seed_engineCheckWhole.mix_loop0.body w
      iter1 weights1)
    (iter, weights)

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::mix]: loop body 2:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body
  (v : Slice fq.F) (size : Std.Usize) (weights : Array fq.Wrapped 8#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : fq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.Sum) fq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let i1 ← m * size
    let i2 ← i1 + i
    let f ← Slice.index_usize v i2
    let w ← Array.index_usize weights m
    let sum1 ← fq.Sum.add_product sum f w
    ok (cont (iter1, sum1))

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::mix]: loop 2:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.mix_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice fq.F) (size : Std.Usize)
  (weights : Array fq.Wrapped 8#usize) (i : Std.Usize) (sum : fq.Sum) :
  Result fq.Sum
  := do
  loop
    (fun (iter1, sum1) => fq.F.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body
      v size weights i iter1 sum1)
    (iter, sum)

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::mix]: loop body 1:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.mix_loop1.body
  (w : Slice fq.F) (size : Std.Usize) (weights : Array fq.Wrapped 8#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Slice fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fq.F)) (Slice
    fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let sum ← fq.Sum.Insts.CoreDefaultDefault.default
    let i1 := Slice.len w
    let sum1 ←
      fq.F.Insts.Seed_engineCheckWhole.mix_loop1_loop0
        { start := 0#usize, «end» := i1 } v size weights i sum
    let f ← fq.Sum.reduce sum1
    let s ← Slice.update v i f
    ok (cont (iter1, s))

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::mix]: loop 1:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.mix_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Slice fq.F) (w : Slice fq.F)
  (size : Std.Usize) (weights : Array fq.Wrapped 8#usize) :
  Result (Slice fq.F)
  := do
  loop
    (fun (iter1, v1) => fq.F.Insts.Seed_engineCheckWhole.mix_loop1.body w size
      weights iter1 v1)
    (iter, v)

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::mix]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.mix
  (v : Slice fq.F) (w : Slice fq.F) (size : Std.Usize) (count : Std.Usize) :
  Result (Slice fq.F)
  := do
  let w1 ← fq.Wrapped.Insts.CoreDefaultDefault.default
  let weights := Array.repeat 8#usize w1
  let i := Slice.len w
  let weights1 ←
    fq.F.Insts.Seed_engineCheckWhole.mix_loop0 { start := 0#usize, «end» := i }
      w weights
  fq.F.Insts.Seed_engineCheckWhole.mix_loop1
    { start := 0#usize, «end» := count } v w size weights1

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::wrap]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.wrap
  (v : alloc.vec.Vec fq.F) : Result store.Data := do
  ok (store.Data.F v)

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::of]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.of
  (data : store.Data) : Result (Slice fq.F) := do
  store.Data.f data

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::dot]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.dot
  (a : Slice fq.F) (b : Slice fq.F) : Result fq.F := do
  fq.F.dot a b

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::basis]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.basis
  (n : Std.Usize) («at» : fq.F) : Result (alloc.vec.Vec fq.F) := do
  fq.F.basis n «at»

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::is_node]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.is_node (self : fq.F) : Result Bool := do
  fq.F.is_node self

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::node]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.node (m : Std.Usize) : Result fq.F := do
  let i ← lift (UScalar.cast .U32 m)
  fq.F.embed i

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::draw_many]: loop body 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.draw_many_loop.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref values
    let f ← check.residues.group s i
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::draw_many]: loop 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.draw_many_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fq.F)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, out1) => fq.F.Insts.Seed_engineCheckWhole.draw_many_loop.body
      values iter1 out1)
    (iter, out)

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::draw_many]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.draw_many
  (s : mldsa.keccak.Stream) (count : Std.Usize) (out : alloc.vec.Vec fq.F) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec fq.F))
  := do
  let i ← fq.DEGREE * count
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
  let (s2, s3) ← hash.residues s s1
  let values1 := deref_mut_back s3
  let out1 ←
    fq.F.Insts.Seed_engineCheckWhole.draw_many_loop
      { start := 0#usize, «end» := count } out values1
  ok (s2, out1)

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::times]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.times
  (self : fq.F) (b : fq.F) : Result fq.F := do
  fq.F.times self b

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::minus]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.minus
  (self : fq.F) (b : fq.F) : Result fq.F := do
  fq.F.minus self b

/-- [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}::plus]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole.plus
  (self : fq.F) (b : fq.F) : Result fq.F := do
  fq.F.plus self b

/-- Trait implementation: [seed_engine::check::residues::{impl seed_engine::check::Whole for seed_engine::fq::F}]
    Source: 'seed-engine/src/check/residues.rs' -/
@[reducible]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckWhole : check.Whole fq.F := {
  coremarkerCopyInst := fq.F.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := fq.F.Insts.ZeroizeDefaultIsZeroes
  plus := fq.F.Insts.Seed_engineCheckWhole.plus
  minus := fq.F.Insts.Seed_engineCheckWhole.minus
  times := fq.F.Insts.Seed_engineCheckWhole.times
  draw_many := fq.F.Insts.Seed_engineCheckWhole.draw_many
  node := fq.F.Insts.Seed_engineCheckWhole.node
  is_node := fq.F.Insts.Seed_engineCheckWhole.is_node
  basis := fq.F.Insts.Seed_engineCheckWhole.basis
  dot := fq.F.Insts.Seed_engineCheckWhole.dot
  of := fq.F.Insts.Seed_engineCheckWhole.of
  wrap := fq.F.Insts.Seed_engineCheckWhole.wrap
  mix := fq.F.Insts.Seed_engineCheckWhole.mix
}

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]: loop body 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold_loop0.body
  («at» : Slice fq.F) (iter : core.ops.range.Range Std.Usize)
  (plain : Array fq.Wrapped 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fq.Wrapped
    8#usize)) (Array fq.Wrapped 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plain)
  | some m =>
    let f ← Slice.index_usize «at» m
    let w ← fq.F.wrapped f
    let a ← Array.update plain m w
    ok (cont (iter1, a))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]: loop 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : Slice fq.F)
  (plain : Array fq.Wrapped 8#usize) :
  Result (Array fq.Wrapped 8#usize)
  := do
  loop
    (fun (iter1, plain1) => fq.F.Insts.Seed_engineCheckBig.fold_loop0.body «at»
      iter1 plain1)
    (iter, plain)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]: loop body 3:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0_loop0.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (left : Array (Array Std.U32 8#usize) 11#usize)
  (right : Array (Array Std.U32 8#usize) 11#usize) (u : fq.F) (v : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    8#usize) 11#usize) × (Array (Array Std.U32 8#usize) 11#usize) × fq.F ×
    fq.F) ((Array (Array Std.U32 8#usize) 11#usize) × (Array (Array Std.U32
    8#usize) 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right))
  | some a =>
    let i ← Array.index_usize u a
    let i1 ← Array.index_usize v a
    let (a1, index_mut_back) ← Array.index_mut_usize left a
    let a2 ← Array.update a1 m i
    let (a3, index_mut_back1) ← Array.index_mut_usize right a
    let a4 ← Array.update a3 m i1
    let a5 := index_mut_back1 a4
    let a6 := index_mut_back a2
    ok (cont (iter1, a6, a5, u, v))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]: loop 3:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (left : Array (Array Std.U32 8#usize) 11#usize)
  (right : Array (Array Std.U32 8#usize) 11#usize) (m : Std.Usize) (u : fq.F)
  (v : fq.F) :
  Result ((Array (Array Std.U32 8#usize) 11#usize) × (Array (Array Std.U32
    8#usize) 11#usize))
  := do
  loop
    (fun (iter1, left1, right1, u1, v1) =>
      fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0_loop0.body m iter1 left1
      right1 u1 v1)
    (iter, left, right, u, v)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]: loop body 2:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec fq.F) (i : Std.Usize) («at» : Slice fq.F)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Array fq.Wrapped 8#usize)
  (left : Array (Array Std.U32 8#usize) 11#usize)
  (right : Array (Array Std.U32 8#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fq.Wrapped
    8#usize) × (Array (Array Std.U32 8#usize) 11#usize) × (Array (Array Std.U32
    8#usize) 11#usize)) ((Array fq.Wrapped 8#usize) × (Array (Array Std.U32
    8#usize) 11#usize) × (Array (Array Std.U32 8#usize) 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, left, right))
  | some m =>
    let i2 ← m * i
    let i3 ← i2 + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) v
        i3
    let u ← check.residues.lanes store1 e.left e.group
    let v2 ← check.residues.lanes store1 e.right e.group
    let f ← Slice.index_usize «at» m
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) v1
        e.weight
    let f2 ← fq.F.times f f1
    let w1 ← fq.F.wrapped f2
    let a ← Array.update w m w1
    let (left1, right1) ←
      fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0_loop0
        { start := 0#usize, «end» := fq.DEGREE } left right m u v2
    ok (cont (iter1, a, left1, right1))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]: loop 2:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec fq.F) (i : Std.Usize)
  («at» : Slice fq.F) (w : Array fq.Wrapped 8#usize)
  (left : Array (Array Std.U32 8#usize) 11#usize)
  (right : Array (Array Std.U32 8#usize) 11#usize) (i1 : Std.Usize) :
  Result ((Array fq.Wrapped 8#usize) × (Array (Array Std.U32 8#usize) 11#usize)
    × (Array (Array Std.U32 8#usize) 11#usize))
  := do
  loop
    (fun (iter1, w1, left1, right1) =>
      fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0.body store1 v v1 i «at»
      i1 iter1 w1 left1 right1)
    (iter, w, left, right)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]: loop body 4:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop1.body
  (plain : Array fq.Wrapped 8#usize) (w : Array fq.Wrapped 8#usize)
  (left : Array (Array Std.U32 8#usize) 11#usize)
  (right : Array (Array Std.U32 8#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec fq.F)
  (y : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F)
    × (alloc.vec.Vec fq.F)) ((alloc.vec.Vec fq.F) × (alloc.vec.Vec fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some a =>
    let p ← fq.Sum.Insts.CoreDefaultDefault.default
    let q ← fq.Sum.Insts.CoreDefaultDefault.default
    let a1 ← Array.index_usize left a
    let p1 ← fq.Sum.add_column p a1 a w
    let a2 ← Array.index_usize right a
    let q1 ← fq.Sum.add_column q a2 0#usize plain
    let f ← fq.Sum.reduce p1
    let x1 ← alloc.vec.Vec.push x f
    let f1 ← fq.Sum.reduce q1
    let y1 ← alloc.vec.Vec.push y f1
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]: loop 4:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec fq.F)
  (y : alloc.vec.Vec fq.F) (plain : Array fq.Wrapped 8#usize)
  (w : Array fq.Wrapped 8#usize)
  (left : Array (Array Std.U32 8#usize) 11#usize)
  (right : Array (Array Std.U32 8#usize) 11#usize) :
  Result ((alloc.vec.Vec fq.F) × (alloc.vec.Vec fq.F))
  := do
  loop
    (fun (iter1, x1, y1) =>
      fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop1.body plain w left right
      iter1 x1 y1)
    (iter, x, y)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]: loop body 1:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold_loop1.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec fq.F) (i : Std.Usize) («at» : Slice fq.F)
  (plain : Array fq.Wrapped 8#usize) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec fq.F) (y : alloc.vec.Vec fq.F)
  (w : Array fq.Wrapped 8#usize)
  (left : Array (Array Std.U32 8#usize) 11#usize)
  (right : Array (Array Std.U32 8#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F)
    × (alloc.vec.Vec fq.F) × (Array fq.Wrapped 8#usize) × (Array (Array Std.U32
    8#usize) 11#usize) × (Array (Array Std.U32 8#usize) 11#usize))
    ((alloc.vec.Vec fq.F) × (alloc.vec.Vec fq.F) × (Array (Array Std.U32
    8#usize) 11#usize) × (Array (Array Std.U32 8#usize) 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, left, right))
  | some i1 =>
    let a := Array.repeat 8#usize 0#u32
    let left1 := Array.repeat 11#usize a
    let a1 := Array.repeat 8#usize 0#u32
    let right1 := Array.repeat 11#usize a1
    let i2 := alloc.vec.Vec.len v
    let i3 ← i2 - i1
    let i4 ← core.num.Usize.div_ceil i3 i
    let (w1, left2, right2) ←
      fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0
        { start := 0#usize, «end» := i4 } store1 v v1 i «at» w left1 right1 i1
    let (x1, y1) ←
      fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop1
        { start := 0#usize, «end» := fq.DEGREE } x y plain w1 left2 right2
    ok (cont (iter1, x1, y1, w1, left2, right2))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]: loop 1:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold_loop1
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec fq.F) (i : Std.Usize)
  («at» : Slice fq.F) (x : alloc.vec.Vec fq.F) (y : alloc.vec.Vec fq.F)
  (plain : Array fq.Wrapped 8#usize) (w : Array fq.Wrapped 8#usize)
  (left : Array (Array Std.U32 8#usize) 11#usize)
  (right : Array (Array Std.U32 8#usize) 11#usize) :
  Result ((alloc.vec.Vec fq.F) × (alloc.vec.Vec fq.F) × (Array (Array Std.U32
    8#usize) 11#usize) × (Array (Array Std.U32 8#usize) 11#usize))
  := do
  loop
    (fun (iter1, x1, y1, w1, left1, right1) =>
      fq.F.Insts.Seed_engineCheckBig.fold_loop1.body store1 v v1 i «at» plain
      iter1 x1 y1 w1 left1 right1)
    (iter, x, y, w, left, right)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::fold]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.fold
  (p : program.Plan) (store1 : store.Store) (g : check.Groups fq.F)
  («at» : Slice fq.F) (s : Slice fq.F) (x : alloc.vec.Vec fq.F)
  (y : alloc.vec.Vec fq.F) :
  Result ((alloc.vec.Vec fq.F) × (alloc.vec.Vec fq.F))
  := do
  let w ← fq.Wrapped.Insts.CoreDefaultDefault.default
  let plain := Array.repeat 8#usize w
  let w1 ← fq.Wrapped.Insts.CoreDefaultDefault.default
  let w2 := Array.repeat 8#usize w1
  let a := Array.repeat 8#usize 0#u32
  let left := Array.repeat 11#usize a
  let a1 := Array.repeat 8#usize 0#u32
  let right := Array.repeat 11#usize a1
  let plain1 ←
    fq.F.Insts.Seed_engineCheckBig.fold_loop0
      { start := 0#usize, «end» := 8#usize } «at» plain
  let (x1, y1, left1, right1) ←
    fq.F.Insts.Seed_engineCheckBig.fold_loop1
      { start := 0#usize, «end» := g.size } store1 g.entries g.weights 
      g.size «at» x y plain1 w2 left right
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 8#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) left1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 8#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) right1
  ok (x1, y1)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::second]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.second
  (p : program.Plan) (s : store.Store) (g : check.Groups fq.F)
  (s1 : Slice fq.F) (s2 : Slice fq.F) :
  Result (Slice fq.F)
  := do
  ok s2

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop body 1:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry) (i : Std.Usize)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (y : Array Std.U32 88#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    88#usize)) (Array Std.U32 88#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some m =>
    let i2 ← m * i
    let i3 ← i2 + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) v
        i3
    let i4 ← fq.DEGREE * m
    let i5 ← m + 1#usize
    let i6 ← fq.DEGREE * i5
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) y
        { start := i4, «end» := i6 }
    let f ← check.residues.lanes store1 e.right e.group
    let s1 ← lift (Array.to_slice f)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let y1 := index_mut_back s2
    ok (cont (iter1, y1))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop 1:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (i : Std.Usize) (y : Array Std.U32 88#usize)
  (i1 : Std.Usize) :
  Result (Array Std.U32 88#usize)
  := do
  loop
    (fun (iter1, y1) => fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop0.body
      store1 v i i1 iter1 y1)
    (iter, y)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop body 3:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0.body
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 88#usize)
  (left : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    88#usize) × fq.F) (Array Std.U32 88#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some n =>
    let i ← fq.DEGREE * n
    let i1 ← n + 1#usize
    let i2 ← fq.DEGREE * i1
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) x
        { start := i, «end» := i2 }
    let s1 ← lift (Array.to_slice left)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let x1 := index_mut_back s2
    ok (cont (iter1, x1, left))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop 3:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 88#usize)
  (left : fq.F) :
  Result (Array Std.U32 88#usize)
  := do
  loop
    (fun (iter1, x1, left1) =>
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0.body iter1 x1
      left1)
    (iter, x, left)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop body 4:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop1.body
  (x : Array Std.U32 88#usize) (y : Array Std.U32 88#usize)
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 88#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    88#usize)) (Array Std.U32 88#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some a =>
    let i ← Array.index_usize x a
    let i1 ← Array.index_usize y a
    let i2 ← mldsa.ring.mul i i1
    let a1 ← Array.update p a i2
    ok (cont (iter1, a1))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop 4:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 88#usize)
  (y : Array Std.U32 88#usize) (p : Array Std.U32 88#usize) :
  Result (Array Std.U32 88#usize)
  := do
  loop
    (fun (iter1, p1) =>
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop1.body x y iter1 p1)
    (iter, p)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop body 5:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop2.body
  (p : Array Std.U32 88#usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Array fq.F 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fq.F 8#usize))
    (Array fq.F 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some n =>
    let s ← lift (Array.to_slice p)
    let f ← check.residues.group s n
    let a ← Array.update rows n f
    ok (cont (iter1, a))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop 5:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop2
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 88#usize)
  (rows : Array fq.F 8#usize) :
  Result (Array fq.F 8#usize)
  := do
  loop
    (fun (iter1, rows1) =>
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop2.body p iter1
      rows1)
    (iter, rows)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop body 2:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec fq.F) (i : Std.Usize) (y : Array Std.U32 88#usize)
  (i1 : Std.Usize) (here : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array fq.Sum 64#usize) (x : Array Std.U32 88#usize)
  (p : Array Std.U32 88#usize) (rows : Array fq.F 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fq.Sum
    64#usize) × (Array Std.U32 88#usize) × (Array Std.U32 88#usize) × (Array
    fq.F 8#usize)) ((Array fq.Sum 64#usize) × (Array Std.U32 88#usize) × (Array
    Std.U32 88#usize) × (Array fq.F 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, x, p, rows))
  | some m =>
    let i2 ← m * i
    let i3 ← i2 + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) v
        i3
    let left ← check.residues.lanes store1 e.left e.group
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) v1
        e.weight
    let w ← fq.F.wrapped f
    let x1 ←
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0
        { start := 0#usize, «end» := 8#usize } x left
    let i4 ← 8#usize * fq.DEGREE
    let p1 ←
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop1
        { start := 0#usize, «end» := i4 } x1 y p
    let rows1 ←
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop2
        { start := 0#usize, «end» := 8#usize } p1 rows
    let i5 ← 8#usize * m
    let i6 ← 8#usize * m
    let i7 ← i6 + here
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice fq.Sum)) sums
        { start := i5, «end» := i7 }
    let s1 ← check.residues.add_row s rows1 w
    let sums1 := index_mut_back s1
    ok (cont (iter1, sums1, x1, p1, rows1))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop 2:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec fq.F) (i : Std.Usize)
  (sums : Array fq.Sum 64#usize) (x : Array Std.U32 88#usize)
  (y : Array Std.U32 88#usize) (p : Array Std.U32 88#usize)
  (rows : Array fq.F 8#usize) (i1 : Std.Usize) (here : Std.Usize) :
  Result ((Array fq.Sum 64#usize) × (Array Std.U32 88#usize) × (Array Std.U32
    88#usize) × (Array fq.F 8#usize))
  := do
  loop
    (fun (iter1, sums1, x1, p1, rows1) =>
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1.body store1 v v1 i y i1
      here iter1 sums1 x1 p1 rows1)
    (iter, sums, x, p, rows)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop body 6:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop2.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fq.F)
  (sums : Array fq.Sum 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F)
    × (Array fq.Sum 64#usize)) ((alloc.vec.Vec fq.F) × (Array fq.Sum
    64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sums))
  | some m =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) out m
    let s ← Array.index_usize sums m
    let f1 ← fq.Sum.reduce s
    let f2 ← fq.F.plus f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) out
        m
    let s1 ← fq.Sum.Insts.CoreDefaultDefault.default
    let a ← Array.update sums m s1
    let out1 := index_mut_back f2
    ok (cont (iter1, out1, a))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop 6:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fq.F)
  (sums : Array fq.Sum 64#usize) :
  Result ((alloc.vec.Vec fq.F) × (Array fq.Sum 64#usize))
  := do
  loop
    (fun (iter1, out1, sums1) =>
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop2.body iter1 out1 sums1)
    (iter, out, sums)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop body 7:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop3.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fq.F)
  (sums : Array fq.Sum 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F)
    × (Array fq.Sum 64#usize)) ((alloc.vec.Vec fq.F) × (Array fq.Sum
    64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sums))
  | some m =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) out m
    let s ← Array.index_usize sums m
    let f1 ← fq.Sum.reduce s
    let f2 ← fq.F.plus f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) out
        m
    let s1 ← fq.Sum.Insts.CoreDefaultDefault.default
    let a ← Array.update sums m s1
    let out1 := index_mut_back f2
    ok (cont (iter1, out1, a))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop 7:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop3
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fq.F)
  (sums : Array fq.Sum 64#usize) :
  Result ((alloc.vec.Vec fq.F) × (Array fq.Sum 64#usize))
  := do
  loop
    (fun (iter1, out1, sums1) =>
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop3.body iter1 out1 sums1)
    (iter, out, sums)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop body 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec fq.F) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fq.F)
  (sums : Array fq.Sum 64#usize) (x : Array Std.U32 88#usize)
  (y : Array Std.U32 88#usize) (p : Array Std.U32 88#usize)
  (rows : Array fq.F 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F)
    × (Array fq.Sum 64#usize) × (Array Std.U32 88#usize) × (Array Std.U32
    88#usize) × (Array Std.U32 88#usize) × (Array fq.F 8#usize))
    ((alloc.vec.Vec fq.F) × (Array Std.U32 88#usize) × (Array Std.U32 88#usize)
    × (Array Std.U32 88#usize) × (Array fq.F 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, x, y, p, rows))
  | some i1 =>
    let i2 := alloc.vec.Vec.len v
    let i3 ← i2 - i1
    let here ← core.num.Usize.div_ceil i3 i
    let y1 ←
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop0
        { start := 0#usize, «end» := here } store1 v i y i1
    let (sums1, x1, p1, rows1) ←
      fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop1
        { start := 0#usize, «end» := here } store1 v v1 i sums x y1 p rows i1
        here
    let i4 ← i1 + 1#usize
    let i5 ← check.residues.ROOM
    let i6 ← i4 % i5
    if i6 = 0#usize
    then
      let (out1, sums2) ←
        fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop2
          { start := 0#usize, «end» := 64#usize } out sums1
      ok (cont (iter1, out1, sums2, x1, y1, p1, rows1))
    else
      let i7 ← i1 + 1#usize
      if i7 = i
      then
        let (out1, sums2) ←
          fq.F.Insts.Seed_engineCheckBig.cross_loop0_loop3
            { start := 0#usize, «end» := 64#usize } out sums1
        ok (cont (iter1, out1, sums2, x1, y1, p1, rows1))
      else ok (cont (iter1, out, sums1, x1, y1, p1, rows1))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]: loop 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec fq.F) (i : Std.Usize)
  (out : alloc.vec.Vec fq.F) (sums : Array fq.Sum 64#usize)
  (x : Array Std.U32 88#usize) (y : Array Std.U32 88#usize)
  (p : Array Std.U32 88#usize) (rows : Array fq.F 8#usize) :
  Result ((alloc.vec.Vec fq.F) × (Array Std.U32 88#usize) × (Array Std.U32
    88#usize) × (Array Std.U32 88#usize) × (Array fq.F 8#usize))
  := do
  loop
    (fun (iter1, out1, sums1, x1, y1, p1, rows1) =>
      fq.F.Insts.Seed_engineCheckBig.cross_loop0.body store1 v v1 i iter1 out1
      sums1 x1 y1 p1 rows1)
    (iter, out, sums, x, y, p, rows)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::cross]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.cross
  (p : program.Plan) (store1 : store.Store) (g : check.Groups fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  let out ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO 64#usize
  let s ← fq.Sum.Insts.CoreDefaultDefault.default
  let sums := Array.repeat 64#usize s
  let x := Array.repeat 88#usize 0#u32
  let y := Array.repeat 88#usize 0#u32
  let p1 := Array.repeat 88#usize 0#u32
  let rows := Array.repeat 8#usize fq.F.ZERO
  let (out1, x1, y1, p2, rows1) ←
    fq.F.Insts.Seed_engineCheckBig.cross_loop0
      { start := 0#usize, «end» := g.size } store1 g.entries g.weights 
      g.size out sums x y p1 rows
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) x1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) y1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) p2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fq.F.Insts.ZeroizeDefaultIsZeroes) rows1
  ok out1

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::rows]: loop body 2:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (row : fq.F) (x : fq.F) (y : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × fq.F × fq.F)
    fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some a =>
    let i ← Array.index_usize row a
    let i1 ← Array.index_usize x a
    let i2 ← Array.index_usize y a
    let i3 ← mldsa.ring.mul i1 i2
    let i4 ← mldsa.ring.add i i3
    let a1 ← Array.update row a i4
    ok (cont (iter1, a1, x, y))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::rows]: loop 2:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (row : fq.F) (x : fq.F) (y : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, row1, x1, y1) =>
      fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0_loop0.body iter1 row1 x1
      y1)
    (iter, row, x, y)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::rows]: loop body 1:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize) (row : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let x ← check.residues.lanes store1 w g
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let y ← check.residues.lanes store1 w1 g
    let row1 ←
      fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0_loop0
        { start := 0#usize, «end» := fq.DEGREE } row x y
    ok (cont (iter1, row1))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::rows]: loop 1:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (g : Std.Usize)
  (row : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, row1) => fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0.body
      store1 v g iter1 row1)
    (iter, row)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::rows]: loop body 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.rows_loop0.body
  (store1 : store.Store) (o : Option program.Wire) (o1 : Option program.Public)
  (products : Bool) (iter : core.ops.range.Range Std.Usize) (f : program.Form)
  (rows : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Form ×
    (alloc.vec.Vec fq.F)) (alloc.vec.Vec fq.F))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done rows)
  | some g =>
    let (o3, row) ←
      match f.linear with
      | none => ok (none, fq.F.ZERO)
      | some a =>
        do
        let row1 ← check.residues.lanes store1 a g
        ok (f.linear, row1)
    let row1 ←
      match o with
      | none => ok row
      | some a => do
                  let f1 ← check.residues.lanes store1 a g
                  fq.F.minus row f1
    let row2 ←
      match o1 with
      | none => ok row1
      | some a =>
        do
        let d ← store.Store.public store1 a
        let s ← store.Data.residues d
        let f1 ← check.residues.group s g
        fq.F.minus row1 f1
    let i ← if products
            then ok (alloc.vec.Vec.len f.products)
            else ok 0#usize
    let row3 ←
      fq.F.Insts.Seed_engineCheckBig.rows_loop0_loop0
        { start := 0#usize, «end» := i } store1 f.products g row2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) rows
        g
    let rows1 := index_mut_back row3
    ok (cont (iter1, { f with linear := o3 }, rows1))

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::rows]: loop 0:
    Source: 'seed-engine/src/check/residues.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.rows_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (f : program.Form) (o : Option program.Wire) (o1 : Option program.Public)
  (products : Bool) (rows : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, f1, rows1) => fq.F.Insts.Seed_engineCheckBig.rows_loop0.body
      store1 o o1 products iter1 f1 rows1)
    (iter, f, rows)

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::rows]:
    Source: 'seed-engine/src/check/residues.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.rows
  (p : program.Plan) (store1 : store.Store) (line : program.Line)
  (weights : Slice fq.F) (products : Bool) :
  Result fq.F
  := do
  let i ← core.num.Usize.div_ceil line.count fq.DEGREE
  let rows ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
  let i1 := alloc.vec.Vec.len rows
  let rows1 ←
    fq.F.Insts.Seed_engineCheckBig.rows_loop0 { start := 0#usize, «end» := i1 }
      store1 line.form line.wire line.public products rows
  let i2 := alloc.vec.Vec.len rows1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      fq.F) weights { «end» := i2 }
  let s1 := alloc.vec.Vec.deref rows1
  let out ← fq.F.dot s s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fq.F.Insts.ZeroizeDefaultIsZeroes) rows1
  ok out

/-- [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}::PACK]
    Source: 'seed-engine/src/check/residues.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.fq.F.Insts.Seed_engineCheckBig.PACK : Std.Usize := fq.DEGREE

/-- Trait implementation: [seed_engine::check::residues::{impl seed_engine::check::Big for seed_engine::fq::F}]
    Source: 'seed-engine/src/check/residues.rs' -/
@[reducible]
impl_def fq.F.Insts.Seed_engineCheckBig : check.Big fq.F := {
  PACK := ok fq.F.Insts.Seed_engineCheckBig.PACK
  WholeInst := fq.F.Insts.Seed_engineCheckWhole
  rows := fq.F.Insts.Seed_engineCheckBig.rows
  joined := check.Big.joined.default fq.F.Insts.Seed_engineCheckBig
  star := check.Big.star.default
  lower := check.Big.lower.default
  starred := check.Big.starred.default
  pairs := check.Big.pairs.default fq.F.Insts.Seed_engineCheckBig
  cross := fq.F.Insts.Seed_engineCheckBig.cross
  fold := fq.F.Insts.Seed_engineCheckBig.fold
  second := fq.F.Insts.Seed_engineCheckBig.second
}

/-- [seed_engine::check::short::group]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.check.short.group
  (values : Slice Std.U32) («at» : Std.Usize) : Result fp.P := do
  let i ← «at» + 1#usize
  let i1 ← fp.DEGREE * i
  let i2 := Slice.len values
  if i1 <= i2
  then
    let a := fp.P.ZERO
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i3 ← fp.DEGREE * «at»
    let i4 ← «at» + 1#usize
    let i5 ← fp.DEGREE * i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := i3, «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    ok a1
  else
    let a := fp.P.ZERO
    let i3 := Slice.len values
    let i4 ← fp.DEGREE * «at»
    let i5 ← i3 - i4
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a
        { «end» := i5 }
    let i6 ← fp.DEGREE * «at»
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) values
        { start := i6 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := index_mut_back s2
    ok a1

/-- [seed_engine::check::short::lanes]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.check.short.lanes
  (store1 : store.Store) (w : program.Wire) («at» : Std.Usize) :
  Result fp.P
  := do
  let d ← store.Store.point store1 w
  let s ← store.Data.residues d
  check.short.group s «at»

/-- [seed_engine::check::short::each]: loop body 0:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.short.each_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : fp.P) (y : fp.P)
  (out : Array Std.U32 26#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P × fp.P × (Array
    Std.U32 26#usize)) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Array.index_usize x a
    let i1 ← Array.index_usize y a
    let i2 ← fp.mul i i1
    let a1 ← Array.update out a i2
    ok (cont (iter1, x, y, a1))

/-- [seed_engine::check::short::each]: loop 0:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.check.short.each_loop
  (iter : core.ops.range.Range Std.Usize) (x : fp.P) (y : fp.P)
  (out : Array Std.U32 26#usize) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, x1, y1, out1) => check.short.each_loop.body iter1 x1 y1 out1)
    (iter, x, y, out)

/-- [seed_engine::check::short::each]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.check.short.each (x : fp.P) (y : fp.P) : Result fp.P := do
  let out := Array.repeat 26#usize 0#u32
  let out1 ←
    check.short.each_loop { start := 0#usize, «end» := fp.DEGREE } x y out
  ok out1

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::mix]: loop body 0:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.mix_loop0.body
  (w : Slice fp.P) (iter : core.ops.range.Range Std.Usize)
  (padded : Array fp.Padded 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fp.Padded
    8#usize)) (Array fp.Padded 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done padded)
  | some m =>
    let p ← Slice.index_usize w m
    let p1 ← fp.P.padded p
    let a ← Array.update padded m p1
    ok (cont (iter1, a))

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::mix]: loop 0:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.mix_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice fp.P)
  (padded : Array fp.Padded 8#usize) :
  Result (Array fp.Padded 8#usize)
  := do
  loop
    (fun (iter1, padded1) => fp.P.Insts.Seed_engineCheckWhole.mix_loop0.body w
      iter1 padded1)
    (iter, padded)

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::mix]: loop body 2:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body
  (v : Slice fp.P) (size : Std.Usize) (padded : Array fp.Padded 8#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : fp.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Sum) fp.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let i1 ← m * size
    let i2 ← i1 + i
    let p ← Slice.index_usize v i2
    let p1 ← Array.index_usize padded m
    let sum1 ← fp.Sum.add_product sum p p1
    ok (cont (iter1, sum1))

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::mix]: loop 2:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.mix_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice fp.P) (size : Std.Usize)
  (padded : Array fp.Padded 8#usize) (i : Std.Usize) (sum : fp.Sum) :
  Result fp.Sum
  := do
  loop
    (fun (iter1, sum1) => fp.P.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body
      v size padded i iter1 sum1)
    (iter, sum)

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::mix]: loop body 1:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.mix_loop1.body
  (w : Slice fp.P) (size : Std.Usize) (padded : Array fp.Padded 8#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Slice fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fp.P)) (Slice
    fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let sum ← fp.Sum.Insts.CoreDefaultDefault.default
    let i1 := Slice.len w
    let sum1 ←
      fp.P.Insts.Seed_engineCheckWhole.mix_loop1_loop0
        { start := 0#usize, «end» := i1 } v size padded i sum
    let p ← fp.Sum.reduce sum1
    let s ← Slice.update v i p
    ok (cont (iter1, s))

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::mix]: loop 1:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.mix_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Slice fp.P) (w : Slice fp.P)
  (size : Std.Usize) (padded : Array fp.Padded 8#usize) :
  Result (Slice fp.P)
  := do
  loop
    (fun (iter1, v1) => fp.P.Insts.Seed_engineCheckWhole.mix_loop1.body w size
      padded iter1 v1)
    (iter, v)

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::mix]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.mix
  (v : Slice fp.P) (w : Slice fp.P) (size : Std.Usize) (count : Std.Usize) :
  Result (Slice fp.P)
  := do
  let p ← fp.Padded.Insts.CoreDefaultDefault.default
  let padded := Array.repeat 8#usize p
  let i := Slice.len w
  let padded1 ←
    fp.P.Insts.Seed_engineCheckWhole.mix_loop0 { start := 0#usize, «end» := i }
      w padded
  fp.P.Insts.Seed_engineCheckWhole.mix_loop1
    { start := 0#usize, «end» := count } v w size padded1

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::wrap]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.wrap
  (v : alloc.vec.Vec fp.P) : Result store.Data := do
  ok (store.Data.P v)

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::of]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.of
  (data : store.Data) : Result (Slice fp.P) := do
  store.Data.p data

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::dot]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.dot
  (a : Slice fp.P) (b : Slice fp.P) : Result fp.P := do
  fp.P.dot a b

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::basis]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.basis
  (n : Std.Usize) («at» : fp.P) : Result (alloc.vec.Vec fp.P) := do
  fp.P.basis n «at»

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::is_node]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.is_node (self : fp.P) : Result Bool := do
  fp.P.is_node self

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::node]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.node (m : Std.Usize) : Result fp.P := do
  let i ← lift (UScalar.cast .U32 m)
  fp.P.embed i

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::draw_many]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.draw_many
  (s : mldsa.keccak.Stream) (count : Std.Usize) (out : alloc.vec.Vec fp.P) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec fp.P))
  := do
  let i ← fp.DEGREE * count
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
  let (s2, s3) ← fp.residues s s1
  let values1 := deref_mut_back s3
  let s4 := alloc.vec.Vec.deref values1
  let v ← fp.elements s4
  let s5 := alloc.vec.Vec.deref v
  let out1 ← alloc.vec.Vec.extend_from_slice fp.P.Insts.CoreCloneClone out s5
  ok (s2, out1)

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::times]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.times
  (self : fp.P) (b : fp.P) : Result fp.P := do
  fp.P.times self b

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::minus]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.minus
  (self : fp.P) (b : fp.P) : Result fp.P := do
  fp.P.minus self b

/-- [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}::plus]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole.plus
  (self : fp.P) (b : fp.P) : Result fp.P := do
  fp.P.plus self b

/-- Trait implementation: [seed_engine::check::short::{impl seed_engine::check::Whole for seed_engine::fp::P}]
    Source: 'seed-engine/src/check/short.rs' -/
@[reducible]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckWhole : check.Whole fp.P := {
  coremarkerCopyInst := fp.P.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := fp.P.Insts.ZeroizeDefaultIsZeroes
  plus := fp.P.Insts.Seed_engineCheckWhole.plus
  minus := fp.P.Insts.Seed_engineCheckWhole.minus
  times := fp.P.Insts.Seed_engineCheckWhole.times
  draw_many := fp.P.Insts.Seed_engineCheckWhole.draw_many
  node := fp.P.Insts.Seed_engineCheckWhole.node
  is_node := fp.P.Insts.Seed_engineCheckWhole.is_node
  basis := fp.P.Insts.Seed_engineCheckWhole.basis
  dot := fp.P.Insts.Seed_engineCheckWhole.dot
  of := fp.P.Insts.Seed_engineCheckWhole.of
  wrap := fp.P.Insts.Seed_engineCheckWhole.wrap
  mix := fp.P.Insts.Seed_engineCheckWhole.mix
}

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::fold]: loop body 1:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec fp.P) (i : Std.Usize) («at» : Slice fp.P)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Array fp.P 8#usize) (left : Array fp.P 8#usize)
  (right : Array fp.P 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fp.P 8#usize)
    × (Array fp.P 8#usize) × (Array fp.P 8#usize)) ((Array fp.P 8#usize) ×
    (Array fp.P 8#usize) × (Array fp.P 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, left, right))
  | some m =>
    let i2 ← m * i
    let i3 ← i2 + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) v
        i3
    let p ← check.short.lanes store1 e.left e.group
    let p1 ← check.short.lanes store1 e.right e.group
    let a ← Array.update left m p
    let a1 ← Array.update right m p1
    let p2 ← Slice.index_usize «at» m
    let p3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) v1
        e.weight
    let p4 ← fp.P.times p2 p3
    let a2 ← Array.update w m p4
    ok (cont (iter1, a2, a, a1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::fold]: loop 1:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec fp.P) (i : Std.Usize)
  («at» : Slice fp.P) (w : Array fp.P 8#usize) (left : Array fp.P 8#usize)
  (right : Array fp.P 8#usize) (i1 : Std.Usize) :
  Result ((Array fp.P 8#usize) × (Array fp.P 8#usize) × (Array fp.P 8#usize))
  := do
  loop
    (fun (iter1, w1, left1, right1) =>
      fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop0.body store1 v v1 i «at»
      i1 iter1 w1 left1 right1)
    (iter, w, left, right)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::fold]: loop body 3:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1_loop0.body
  («at» : Slice fp.P) (w : Array fp.P 8#usize) (left : Array fp.P 8#usize)
  (right : Array fp.P 8#usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : fp.Sum) (q : fp.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Sum × fp.Sum)
    (fp.Sum × fp.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, q))
  | some m =>
    let p1 ← Array.index_usize left m
    let i ← Array.index_usize p1 a
    let p2 ← Array.index_usize w m
    let p3 ← fp.Sum.add_shifted p i a p2
    let p4 ← Array.index_usize right m
    let i1 ← Array.index_usize p4 a
    let p5 ← Slice.index_usize «at» m
    let q1 ← fp.Sum.add_shifted q i1 0#usize p5
    ok (cont (iter1, p3, q1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::fold]: loop 3:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : Slice fp.P)
  (w : Array fp.P 8#usize) (left : Array fp.P 8#usize)
  (right : Array fp.P 8#usize) (a : Std.Usize) (p : fp.Sum) (q : fp.Sum) :
  Result (fp.Sum × fp.Sum)
  := do
  loop
    (fun (iter1, p1, q1) =>
      fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1_loop0.body «at» w left
      right a iter1 p1 q1)
    (iter, p, q)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::fold]: loop body 2:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1.body
  («at» : Slice fp.P) (w : Array fp.P 8#usize) (left : Array fp.P 8#usize)
  (right : Array fp.P 8#usize) (here : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec fp.P)
  (y : alloc.vec.Vec fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P)
    × (alloc.vec.Vec fp.P)) ((alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.P)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some a =>
    let p ← fp.Sum.Insts.CoreDefaultDefault.default
    let q ← fp.Sum.Insts.CoreDefaultDefault.default
    let (p1, q1) ←
      fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1_loop0
        { start := 0#usize, «end» := here } «at» w left right a p q
    let p2 ← fp.Sum.reduce p1
    let x1 ← alloc.vec.Vec.push x p2
    let p3 ← fp.Sum.reduce q1
    let y1 ← alloc.vec.Vec.push y p3
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::fold]: loop 2:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) («at» : Slice fp.P)
  (x : alloc.vec.Vec fp.P) (y : alloc.vec.Vec fp.P) (w : Array fp.P 8#usize)
  (left : Array fp.P 8#usize) (right : Array fp.P 8#usize) (here : Std.Usize) :
  Result ((alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.P))
  := do
  loop
    (fun (iter1, x1, y1) =>
      fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1.body «at» w left right
      here iter1 x1 y1)
    (iter, x, y)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::fold]: loop body 0:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.fold_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec fp.P) (i : Std.Usize) («at» : Slice fp.P)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec fp.P)
  (y : alloc.vec.Vec fp.P) (w : Array fp.P 8#usize) (left : Array fp.P 8#usize)
  (right : Array fp.P 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P)
    × (alloc.vec.Vec fp.P) × (Array fp.P 8#usize) × (Array fp.P 8#usize) ×
    (Array fp.P 8#usize)) ((alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.P) × (Array
    fp.P 8#usize) × (Array fp.P 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, left, right))
  | some i1 =>
    let i2 := alloc.vec.Vec.len v
    let i3 ← i2 - i1
    let here ← core.num.Usize.div_ceil i3 i
    let (w1, left1, right1) ←
      fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop0
        { start := 0#usize, «end» := here } store1 v v1 i «at» w left right i1
    let (x1, y1) ←
      fp.P.Insts.Seed_engineCheckBig.fold_loop0_loop1
        { start := 0#usize, «end» := fp.DEGREE } «at» x y w1 left1 right1 here
    ok (cont (iter1, x1, y1, w1, left1, right1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::fold]: loop 0:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.fold_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec fp.P) (i : Std.Usize)
  («at» : Slice fp.P) (x : alloc.vec.Vec fp.P) (y : alloc.vec.Vec fp.P)
  (w : Array fp.P 8#usize) (left : Array fp.P 8#usize)
  (right : Array fp.P 8#usize) :
  Result ((alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.P) × (Array fp.P 8#usize) ×
    (Array fp.P 8#usize))
  := do
  loop
    (fun (iter1, x1, y1, w1, left1, right1) =>
      fp.P.Insts.Seed_engineCheckBig.fold_loop0.body store1 v v1 i «at» iter1
      x1 y1 w1 left1 right1)
    (iter, x, y, w, left, right)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::fold]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.fold
  (p : program.Plan) (store1 : store.Store) (g : check.Groups fp.P)
  («at» : Slice fp.P) (s : Slice fp.P) (x : alloc.vec.Vec fp.P)
  (y : alloc.vec.Vec fp.P) :
  Result ((alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.P))
  := do
  let w := Array.repeat 8#usize fp.P.ZERO
  let left := Array.repeat 8#usize fp.P.ZERO
  let right := Array.repeat 8#usize fp.P.ZERO
  let (x1, y1, left1, right1) ←
    fp.P.Insts.Seed_engineCheckBig.fold_loop0
      { start := 0#usize, «end» := g.size } store1 g.entries g.weights 
      g.size «at» x y w left right
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fp.P.Insts.ZeroizeDefaultIsZeroes) left1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fp.P.Insts.ZeroizeDefaultIsZeroes) right1
  ok (x1, y1)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::second]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.second
  (p : program.Plan) (s : store.Store) (g : check.Groups fp.P)
  (s1 : Slice fp.P) (s2 : Slice fp.P) :
  Result (Slice fp.P)
  := do
  ok s2

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop body 1:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry) (i : Std.Usize)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (y : Array fp.P 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fp.P 8#usize))
    (Array fp.P 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some m =>
    let i2 ← m * i
    let i3 ← i2 + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) v
        i3
    let p ← check.short.lanes store1 e.right e.group
    let a ← Array.update y m p
    ok (cont (iter1, a))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop 1:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (i : Std.Usize) (y : Array fp.P 8#usize)
  (i1 : Std.Usize) :
  Result (Array fp.P 8#usize)
  := do
  loop
    (fun (iter1, y1) => fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop0.body
      store1 v i i1 iter1 y1)
    (iter, y)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop body 3:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0.body
  (y : Array fp.P 8#usize) (m : Std.Usize) (left : fp.P) (weight : fp.Padded)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec fp.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    fp.Sum)) (alloc.vec.Vec fp.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some n =>
    let i ← 8#usize * m
    let i1 ← i + n
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.Sum)
        sums i1
    let p ← Array.index_usize y n
    let p1 ← check.short.each left p
    let s1 ← fp.Sum.add_product s p1 weight
    let sums1 := index_mut_back s1
    ok (cont (iter1, sums1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop 3:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec fp.Sum)
  (y : Array fp.P 8#usize) (m : Std.Usize) (left : fp.P) (weight : fp.Padded) :
  Result (alloc.vec.Vec fp.Sum)
  := do
  loop
    (fun (iter1, sums1) =>
      fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0.body y m left
      weight iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop body 2:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec fp.P) (i : Std.Usize) (y : Array fp.P 8#usize)
  (i1 : Std.Usize) (here : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec fp.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    fp.Sum)) (alloc.vec.Vec fp.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some m =>
    let i2 ← m * i
    let i3 ← i2 + i1
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Entry) v
        i3
    let left ← check.short.lanes store1 e.left e.group
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) v1
        e.weight
    let weight ← fp.P.padded p
    let sums1 ←
      fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1_loop0
        { start := 0#usize, «end» := here } sums y m left weight
    ok (cont (iter1, sums1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop 2:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec fp.P) (i : Std.Usize)
  (sums : alloc.vec.Vec fp.Sum) (y : Array fp.P 8#usize) (i1 : Std.Usize)
  (here : Std.Usize) :
  Result (alloc.vec.Vec fp.Sum)
  := do
  loop
    (fun (iter1, sums1) =>
      fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1.body store1 v v1 i y i1
      here iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop body 4:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop2.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fp.P)
  (sums : alloc.vec.Vec fp.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P)
    × (alloc.vec.Vec fp.Sum)) ((alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.Sum)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sums))
  | some m =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) out m
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.Sum) sums m
    let p1 ← fp.Sum.reduce s
    let p2 ← fp.P.plus p p1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.P) out
        m
    let s1 ← fp.Sum.Insts.CoreDefaultDefault.default
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.Sum)
        sums m
    let sums1 := index_mut_back1 s1
    let out1 := index_mut_back p2
    ok (cont (iter1, out1, sums1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop 4:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fp.P)
  (sums : alloc.vec.Vec fp.Sum) :
  Result ((alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.Sum))
  := do
  loop
    (fun (iter1, out1, sums1) =>
      fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop2.body iter1 out1 sums1)
    (iter, out, sums)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop body 5:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop3.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fp.P)
  (sums : alloc.vec.Vec fp.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P)
    × (alloc.vec.Vec fp.Sum)) ((alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.Sum)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sums))
  | some m =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) out m
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.Sum) sums m
    let p1 ← fp.Sum.reduce s
    let p2 ← fp.P.plus p p1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.P) out
        m
    let s1 ← fp.Sum.Insts.CoreDefaultDefault.default
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.Sum)
        sums m
    let sums1 := index_mut_back1 s1
    let out1 := index_mut_back p2
    ok (cont (iter1, out1, sums1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop 5:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop3
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fp.P)
  (sums : alloc.vec.Vec fp.Sum) :
  Result ((alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.Sum))
  := do
  loop
    (fun (iter1, out1, sums1) =>
      fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop3.body iter1 out1 sums1)
    (iter, out, sums)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop body 0:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec check.Entry)
  (v1 : alloc.vec.Vec fp.P) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fp.P)
  (sums : alloc.vec.Vec fp.Sum) (y : Array fp.P 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P)
    × (alloc.vec.Vec fp.Sum) × (Array fp.P 8#usize)) ((alloc.vec.Vec fp.P) ×
    (alloc.vec.Vec fp.Sum) × (Array fp.P 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sums, y))
  | some i1 =>
    let i2 := alloc.vec.Vec.len v
    let i3 ← i2 - i1
    let here ← core.num.Usize.div_ceil i3 i
    let y1 ←
      fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop0
        { start := 0#usize, «end» := here } store1 v i y i1
    let sums1 ←
      fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop1
        { start := 0#usize, «end» := here } store1 v v1 i sums y1 i1 here
    let i4 ← i1 + 1#usize
    let i5 ← i4 % fp.TERMS
    if i5 = 0#usize
    then
      let (out1, sums2) ←
        fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop2
          { start := 0#usize, «end» := 64#usize } out sums1
      ok (cont (iter1, out1, sums2, y1))
    else
      let i6 ← i1 + 1#usize
      if i6 = i
      then
        let (out1, sums2) ←
          fp.P.Insts.Seed_engineCheckBig.cross_loop0_loop3
            { start := 0#usize, «end» := 64#usize } out sums1
        ok (cont (iter1, out1, sums2, y1))
      else ok (cont (iter1, out, sums1, y1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]: loop 0:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec check.Entry) (v1 : alloc.vec.Vec fp.P) (i : Std.Usize)
  (out : alloc.vec.Vec fp.P) (sums : alloc.vec.Vec fp.Sum)
  (y : Array fp.P 8#usize) :
  Result ((alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.Sum) × (Array fp.P 8#usize))
  := do
  loop
    (fun (iter1, out1, sums1, y1) =>
      fp.P.Insts.Seed_engineCheckBig.cross_loop0.body store1 v v1 i iter1 out1
      sums1 y1)
    (iter, out, sums, y)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::cross]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.cross
  (p : program.Plan) (store1 : store.Store) (g : check.Groups fp.P) :
  Result (alloc.vec.Vec fp.P)
  := do
  let out ← alloc.vec.from_elem fp.P.Insts.CoreCloneClone fp.P.ZERO 64#usize
  let s ← fp.Sum.Insts.CoreDefaultDefault.default
  let sums ← alloc.vec.from_elem fp.Sum.Insts.CoreCloneClone s 64#usize
  let y := Array.repeat 8#usize fp.P.ZERO
  let (out1, sums1, y1) ←
    fp.P.Insts.Seed_engineCheckBig.cross_loop0
      { start := 0#usize, «end» := g.size } store1 g.entries g.weights 
      g.size out sums y
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fp.P.Insts.ZeroizeDefaultIsZeroes) y1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fp.Sum.Insts.ZeroizeDefaultIsZeroes) sums1
  ok out1

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::joined]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.joined
  (p : program.Plan) (store1 : store.Store) (line : program.Line)
  (w : Slice fp.P) (x : alloc.vec.Vec fp.P) (y : alloc.vec.Vec fp.P) :
  Result (fp.P × (alloc.vec.Vec fp.P) × (alloc.vec.Vec fp.P))
  := do
  check.dots.shorts store1 line w x y

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::rows]: loop body 1:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.rows_loop0_loop0.body
  (store1 : store.Store) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize) (row : fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P) fp.P)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some t =>
    let (left, right) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let p ← check.short.lanes store1 left g
    let p1 ← check.short.lanes store1 right g
    let p2 ← check.short.each p p1
    let row1 ← fp.P.plus row p2
    ok (cont (iter1, row1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::rows]: loop 1:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (g : Std.Usize)
  (row : fp.P) :
  Result fp.P
  := do
  loop
    (fun (iter1, row1) => fp.P.Insts.Seed_engineCheckBig.rows_loop0_loop0.body
      store1 v g iter1 row1)
    (iter, row)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::rows]: loop body 0:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.rows_loop0.body
  (store1 : store.Store) (o : Option program.Wire) (o1 : Option program.Public)
  (products : Bool) (iter : core.ops.range.Range Std.Usize) (f : program.Form)
  (rows : alloc.vec.Vec fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Form ×
    (alloc.vec.Vec fp.P)) (alloc.vec.Vec fp.P))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done rows)
  | some g =>
    let (o3, row) ←
      match f.linear with
      | none => ok (none, fp.P.ZERO)
      | some a =>
        do
        let row1 ← check.short.lanes store1 a g
        ok (f.linear, row1)
    let row1 ←
      match o with
      | none => ok row
      | some a => do
                  let p ← check.short.lanes store1 a g
                  fp.P.minus row p
    let row2 ←
      match o1 with
      | none => ok row1
      | some a =>
        do
        let d ← store.Store.public store1 a
        let s ← store.Data.residues d
        let p ← check.short.group s g
        fp.P.minus row1 p
    let i ← if products
            then ok (alloc.vec.Vec.len f.products)
            else ok 0#usize
    let row3 ←
      fp.P.Insts.Seed_engineCheckBig.rows_loop0_loop0
        { start := 0#usize, «end» := i } store1 f.products g row2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.P) rows
        g
    let rows1 := index_mut_back row3
    ok (cont (iter1, { f with linear := o3 }, rows1))

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::rows]: loop 0:
    Source: 'seed-engine/src/check/short.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.rows_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (f : program.Form) (o : Option program.Wire) (o1 : Option program.Public)
  (products : Bool) (rows : alloc.vec.Vec fp.P) :
  Result (alloc.vec.Vec fp.P)
  := do
  loop
    (fun (iter1, f1, rows1) => fp.P.Insts.Seed_engineCheckBig.rows_loop0.body
      store1 o o1 products iter1 f1 rows1)
    (iter, f, rows)

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::rows]:
    Source: 'seed-engine/src/check/short.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.rows
  (p : program.Plan) (store1 : store.Store) (line : program.Line)
  (weights : Slice fp.P) (products : Bool) :
  Result fp.P
  := do
  let i ← core.num.Usize.div_ceil line.count fp.DEGREE
  let rows ← alloc.vec.from_elem fp.P.Insts.CoreCloneClone fp.P.ZERO i
  let i1 := alloc.vec.Vec.len rows
  let rows1 ←
    fp.P.Insts.Seed_engineCheckBig.rows_loop0 { start := 0#usize, «end» := i1 }
      store1 line.form line.wire line.public products rows
  let i2 := alloc.vec.Vec.len rows1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      fp.P) weights { «end» := i2 }
  let s1 := alloc.vec.Vec.deref rows1
  let out ← fp.P.dot s s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fp.P.Insts.ZeroizeDefaultIsZeroes) rows1
  ok out

/-- [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}::PACK]
    Source: 'seed-engine/src/check/short.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.fp.P.Insts.Seed_engineCheckBig.PACK : Std.Usize := fp.DEGREE

/-- Trait implementation: [seed_engine::check::short::{impl seed_engine::check::Big for seed_engine::fp::P}]
    Source: 'seed-engine/src/check/short.rs' -/
@[reducible]
impl_def fp.P.Insts.Seed_engineCheckBig : check.Big fp.P := {
  PACK := ok fp.P.Insts.Seed_engineCheckBig.PACK
  WholeInst := fp.P.Insts.Seed_engineCheckWhole
  rows := fp.P.Insts.Seed_engineCheckBig.rows
  joined := fp.P.Insts.Seed_engineCheckBig.joined
  star := check.Big.star.default
  lower := check.Big.lower.default
  starred := check.Big.starred.default
  pairs := check.Big.pairs.default fp.P.Insts.Seed_engineCheckBig
  cross := fp.P.Insts.Seed_engineCheckBig.cross
  fold := fp.P.Insts.Seed_engineCheckBig.fold
  second := fp.P.Insts.Seed_engineCheckBig.second
}

/-- [seed_engine::check::{impl core::clone::Clone for seed_engine::check::Entry}::clone]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Entry.Insts.CoreCloneClone.clone
  (self : check.Entry) : Result check.Entry := do
  ok self

/-- Trait implementation: [seed_engine::check::{impl core::clone::Clone for seed_engine::check::Entry}]
    Source: 'seed-engine/src/check.rs' -/
@[reducible]
def _root_.seed_engine.check.Entry.Insts.CoreCloneClone : core.clone.Clone check.Entry := {
  clone := check.Entry.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::check::{impl core::marker::Copy for seed_engine::check::Entry}]
    Source: 'seed-engine/src/check.rs' -/
@[reducible]
def _root_.seed_engine.check.Entry.Insts.CoreMarkerCopy : core.marker.Copy check.Entry := {
  cloneInst := check.Entry.Insts.CoreCloneClone
}

/-- [seed_engine::check::{impl core::ops::drop::Drop for seed_engine::check::Side<T>}::drop]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Side.Insts.CoreOpsDropDrop.drop
  {T : Type} (BigInst : check.Big T) (self : check.Side T) :
  Result (check.Side T)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) self.x
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) self.y
  let t ←
    zeroize.Zeroize.Blanket.zeroize
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst self.z
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) self.others
  ok { self with x := v, y := v1, z := t, others := v2 }

/-- Trait implementation: [seed_engine::check::{impl core::ops::drop::Drop for seed_engine::check::Side<T>}]
    Source: 'seed-engine/src/check.rs' -/
@[reducible]
def _root_.seed_engine.check.Side.Insts.CoreOpsDropDrop {T : Type} (BigInst : check.Big T) :
  core.ops.drop.Drop (check.Side T) := {
  drop := check.Side.Insts.CoreOpsDropDrop.drop BigInst
}

/-- [seed_engine::check::fold_whole]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.fold_whole
  {T : Type} (WholeInst : check.Whole T) (v : alloc.vec.Vec T) («at» : Slice T)
  (size : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  let i := alloc.vec.Vec.len v
  let blocks ← core.num.Usize.div_ceil i size
  let i1 := alloc.vec.Vec.len v
  let i2 ← blocks - 1#usize
  let i3 ← i2 * size
  let full ← i1 - i3
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      T) «at» { «end» := blocks }
  let s2 ← WholeInst.mix s s1 size full
  let v1 ←
    if full < size
    then
      do
      let v2 := deref_mut_back s2
      let (s3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
          T) v2 { start := full }
      let i4 ← blocks - 1#usize
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice T) «at» { «end» := i4 }
      let i5 ← size - full
      let s5 ← WholeInst.mix s3 s4 size i5
      ok (index_mut_back s5)
    else ok (deref_mut_back s2)
  let (s3, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      v1 { start := size }
  let s4 ←
    Slice.Insts.ZeroizeZeroize.zeroize WholeInst.zeroizeDefaultIsZeroesInst s3
  let v2 := index_mut_back s4
  alloc.vec.Vec.truncate Global v2 size

/-- [seed_engine::check::weights]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.weights_loop.body
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (without : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (weights : alloc.vec.Vec T)
  (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize)) (mldsa.keccak.Stream ×
    (alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, weights, starts))
  | some i =>
    let i1 := alloc.vec.Vec.len v
    let (small1, i2) ←
      if i < i1
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v i
        ok (true, i3)
      else
        do
        let i3 := alloc.vec.Vec.len v
        let i4 ← i - i3
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v1 i4
        ok (false, i5)
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i2
    let i3 := alloc.vec.Vec.len weights
    let starts1 ← alloc.vec.Vec.push starts i3
    if small1
    then
      let i4 ← BigInst.PACK
      let i5 ← program.Line.groups line i4
      let (coins1, weights1) ← BigInst.WholeInst.draw_many coins i5 weights
      let i6 ← rule.ROW_WEIGHTS
      let i7 ← lift (i6 ||| line.rule)
      let b ← rule.off without i7
      if b
      then
        let i8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            starts1 i
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice T) weights1
            { start := i8 }
        let i9 ← lift (without &&& line.rule)
        let i10 ← lift (UScalar.cast_fromBool .Usize (i9 = 0#u64))
        let t ← BigInst.WholeInst.node i10
        let s1 ←
          core.slice.Slice.fill BigInst.WholeInst.coremarkerCopyInst.cloneInst
            s t
        let weights2 := index_mut_back s1
        ok (cont (iter1, coins1, weights2, starts1))
      else ok (cont (iter1, coins1, weights1, starts1))
    else
      let (coins1, weights1) ←
        BigInst.WholeInst.draw_many coins line.count weights
      let i4 ← rule.ROW_WEIGHTS
      let i5 ← lift (i4 ||| line.rule)
      let b ← rule.off without i5
      if b
      then
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            starts1 i
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice T) weights1
            { start := i6 }
        let i7 ← lift (without &&& line.rule)
        let i8 ← lift (UScalar.cast_fromBool .Usize (i7 = 0#u64))
        let t ← BigInst.WholeInst.node i8
        let s1 ←
          core.slice.Slice.fill BigInst.WholeInst.coremarkerCopyInst.cloneInst
            s t
        let weights2 := index_mut_back s1
        ok (cont (iter1, coins1, weights2, starts1))
      else ok (cont (iter1, coins1, weights1, starts1))

/-- [seed_engine::check::weights]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.weights_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (coins : mldsa.keccak.Stream)
  (without : Std.U64) (weights : alloc.vec.Vec T)
  (starts : alloc.vec.Vec Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, coins1, weights1, starts1) => check.weights_loop.body BigInst
      plan v v1 without iter1 coins1 weights1 starts1)
    (iter, coins, weights, starts)

/-- [seed_engine::check::weights]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.weights
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (folds : program.Folds) (coins : mldsa.keccak.Stream) (without : Std.U64) :
  Result (((alloc.vec.Vec T) × (alloc.vec.Vec Std.Usize)) ×
    mldsa.keccak.Stream)
  := do
  let i := alloc.vec.Vec.len folds.small
  let i1 := alloc.vec.Vec.len folds.whole
  let i2 ← i + i1
  let (coins1, weights, starts) ←
    check.weights_loop BigInst { start := 0#usize, «end» := i2 } plan
      folds.small folds.whole coins without (alloc.vec.Vec.new T)
      (alloc.vec.Vec.new Std.Usize)
  ok ((weights, starts), coins1)

/-- [seed_engine::check::add_small]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_small_loop.body
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (store1 : store.Store) (r : program.Ring) (i : Std.Usize)
  (v : alloc.vec.Vec program.Wire) (w : Slice T)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k1 =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let part ← program.Form.impl.linear w1
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w2
    let part1 ← program.Line.plain (r, i) part (none, none) none 0#u64
    let t ← Slice.index_usize sums n.slot
    let t1 ← BigInst.rows plan store1 part1 w false
    let t2 ← BigInst.WholeInst.plus t t1
    let s ← Slice.update sums n.slot t2
    ok (cont (iter1, s))

/-- [seed_engine::check::add_small]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_small_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (store1 : store.Store) (r : program.Ring)
  (i : Std.Usize) (v : alloc.vec.Vec program.Wire) (w : Slice T)
  (sums : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, sums1) => check.add_small_loop.body BigInst plan store1 r i v
      w iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::add_small]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.add_small
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (store1 : store.Store) (line : program.Line) (w : Slice T)
  (p : (Bool × Bool)) (sums : Slice T) :
  Result (Slice T)
  := do
  let (folded, alone) := p
  let (line1, slot) ←
    if alone
    then ok (line, 0#usize)
    else
      do
      let slot1 ← lift (core.option.Option.unwrap_or line.slot 0#usize)
      ok (line, slot1)
  let b := core.option.Option.is_none line1.dot
  let sums1 ←
    if b
    then
      do
      let t ← Slice.index_usize sums slot
      let t1 ← BigInst.rows plan store1 line1 w (¬ folded)
      let t2 ← BigInst.WholeInst.plus t t1
      Slice.update sums slot t2
    else
      if folded
      then ok sums
      else
        do
        let i ← program.Line.joined line1
        let x := alloc.vec.Vec.with_capacity T i
        let i1 ← program.Line.joined line1
        let y := alloc.vec.Vec.with_capacity T i1
        let (linear, x1, y1) ← BigInst.joined plan store1 line1 w x y
        let t ← Slice.index_usize sums slot
        let t1 ← BigInst.WholeInst.plus t linear
        let s := alloc.vec.Vec.deref x1
        let s1 := alloc.vec.Vec.deref y1
        let t2 ← BigInst.WholeInst.dot s s1
        let t3 ← BigInst.WholeInst.plus t1 t2
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            BigInst.WholeInst.zeroizeDefaultIsZeroesInst) x1
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            BigInst.WholeInst.zeroizeDefaultIsZeroesInst) y1
        Slice.update sums slot t3
  let i := alloc.vec.Vec.len line1.parts
  check.add_small_loop BigInst { start := 0#usize, «end» := i } plan store1
    line1.ring line1.count line1.parts w sums1

/-- [seed_engine::check::add_whole]: loop body 1:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_whole_loop0_loop0.body
  {T : Type} (WholeInst : check.Whole T) (store1 : store.Store) (w : Slice T)
  (left : program.Wire) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let t ← Slice.index_usize w l
    let d ← store.Store.point store1 left
    let s ← WholeInst.of d
    let t1 ← Slice.index_usize s l
    let t2 ← WholeInst.times t t1
    let x1 ← alloc.vec.Vec.push x t2
    ok (cont (iter1, x1))

/-- [seed_engine::check::add_whole]: loop 1:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_whole_loop0_loop0
  {T : Type} (WholeInst : check.Whole T)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (w : Slice T)
  (x : alloc.vec.Vec T) (left : program.Wire) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, x1) => check.add_whole_loop0_loop0.body WholeInst store1 w
      left iter1 x1)
    (iter, x)

/-- [seed_engine::check::add_whole]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_whole_loop0.body
  {T : Type} (WholeInst : check.Whole T) (store1 : store.Store) (i : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (w : Slice T)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec T)
  (y : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (alloc.vec.Vec T)) ((alloc.vec.Vec T) × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some t =>
    let (left, right) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let x1 ←
      check.add_whole_loop0_loop0 WholeInst { start := 0#usize, «end» := i }
        store1 w x left
    let d ← store.Store.point store1 right
    let s ← WholeInst.of d
    let y1 ←
      alloc.vec.Vec.extend_from_slice WholeInst.coremarkerCopyInst.cloneInst y
        s
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::add_whole]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_whole_loop0
  {T : Type} (WholeInst : check.Whole T)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (i : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (w : Slice T) (x : alloc.vec.Vec T) (y : alloc.vec.Vec T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, x1, y1) => check.add_whole_loop0.body WholeInst store1 i v w
      iter1 x1 y1)
    (iter, x, y)

/-- [seed_engine::check::add_whole]: loop body 2:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_whole_loop1.body
  {T : Type} (WholeInst : check.Whole T) (store1 : store.Store)
  (a : program.Wire) (w : Slice T) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some s =>
    let t ← Slice.index_usize sums s
    let t1 ← Slice.index_usize w 0#usize
    let d ← store.Store.point store1 a
    let s1 ← WholeInst.of d
    let t2 ← Slice.index_usize s1 s
    let t3 ← WholeInst.times t1 t2
    let t4 ← WholeInst.plus t t3
    let s2 ← Slice.update sums s t4
    ok (cont (iter1, s2))

/-- [seed_engine::check::add_whole]: loop 2:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_whole_loop1
  {T : Type} (WholeInst : check.Whole T)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (a : program.Wire) (w : Slice T) (sums : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, sums1) => check.add_whole_loop1.body WholeInst store1 a w
      iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::add_whole]: loop body 4:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_whole_loop2_loop0.body
  {T : Type} (WholeInst : check.Whole T) (store1 : store.Store) (w : Slice T)
  (left : program.Wire) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let t ← Slice.index_usize w l
    let d ← store.Store.point store1 left
    let s ← WholeInst.of d
    let t1 ← Slice.index_usize s l
    let t2 ← WholeInst.times t t1
    let x1 ← alloc.vec.Vec.push x t2
    ok (cont (iter1, x1))

/-- [seed_engine::check::add_whole]: loop 4:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_whole_loop2_loop0
  {T : Type} (WholeInst : check.Whole T)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (w : Slice T)
  (x : alloc.vec.Vec T) (left : program.Wire) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, x1) => check.add_whole_loop2_loop0.body WholeInst store1 w
      left iter1 x1)
    (iter, x)

/-- [seed_engine::check::add_whole]: loop body 3:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_whole_loop2.body
  {T : Type} (WholeInst : check.Whole T) (store1 : store.Store) (i : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (w : Slice T)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec T)
  (y : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (alloc.vec.Vec T)) ((alloc.vec.Vec T) × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some t =>
    let (left, right) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let x1 ←
      check.add_whole_loop2_loop0 WholeInst { start := 0#usize, «end» := i }
        store1 w x left
    let d ← store.Store.point store1 right
    let s ← WholeInst.of d
    let y1 ←
      alloc.vec.Vec.extend_from_slice WholeInst.coremarkerCopyInst.cloneInst y
        s
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::add_whole]: loop 3:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_whole_loop2
  {T : Type} (WholeInst : check.Whole T)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (i : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (w : Slice T) (x : alloc.vec.Vec T) (y : alloc.vec.Vec T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, x1, y1) => check.add_whole_loop2.body WholeInst store1 i v w
      iter1 x1 y1)
    (iter, x, y)

/-- [seed_engine::check::add_whole]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.add_whole
  {T : Type} (WholeInst : check.Whole T) (store1 : store.Store)
  (line : program.Line) (w : Slice T) (sums : Slice T) (x : alloc.vec.Vec T)
  (y : alloc.vec.Vec T) :
  Result ((Slice T) × (alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  match line.form.linear with
  | none =>
    let sums1 ←
      match line.wire with
      | none => ok sums
      | some a =>
        do
        let t ← Slice.index_usize sums 0#usize
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice T) w
            { «end» := line.count }
        let d ← store.Store.point store1 a
        let s1 ← WholeInst.of d
        let t1 ← WholeInst.dot s s1
        let t2 ← WholeInst.minus t t1
        Slice.update sums 0#usize t2
    let sums2 ←
      match line.public with
      | none => ok sums1
      | some a =>
        do
        let t ← Slice.index_usize sums1 0#usize
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice T) w
            { «end» := line.count }
        let d ← store.Store.public store1 a
        let s1 ← WholeInst.of d
        let t1 ← WholeInst.dot s s1
        let t2 ← WholeInst.minus t t1
        Slice.update sums1 0#usize t2
    let i := alloc.vec.Vec.len line.form.products
    let (x1, y1) ←
      check.add_whole_loop0 WholeInst { start := 0#usize, «end» := i } store1
        line.count line.form.products w x y
    ok (sums2, x1, y1)
  | some a =>
    let t ← Slice.index_usize sums 0#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice T) w
        { «end» := line.count }
    let d ← store.Store.point store1 a
    let s1 ← WholeInst.of d
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice T) s1
        { «end» := line.count }
    let t1 ← WholeInst.dot s s2
    let t2 ← WholeInst.plus t t1
    let (_, index_mut_back) ← Slice.index_mut_usize sums 0#usize
    let b := core.option.Option.is_none line.slot
    let (sums1, i) ←
      if b
      then
        let sums2 := index_mut_back t2
        let i1 := Slice.len sums2
        ok (sums2, i1)
      else let s3 := index_mut_back t2
           ok (s3, 1#usize)
    let sums2 ←
      check.add_whole_loop1 WholeInst { start := 1#usize, «end» := i } store1 a
        w sums1
    let sums3 ←
      match line.wire with
      | none => ok sums2
      | some a1 =>
        do
        let t3 ← Slice.index_usize sums2 0#usize
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice T) w
            { «end» := line.count }
        let d1 ← store.Store.point store1 a1
        let s4 ← WholeInst.of d1
        let t4 ← WholeInst.dot s3 s4
        let t5 ← WholeInst.minus t3 t4
        Slice.update sums2 0#usize t5
    let sums4 ←
      match line.public with
      | none => ok sums3
      | some a1 =>
        do
        let t3 ← Slice.index_usize sums3 0#usize
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice T) w
            { «end» := line.count }
        let d1 ← store.Store.public store1 a1
        let s4 ← WholeInst.of d1
        let t4 ← WholeInst.dot s3 s4
        let t5 ← WholeInst.minus t3 t4
        Slice.update sums3 0#usize t5
    let i1 := alloc.vec.Vec.len line.form.products
    let (x1, y1) ←
      check.add_whole_loop2 WholeInst { start := 0#usize, «end» := i1 } store1
        line.count line.form.products w x y
    ok (sums4, x1, y1)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.batch_loop0.body
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (b : Bool) (store1 : store.Store)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (folded : Bool) (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec check.Entry) (sums : alloc.vec.Vec T)
  (whole : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.Entry) × (alloc.vec.Vec T) × Std.Usize) (program.Plan ×
    (alloc.vec.Vec check.Entry) × (alloc.vec.Vec T) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, entries, sums, whole))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
        weights { start := i2 }
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let s2 ← check.add_small BigInst plan store1 line s (folded, b) s1
    let (entries1, sums1, whole1, line1) ←
      if folded
      then
        do
        let i3 ← BigInst.PACK
        let i4 ← core.num.Usize.div_ceil line.count i3
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            starts i
        let entries2 ← check.add_entries line i4 i5 entries
        let i6 ← program.Line.joined line
        let whole2 ← whole + i6
        let sums2 := deref_mut_back s2
        ok (entries2, sums2, whole2, line)
      else let sums2 := deref_mut_back s2
           ok (entries, sums2, whole, line)
    match line1.form.star with
    | none => ok (cont (iter1, entries1, sums1, whole1))
    | some p =>
      let (_, s3) := p
      let i3 ← program.Plan.count plan s3
      let whole2 ← whole1 + i3
      ok (cont (iter1, entries1, sums1, whole2))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.batch_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize) (b : Bool)
  (store1 : store.Store) (weights : alloc.vec.Vec T)
  (starts : alloc.vec.Vec Std.Usize) (folded : Bool)
  (entries : alloc.vec.Vec check.Entry) (sums : alloc.vec.Vec T)
  (whole : Std.Usize) :
  Result (program.Plan × (alloc.vec.Vec check.Entry) × (alloc.vec.Vec T) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, entries1, sums1, whole1) => check.Side.batch_loop0.body
      BigInst plan v b store1 weights starts folded iter1 entries1 sums1
      whole1)
    (iter, entries, sums, whole)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]: loop body 1:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.batch_loop1.body
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (whole : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize)
    (program.Plan × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, whole))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i2
    let i3 := alloc.vec.Vec.len l1.form.products
    let i4 ← l.count * i3
    let whole1 ← whole + i4
    ok (cont (iter1, whole1))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]: loop 1:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.batch_loop1
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (whole : Std.Usize) :
  Result (program.Plan × Std.Usize)
  := do
  loop
    (fun (iter1, whole1) => check.Side.batch_loop1.body plan v iter1 whole1)
    (iter, whole)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]: loop body 2:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.batch_loop2.body
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec T)
  (y : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (alloc.vec.Vec T)) (program.Plan × (alloc.vec.Vec T) × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, x, y))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
        weights { start := i2 }
    let (x1, y1) ← BigInst.star store1 l s x y
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]: loop 2:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.batch_loop2
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (x : alloc.vec.Vec T) (y : alloc.vec.Vec T) :
  Result (program.Plan × (alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, x1, y1) => check.Side.batch_loop2.body BigInst plan v store1
      weights starts iter1 x1 y1)
    (iter, x, y)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]: loop body 3:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.batch_loop3.body
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (store1 : store.Store) (weights : alloc.vec.Vec T)
  (starts : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec T) (x : alloc.vec.Vec T) (y : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (alloc.vec.Vec T) × (alloc.vec.Vec T)) (program.Plan × (alloc.vec.Vec T) ×
    (alloc.vec.Vec T) × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plan, sums, x, y))
  | some i =>
    let i1 := alloc.vec.Vec.len v
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i2
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
        weights { start := i3 }
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i4
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let (s1, x1, y1) ← check.add_whole BigInst.WholeInst store1 l w s x y
    let sums1 := deref_mut_back s1
    ok (cont (iter1, sums1, x1, y1))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]: loop 3:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.batch_loop3
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (sums : alloc.vec.Vec T) (x : alloc.vec.Vec T) (y : alloc.vec.Vec T) :
  Result (program.Plan × (alloc.vec.Vec T) × (alloc.vec.Vec T) × (alloc.vec.Vec
    T))
  := do
  loop
    (fun (iter1, sums1, x1, y1) => check.Side.batch_loop3.body BigInst plan v
      v1 store1 weights starts iter1 sums1 x1 y1)
    (iter, sums, x, y)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]: loop body 4:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.batch_loop4.body
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (folded : Bool)
  (sums : alloc.vec.Vec T) (x : alloc.vec.Vec T) (y : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    T) × (alloc.vec.Vec T) × (alloc.vec.Vec T)) ((alloc.vec.Vec T) ×
    (alloc.vec.Vec T) × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, x, y))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    if folded
    then
      let b := core.option.Option.is_some line.dot
      if b
      then
        let t ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums
            0#usize
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            starts i
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            T) weights { start := i2 }
        let (t1, x1, y1) ← BigInst.joined plan store1 line s x y
        let t2 ← BigInst.WholeInst.plus t t1
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T)
            sums 0#usize
        let sums1 := index_mut_back t2
        ok (cont (iter1, true, sums1, x1, y1))
      else ok (cont (iter1, true, sums, x, y))
    else ok (cont (iter1, false, sums, x, y))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]: loop 4:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.batch_loop4
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (weights : alloc.vec.Vec T) (starts : alloc.vec.Vec Std.Usize)
  (folded : Bool) (sums : alloc.vec.Vec T) (x : alloc.vec.Vec T)
  (y : alloc.vec.Vec T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, folded1, sums1, x1, y1) => check.Side.batch_loop4.body BigInst
      plan v store1 weights starts iter1 folded1 sums1 x1 y1)
    (iter, folded, sums, x, y)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::batch]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Side.batch
  {T : Type} (BigInst : check.Big T) (plan : program.Plan)
  (folds : program.Folds) (store1 : store.Store) (coins : mldsa.keccak.Stream)
  (without : Std.U64) :
  Result ((check.Side T) × mldsa.keccak.Stream)
  := do
  let (p, coins1) ← check.weights BigInst plan folds coins without
  let b ← alloc.vec.Vec.is_empty Global folds.blocks
  let (weights, starts) := p
  let t ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i := alloc.vec.Vec.len folds.further
  let i1 ← 1#usize + i
  let sums ←
    alloc.vec.from_elem BigInst.WholeInst.coremarkerCopyInst.cloneInst t i1
  let i2 := alloc.vec.Vec.len folds.small
  let (plan1, entries, sums1, whole) ←
    check.Side.batch_loop0 BigInst { start := 0#usize, «end» := i2 } plan
      folds.small folds.alone store1 weights starts (¬ b) (alloc.vec.Vec.new
      check.Entry) sums 1#usize
  let i3 := alloc.vec.Vec.len folds.whole
  let (plan2, whole1) ←
    check.Side.batch_loop1 { start := 0#usize, «end» := i3 } plan1 folds.whole
      whole
  let x := alloc.vec.Vec.with_capacity T whole1
  let y := alloc.vec.Vec.with_capacity T whole1
  let i4 := alloc.vec.Vec.len folds.small
  let (plan3, x1, y1) ←
    check.Side.batch_loop2 BigInst { start := 0#usize, «end» := i4 } plan2
      folds.small store1 weights starts x y
  let i5 := alloc.vec.Vec.len folds.whole
  let (plan4, sums2, x2, y2) ←
    check.Side.batch_loop3 BigInst { start := 0#usize, «end» := i5 } plan3
      folds.small folds.whole store1 weights starts sums1 x1 y1
  let i6 := alloc.vec.Vec.len folds.small
  let (sums3, x3, y3) ←
    check.Side.batch_loop4 BigInst { start := 0#usize, «end» := i6 } plan4
      folds.small store1 weights starts (¬ b) sums2 x2 y2
  let (x4, y4) ←
    match folds.last with
    | none => ok (x3, y3)
    | some p1 =>
      do
      let (mask, _) := p1
      let i7 ← rule.LAST_MASK
      let b1 ← rule.off without i7
      if b1
      then
        let t1 ←
          BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
        let x5 ← alloc.vec.Vec.push x3 t1
        let t2 ←
          BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
        let y5 ← alloc.vec.Vec.push y3 t2
        ok (x5, y5)
      else
        let d ← store.Store.point store1 mask
        let s ← BigInst.WholeInst.of d
        let t1 ← Slice.index_usize s 0#usize
        let x5 ← alloc.vec.Vec.push x3 t1
        let t2 ←
          BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
        let y5 ← alloc.vec.Vec.push y3 t2
        ok (x5, y5)
  let t1 ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let t2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums3 0#usize
  let z ← BigInst.WholeInst.minus t1 t2
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      sums3 { start := 1#usize }
  let others ←
    alloc.slice.Slice.to_vec BigInst.WholeInst.coremarkerCopyInst.cloneInst s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) sums3
  let i7 := alloc.vec.Vec.len entries
  let i8 ← core.num.Usize.div_ceil i7 8#usize
  ok
    ({
       groups := { entries, weights, size := i8 },
       first := (alloc.vec.Vec.new T),
       x := x4,
       y := y4,
       z,
       others
     }, coins1)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]: loop body 1:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.values_loop0_loop0.body
  {T : Type} (BigInst : check.Big T) (b : Std.Usize) (sums : alloc.vec.Vec T)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec T)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some n =>
    let i ← m * b
    let i1 ← i + n
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums i1
    let i2 ← m * b
    let i3 ← i2 + m
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums i3
    let t2 ← BigInst.WholeInst.minus t t1
    let i4 ← n * b
    let i5 ← i4 + n
    let t3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums i5
    let pair ← BigInst.WholeInst.minus t2 t3
    let i6 ← m * b
    let i7 ← i6 + n
    let t4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) p i7
    let t5 ← BigInst.WholeInst.plus t4 pair
    let i8 ← m * b
    let i9 ← i8 + n
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) p i9
    let p1 := index_mut_back t5
    ok (cont (iter1, p1))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]: loop 1:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.values_loop0_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (b : Std.Usize) (p : alloc.vec.Vec T) (sums : alloc.vec.Vec T)
  (m : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, p1) => check.Side.values_loop0_loop0.body BigInst b sums m
      iter1 p1)
    (iter, p)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.values_loop0.body
  {T : Type} (BigInst : check.Big T) (b : Std.Usize) (sums : alloc.vec.Vec T)
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some m =>
    let i ← m * b
    let i1 ← i + m
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) p i1
    let i2 ← m * b
    let i3 ← i2 + m
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums i3
    let t2 ← BigInst.WholeInst.plus t t1
    let i4 ← m * b
    let i5 ← i4 + m
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) p i5
    let i6 ← m + 1#usize
    let p1 := index_mut_back t2
    let p2 ←
      check.Side.values_loop0_loop0 BigInst { start := i6, «end» := b } b p1
        sums m
    ok (cont (iter1, p2))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.values_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (b : Std.Usize) (p : alloc.vec.Vec T) (sums : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, p1) => check.Side.values_loop0.body BigInst b sums iter1 p1)
    (iter, p)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]: loop body 2:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.values_loop1.body
  {T : Type} (b : Std.Usize) (p : alloc.vec.Vec T)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← m * b
    let i1 ← i + m
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) p i1
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]: loop 2:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.values_loop1
  {T : Type} (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (p : alloc.vec.Vec T) (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => check.Side.values_loop1.body b p iter1 out1)
    (iter, out)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]: loop body 4:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.values_loop2_loop0.body
  {T : Type} (BigInst : check.Big T) (b : Std.Usize) (p : alloc.vec.Vec T)
  («at» : alloc.vec.Vec T) (iter : core.ops.range.Range Std.Usize)
  (inner : Array T 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array T 8#usize))
    (Array T 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inner)
  | some m =>
    let s := alloc.vec.Vec.deref «at»
    let i ← m * b
    let i1 ← m + 1#usize
    let i2 ← i1 * b
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) p
        { start := i, «end» := i2 }
    let t ← BigInst.WholeInst.dot s s1
    let a ← Array.update inner m t
    ok (cont (iter1, a))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]: loop 4:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.values_loop2_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (b : Std.Usize) (p : alloc.vec.Vec T) (inner : Array T 8#usize)
  («at» : alloc.vec.Vec T) :
  Result (Array T 8#usize)
  := do
  loop
    (fun (iter1, inner1) => check.Side.values_loop2_loop0.body BigInst b p «at»
      iter1 inner1)
    (iter, inner)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]: loop body 3:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.values_loop2.body
  {T : Type} (BigInst : check.Big T) (b : Std.Usize) (p : alloc.vec.Vec T)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T)
  (inner : Array T 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (Array T 8#usize)) ((alloc.vec.Vec T) × (Array T 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, inner))
  | some node =>
    let t ← BigInst.WholeInst.node node
    let «at» ← BigInst.WholeInst.basis b t
    let inner1 ←
      check.Side.values_loop2_loop0 BigInst { start := 0#usize, «end» := b } b
        p inner «at»
    let s := alloc.vec.Vec.deref «at»
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice T)) inner1 { «end» := b }
    let t1 ← BigInst.WholeInst.dot s s1
    let out1 ← alloc.vec.Vec.push out t1
    ok (cont (iter1, out1, inner1))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]: loop 3:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.values_loop2
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (b : Std.Usize) (p : alloc.vec.Vec T) (out : alloc.vec.Vec T)
  (inner : Array T 8#usize) :
  Result ((alloc.vec.Vec T) × (Array T 8#usize))
  := do
  loop
    (fun (iter1, out1, inner1) => check.Side.values_loop2.body BigInst b p
      iter1 out1 inner1)
    (iter, out, inner)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::values]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Side.values
  {T : Type} (BigInst : check.Big T) (self : check.Side T)
  (plan : program.Plan) (store1 : store.Store) (b : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  let t ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i ← b * b
  let p ←
    alloc.vec.from_elem BigInst.WholeInst.coremarkerCopyInst.cloneInst t i
  let t1 ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i1 ← b * b
  let sums ←
    alloc.vec.from_elem BigInst.WholeInst.coremarkerCopyInst.cloneInst t1 i1
  let b1 ← alloc.vec.Vec.is_empty Global self.first
  let (p1, sums1) ←
    if b1
    then
      do
      let b2 ← alloc.vec.Vec.is_empty Global self.groups.entries
      let v ← if b2
              then ok p
              else BigInst.cross plan store1 self.groups
      ok (v, sums)
    else
      do
      let s := alloc.vec.Vec.deref self.first
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
      let s2 ← BigInst.second plan store1 self.groups s s1
      let sums2 := deref_mut_back s2
      ok (p, sums2)
  let s := alloc.vec.Vec.deref self.x
  let s1 := alloc.vec.Vec.deref self.y
  let i2 := alloc.vec.Vec.len self.x
  let i3 ← core.num.Usize.div_ceil i2 b
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums1)
  let s3 ← BigInst.pairs s s1 b i3 s2
  let sums2 := deref_mut_back s3
  let p2 ←
    check.Side.values_loop0 BigInst { start := 0#usize, «end» := b } b p1 sums2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) sums2
  let i4 ← 2#usize * b
  let i5 ← i4 - 2#usize
  let out := alloc.vec.Vec.with_capacity T i5
  let t2 ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let inner := Array.repeat 8#usize t2
  let out1 ← check.Side.values_loop1 { start := 1#usize, «end» := b } b p2 out
  let i6 ← 2#usize * b
  let i7 ← i6 - 1#usize
  let (out2, inner1) ←
    check.Side.values_loop2 BigInst { start := b, «end» := i7 } b p2 out1 inner
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) p2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) inner1
  ok out2

/-- [seed_engine::check::{seed_engine::check::Side<T>}::fold]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.Side.fold_loop.body
  {T : Type} (BigInst : check.Big T) (kept : Slice T)
  (iter : core.ops.range.Range Std.Usize) (first : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some m =>
    let i ← m - 1#usize
    let t ← Slice.index_usize kept i
    let first1 ← BigInst.WholeInst.minus first t
    ok (cont (iter1, first1))

/-- [seed_engine::check::{seed_engine::check::Side<T>}::fold]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.Side.fold_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (kept : Slice T) (first : T) :
  Result T
  := do
  loop
    (fun (iter1, first1) => check.Side.fold_loop.body BigInst kept iter1
      first1)
    (iter, first)

/-- [seed_engine::check::{seed_engine::check::Side<T>}::fold]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Side.fold
  {T : Type} (BigInst : check.Big T) (self : check.Side T)
  (plan : program.Plan) (store1 : store.Store) (wait : Bool) (kept : Slice T)
  (coin : T) :
  Result (Bool × (check.Side T))
  := do
  let i := Slice.len kept
  let i1 ← i / 2#usize
  let b ← i1 + 1#usize
  let b1 ← BigInst.WholeInst.is_node coin
  if b1
  then ok (false, self)
  else
    let near ← BigInst.WholeInst.basis b coin
    let i2 ← 2#usize * b
    let i3 ← i2 - 1#usize
    let far ← BigInst.WholeInst.basis i3 coin
    let first ←
      check.Side.fold_loop BigInst { start := 1#usize, «end» := b } kept self.z
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) far 0#usize
    let t1 ← BigInst.WholeInst.times t first
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
        far { start := 1#usize }
    let t2 ← BigInst.WholeInst.dot s kept
    let t3 ← BigInst.WholeInst.plus t1 t2
    let _ ←
      zeroize.Zeroize.Blanket.zeroize
        BigInst.WholeInst.zeroizeDefaultIsZeroesInst first
    let i4 := alloc.vec.Vec.len self.x
    let size ← core.num.Usize.div_ceil i4 b
    let s1 := alloc.vec.Vec.deref near
    let v ← check.fold_whole BigInst.WholeInst self.x s1 size
    let s2 := alloc.vec.Vec.deref near
    let v1 ← check.fold_whole BigInst.WholeInst self.y s2 size
    if wait
    then
      let b2 ← alloc.vec.Vec.is_empty Global self.groups.entries
      if b2
      then
        let b3 ← alloc.vec.Vec.is_empty Global self.groups.entries
        if b3
        then ok (true, { self with x := v, y := v1, z := t3 })
        else
          let b4 ← alloc.vec.Vec.is_empty Global self.first
          let b5 ← if b4
                   then ok 1#usize
                   else ok b
          let i5 ← core.num.Usize.div_ceil self.groups.size b5
          let i6 ← BigInst.PACK
          let i7 ← i6 * i5
          let len ← i7 + size
          let x := alloc.vec.Vec.with_capacity T len
          let y := alloc.vec.Vec.with_capacity T len
          let b6 ← alloc.vec.Vec.is_empty Global self.first
          let (x1, y1) ←
            if b6
            then
              do
              let s3 := alloc.vec.Vec.deref near
              let t4 ← BigInst.WholeInst.node 1#usize
              let s4 ← lift (Array.to_slice (Array.make 1#usize [ t4 ]))
              BigInst.fold plan store1 self.groups s3 s4 x y
            else
              let s3 := alloc.vec.Vec.deref self.first
              let s4 := alloc.vec.Vec.deref near
              BigInst.fold plan store1 self.groups s3 s4 x y
          let s3 := alloc.vec.Vec.deref v
          let x2 ←
            alloc.vec.Vec.extend_from_slice
              BigInst.WholeInst.coremarkerCopyInst.cloneInst x1 s3
          let s4 := alloc.vec.Vec.deref v1
          let y2 ←
            alloc.vec.Vec.extend_from_slice
              BigInst.WholeInst.coremarkerCopyInst.cloneInst y1 s4
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              BigInst.WholeInst.zeroizeDefaultIsZeroesInst) v
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              BigInst.WholeInst.zeroizeDefaultIsZeroesInst) v1
          ok (true,
            {
              self
                with
                groups :=
                  {
                    entries := (alloc.vec.Vec.new check.Entry),
                    weights := (alloc.vec.Vec.new T),
                    size := 0#usize
                  },
                first := (alloc.vec.Vec.new T),
                x := x2,
                y := y2,
                z := t3
            })
      else ok (true, { self with first := near, x := v, y := v1, z := t3 })
    else
      let b2 ← alloc.vec.Vec.is_empty Global self.groups.entries
      if b2
      then ok (true, { self with x := v, y := v1, z := t3 })
      else
        let b3 ← alloc.vec.Vec.is_empty Global self.first
        let b4 ← if b3
                 then ok 1#usize
                 else ok b
        let i5 ← core.num.Usize.div_ceil self.groups.size b4
        let i6 ← BigInst.PACK
        let i7 ← i6 * i5
        let len ← i7 + size
        let x := alloc.vec.Vec.with_capacity T len
        let y := alloc.vec.Vec.with_capacity T len
        let b5 ← alloc.vec.Vec.is_empty Global self.first
        let (x1, y1) ←
          if b5
          then
            do
            let s3 := alloc.vec.Vec.deref near
            let t4 ← BigInst.WholeInst.node 1#usize
            let s4 ← lift (Array.to_slice (Array.make 1#usize [ t4 ]))
            BigInst.fold plan store1 self.groups s3 s4 x y
          else
            let s3 := alloc.vec.Vec.deref self.first
            let s4 := alloc.vec.Vec.deref near
            BigInst.fold plan store1 self.groups s3 s4 x y
        let s3 := alloc.vec.Vec.deref v
        let x2 ←
          alloc.vec.Vec.extend_from_slice
            BigInst.WholeInst.coremarkerCopyInst.cloneInst x1 s3
        let s4 := alloc.vec.Vec.deref v1
        let y2 ←
          alloc.vec.Vec.extend_from_slice
            BigInst.WholeInst.coremarkerCopyInst.cloneInst y1 s4
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            BigInst.WholeInst.zeroizeDefaultIsZeroesInst) v
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            BigInst.WholeInst.zeroizeDefaultIsZeroesInst) v1
        ok (true,
          {
            self
              with
              groups :=
                {
                  entries := (alloc.vec.Vec.new check.Entry),
                  weights := (alloc.vec.Vec.new T),
                  size := 0#usize
                },
              first := (alloc.vec.Vec.new T),
              x := x2,
              y := y2,
              z := t3
          })

/-- [seed_engine::check::{seed_engine::check::Side<T>}::tested]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Side.tested
  {T : Type} (BigInst : check.Big T) (self : check.Side T)
  (plan : program.Plan) (folds : program.Folds) (store1 : store.Store) :
  Result (alloc.vec.Vec T)
  := do
  let i := alloc.vec.Vec.len self.others
  let i1 ← 2#usize + i
  let out := alloc.vec.Vec.with_capacity T i1
  match folds.last with
  | none =>
    let i2 := alloc.vec.Vec.len folds.small
    let i3 := alloc.vec.Vec.len folds.whole
    let i4 ← i2 + i3
    if i4 > 0#usize
    then
      let s := alloc.vec.Vec.deref self.x
      let s1 := alloc.vec.Vec.deref self.y
      let t ← BigInst.WholeInst.dot s s1
      let t1 ← BigInst.WholeInst.minus t self.z
      let out1 ← alloc.vec.Vec.push out t1
      let s2 := alloc.vec.Vec.deref self.others
      alloc.vec.Vec.extend_from_slice
        BigInst.WholeInst.coremarkerCopyInst.cloneInst out1 s2
    else ok out
  | some p =>
    let (_, place) := p
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps place
    match s.public with
    | none => ok out
    | some «public» =>
      let d ← store.Store.public store1 «public»
      let s1 ← BigInst.WholeInst.of d
      let x ← Slice.index_usize s1 0#usize
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) 
          self.x 0#usize
      let t1 ← BigInst.WholeInst.minus t x
      let out1 ← alloc.vec.Vec.push out t1
      let t2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) 
          self.y 0#usize
      let t3 ← BigInst.WholeInst.times x t2
      let t4 ← BigInst.WholeInst.minus t3 self.z
      alloc.vec.Vec.push out1 t4

/-- [seed_engine::check::{seed_engine::check::One}::batch]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.One.batch
  (plan : program.Plan) (folds : program.Folds) (store1 : store.Store)
  (coins : mldsa.keccak.Stream) (without : Std.U64) :
  Result (check.One × mldsa.keccak.Stream)
  := do
  match folds.ring with
  | program.Ring.Bit =>
    let (s, coins1) ←
      check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.F s, coins1)
  | program.Ring.Residue =>
    let (s, coins1) ←
      check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.F s, coins1)
  | program.Ring.K =>
    let (s, coins1) ←
      check.Side.batch k.K.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.K s, coins1)
  | program.Ring.F =>
    let (s, coins1) ←
      check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.F s, coins1)
  | program.Ring.Z _ =>
    let (s, coins1) ←
      check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.F s, coins1)
  | program.Ring.L i =>
    if i <= 32#usize
    then
      let (s, coins1) ←
        check.ring.Side.batch U32.Insts.Seed_engineLamWord plan folds store1
          coins without
      ok (check.One.Narrow s, coins1)
    else
      let (s, coins1) ←
        check.ring.Side.batch U64.Insts.Seed_engineLamWord plan folds store1
          coins without
      ok (check.One.Wide s, coins1)
  | program.Ring.P =>
    let (s, coins1) ←
      check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.F s, coins1)
  | program.Ring.Six =>
    let (s, coins1) ←
      check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.F s, coins1)
  | program.Ring.Short =>
    let (s, coins1) ←
      check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.F s, coins1)
  | program.Ring.P26 =>
    let (s, coins1) ←
      check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.F s, coins1)
  | program.Ring.Large =>
    let (s, coins1) ←
      check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.F s, coins1)
  | program.Ring.Large6 =>
    let (s, coins1) ←
      check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
        without
    ok (check.One.F s, coins1)

/-- [seed_engine::check::{seed_engine::check::One}::values]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.One.values
  (self : check.One) (plan : program.Plan) (store1 : store.Store)
  (blocks : Std.Usize) :
  Result store.Data
  := do
  match self with
  | check.One.K s =>
    let v ←
      check.Side.values k.K.Insts.Seed_engineCheckBig s plan store1 blocks
    k.K.Insts.Seed_engineCheckWhole.wrap v
  | check.One.F s =>
    let v ←
      check.Side.values fq.F.Insts.Seed_engineCheckBig s plan store1 blocks
    fq.F.Insts.Seed_engineCheckWhole.wrap v
  | check.One.Narrow s =>
    check.ring.Side.values U32.Insts.Seed_engineLamWord s store1 blocks
  | check.One.Wide s =>
    check.ring.Side.values U64.Insts.Seed_engineLamWord s store1 blocks

/-- [seed_engine::check::{seed_engine::check::One}::left]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.One.left (self : check.One) : Result store.Data := do
  match self with
  | check.One.K s =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) 
        s.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ k1 ] : Array k.K 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    k.K.Insts.Seed_engineCheckWhole.wrap ret
  | check.One.F s =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) 
        s.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array fq.F 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    fq.F.Insts.Seed_engineCheckWhole.wrap ret
  | check.One.Narrow s => check.ring.Side.left U32.Insts.Seed_engineLamWord s
  | check.One.Wide s => check.ring.Side.left U64.Insts.Seed_engineLamWord s

/-- [seed_engine::check::{seed_engine::check::One}::tested]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.One.tested
  (self : check.One) (plan : program.Plan) (folds : program.Folds)
  (store1 : store.Store) :
  Result store.Data
  := do
  match self with
  | check.One.K s =>
    let v ← check.Side.tested k.K.Insts.Seed_engineCheckBig s plan folds store1
    k.K.Insts.Seed_engineCheckWhole.wrap v
  | check.One.F s =>
    let v ←
      check.Side.tested fq.F.Insts.Seed_engineCheckBig s plan folds store1
    fq.F.Insts.Seed_engineCheckWhole.wrap v
  | check.One.Narrow s =>
    check.ring.Side.tested U32.Insts.Seed_engineLamWord s plan folds store1
  | check.One.Wide s =>
    check.ring.Side.tested U64.Insts.Seed_engineLamWord s plan folds store1

/-- [seed_engine::check::{seed_engine::check::One}::fold]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.One.fold
  (self : check.One) (plan : program.Plan) (store1 : store.Store) (wait : Bool)
  (shown : store.Data) (t : (k.K × fq.F × lam.Lam)) :
  Result (Bool × check.One)
  := do
  let (k1, f, l) := t
  match self with
  | check.One.K s =>
    let s1 ← store.Data.k shown
    let (b, s2) ←
      check.Side.fold k.K.Insts.Seed_engineCheckBig s plan store1 wait s1 k1
    ok (b, check.One.K s2)
  | check.One.F s =>
    let s1 ← store.Data.f shown
    let (b, s2) ←
      check.Side.fold fq.F.Insts.Seed_engineCheckBig s plan store1 wait s1 f
    ok (b, check.One.F s2)
  | check.One.Narrow s =>
    let s1 ← store.Data.l shown
    let (b, s2) ←
      check.ring.Side.fold U32.Insts.Seed_engineLamWord s store1 s1 l
    ok (b, check.One.Narrow s2)
  | check.One.Wide s =>
    let s1 ← store.Data.l shown
    let (b, s2) ←
      check.ring.Side.fold U64.Insts.Seed_engineLamWord s store1 s1 l
    ok (b, check.One.Wide s2)

/-- [seed_engine::check::slots]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.slots_loop.body
  (plan : program.Plan) (r : program.Ring) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec program.Place) (b : Bool)
  (o : Option (program.Wire × program.Place)) (i1 : Std.Usize)
  (w : program.Wire) (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec program.Alone) (b1 : Bool) (store1 : store.Store)
  (without : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (claims : alloc.vec.Vec check.One) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec check.One)) ((alloc.vec.Vec check.One) ×
    mldsa.keccak.Stream))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (claims, coins))
  | some i2 =>
    let f ←
      program.spread.Folds.of_slot
        {
          ring := r,
          small := v,
          whole := v1,
          weighed := i,
          blocks := v2,
          levels := v3,
          split := b,
          last := o,
          tested := i1,
          blinds := w,
          further := v4,
          by_slot := v5,
          alone := b1
        } i2
    let (o2, coins1) ← check.One.batch plan f store1 coins without
    let claims1 ← alloc.vec.Vec.push claims o2
    ok (cont (iter1, coins1, claims1))

/-- [seed_engine::check::slots]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.slots_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (r : program.Ring) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec program.Place) (b : Bool)
  (o : Option (program.Wire × program.Place)) (i1 : Std.Usize)
  (w : program.Wire) (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec program.Alone) (b1 : Bool) (store1 : store.Store)
  (coins : mldsa.keccak.Stream) (without : Std.U64)
  (claims : alloc.vec.Vec check.One) :
  Result ((alloc.vec.Vec check.One) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, claims1) => check.slots_loop.body plan r v v1 i v2 v3
      b o i1 w v4 v5 b1 store1 without iter1 coins1 claims1)
    (iter, coins, claims)

/-- [seed_engine::check::slots]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.slots
  (plan : program.Plan) (folds : program.Folds) (store1 : store.Store)
  (coins : mldsa.keccak.Stream) (without : Std.U64) :
  Result ((alloc.vec.Vec check.One) × mldsa.keccak.Stream)
  := do
  let i := alloc.vec.Vec.len folds.by_slot
  let claims := alloc.vec.Vec.with_capacity check.One i
  let i1 := alloc.vec.Vec.len folds.by_slot
  check.slots_loop { start := 0#usize, «end» := i1 } plan folds.ring
    folds.small folds.whole folds.weighed folds.blocks folds.levels folds.split
    folds.last folds.tested folds.blinds folds.further folds.by_slot
    folds.alone store1 coins without claims

/-- [seed_engine::check::tested_slots]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.tested_slots_loop.body
  (claims : Slice check.One) (plan : program.Plan) (folds : program.Folds)
  (store1 : store.Store) (iter : core.ops.range.Range Std.Usize)
  (k1 : alloc.vec.Vec k.K) (f : alloc.vec.Vec fq.F) (l : alloc.vec.Vec lam.Lam)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec fq.F) × (alloc.vec.Vec lam.Lam)) ((alloc.vec.Vec k.K) ×
    (alloc.vec.Vec fq.F) × (alloc.vec.Vec lam.Lam)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (k1, f, l))
  | some i =>
    let o1 ← Slice.index_usize claims i
    let f1 ← program.spread.Folds.of_slot folds i
    let part ← check.One.tested o1 plan f1 store1
    let s ← store.Data.k part
    let k2 ← alloc.vec.Vec.extend_from_slice k.K.Insts.CoreCloneClone k1 s
    let s1 ← store.Data.f part
    let f2 ← alloc.vec.Vec.extend_from_slice fq.F.Insts.CoreCloneClone f s1
    let s2 ← store.Data.l part
    let l1 ← alloc.vec.Vec.extend_from_slice lam.Lam.Insts.CoreCloneClone l s2
    ok (cont (iter1, k2, f2, l1))

/-- [seed_engine::check::tested_slots]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.tested_slots_loop
  (iter : core.ops.range.Range Std.Usize) (claims : Slice check.One)
  (plan : program.Plan) (folds : program.Folds) (store1 : store.Store)
  (k1 : alloc.vec.Vec k.K) (f : alloc.vec.Vec fq.F) (l : alloc.vec.Vec lam.Lam)
  :
  Result ((alloc.vec.Vec k.K) × (alloc.vec.Vec fq.F) × (alloc.vec.Vec lam.Lam))
  := do
  loop
    (fun (iter1, k2, f1, l1) => check.tested_slots_loop.body claims plan folds
      store1 iter1 k2 f1 l1)
    (iter, k1, f, l)

/-- [seed_engine::check::tested_slots]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.tested_slots
  (claims : Slice check.One) (plan : program.Plan) (folds : program.Folds)
  (store1 : store.Store) :
  Result store.Data
  := do
  let i := Slice.len claims
  let room ← 2#usize * i
  let k1 := alloc.vec.Vec.with_capacity k.K room
  let f := alloc.vec.Vec.with_capacity fq.F room
  let l := alloc.vec.Vec.with_capacity lam.Lam room
  let i1 := Slice.len claims
  let (k2, f1, l1) ←
    check.tested_slots_loop { start := 0#usize, «end» := i1 } claims plan folds
      store1 k1 f l
  match folds.ring with
  | program.Ring.Bit => ok (store.Data.L l1)
  | program.Ring.Residue => ok (store.Data.L l1)
  | program.Ring.K => ok (store.Data.K k2)
  | program.Ring.F => ok (store.Data.F f1)
  | program.Ring.Z _ => ok (store.Data.L l1)
  | program.Ring.L _ => ok (store.Data.L l1)
  | program.Ring.P => ok (store.Data.L l1)
  | program.Ring.Six => ok (store.Data.L l1)
  | program.Ring.Short => ok (store.Data.L l1)
  | program.Ring.P26 => ok (store.Data.L l1)
  | program.Ring.Large => ok (store.Data.L l1)
  | program.Ring.Large6 => ok (store.Data.L l1)

/-- [seed_engine::check::{seed_engine::check::Claim}::batch]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Claim.batch
  (plan : program.Plan) (folds : program.Folds) (store1 : store.Store)
  (coins : mldsa.keccak.Stream) (without : Std.U64) :
  Result (check.Claim × mldsa.keccak.Stream)
  := do
  let b ← alloc.vec.Vec.is_empty Global folds.by_slot
  if b
  then
    match folds.ring with
    | program.Ring.Bit =>
      let (s, coins1) ←
        check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
          without
      ok (check.Either.F s, coins1)
    | program.Ring.Residue =>
      let (s, coins1) ←
        check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
          without
      ok (check.Either.F s, coins1)
    | program.Ring.K =>
      let (s, coins1) ←
        check.Side.batch k.K.Insts.Seed_engineCheckBig plan folds store1 coins
          without
      ok (check.Either.K s, coins1)
    | program.Ring.F =>
      let (s, coins1) ←
        check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
          without
      ok (check.Either.F s, coins1)
    | program.Ring.Z _ =>
      let (s, coins1) ←
        check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
          without
      ok (check.Either.F s, coins1)
    | program.Ring.L i =>
      if i <= 32#usize
      then
        let (s, coins1) ←
          check.ring.Side.batch U32.Insts.Seed_engineLamWord plan folds store1
            coins without
        ok (check.Either.Narrow s, coins1)
      else
        let (s, coins1) ←
          check.ring.Side.batch U64.Insts.Seed_engineLamWord plan folds store1
            coins without
        ok (check.Either.Wide s, coins1)
    | program.Ring.P =>
      let (s, coins1) ←
        check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
          without
      ok (check.Either.F s, coins1)
    | program.Ring.Six =>
      let (s, coins1) ←
        check.Side.batch prime.Six.Insts.Seed_engineCheckBig plan folds store1
          coins without
      ok (check.Either.Six s, coins1)
    | program.Ring.Short =>
      let (s, coins1) ←
        check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
          without
      ok (check.Either.F s, coins1)
    | program.Ring.P26 =>
      let (s, coins1) ←
        check.Side.batch fp.P.Insts.Seed_engineCheckBig plan folds store1 coins
          without
      ok (check.Either.P s, coins1)
    | program.Ring.Large =>
      let (s, coins1) ←
        check.Side.batch fq.F.Insts.Seed_engineCheckBig plan folds store1 coins
          without
      ok (check.Either.F s, coins1)
    | program.Ring.Large6 =>
      let (s, coins1) ← check.large.batch plan folds store1 coins without
      ok (check.Either.Large s, coins1)
  else
    let (v, coins1) ← check.slots plan folds store1 coins without
    ok (check.Either.BySlot v, coins1)

/-- [seed_engine::check::{seed_engine::check::Claim}::values]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Claim.values
  (self : check.Claim) (plan : program.Plan) (folds : program.Folds)
  (store1 : store.Store) (level : Std.Usize) :
  Result (store.Data × check.Claim)
  := do
  match self with
  | check.Either.K s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        folds.blocks level
    let v ← check.Side.values k.K.Insts.Seed_engineCheckBig s plan store1 i
    let d ← k.K.Insts.Seed_engineCheckWhole.wrap v
    ok (d, self)
  | check.Either.F s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        folds.blocks level
    let v ← check.Side.values fq.F.Insts.Seed_engineCheckBig s plan store1 i
    let d ← fq.F.Insts.Seed_engineCheckWhole.wrap v
    ok (d, self)
  | check.Either.Narrow s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        folds.blocks level
    let d ← check.ring.Side.values U32.Insts.Seed_engineLamWord s store1 i
    ok (d, self)
  | check.Either.Wide s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        folds.blocks level
    let d ← check.ring.Side.values U64.Insts.Seed_engineLamWord s store1 i
    ok (d, self)
  | check.Either.Six s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        folds.blocks level
    let v ←
      check.Side.values prime.Six.Insts.Seed_engineCheckBig s plan store1 i
    let d ← prime.Six.Insts.Seed_engineCheckWhole.wrap v
    ok (d, self)
  | check.Either.P s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        folds.blocks level
    let v ← check.Side.values fp.P.Insts.Seed_engineCheckBig s plan store1 i
    let d ← fp.P.Insts.Seed_engineCheckWhole.wrap v
    ok (d, self)
  | check.Either.Large s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        folds.blocks level
    let v ←
      check.Side.values large.Six.Insts.Seed_engineCheckBig s plan store1 i
    ok (store.Data.Large v, self)
  | check.Either.BySlot _ => ok (store.Data.None, self)

/-- [seed_engine::check::fold_slots]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.fold_slots_loop.body
  (plan : program.Plan) (store1 : store.Store) (wait : Bool)
  (shown : store.Data) (k1 : k.K) (f : fq.F) (l : lam.Lam) (none1 : store.Data)
  (iter : core.ops.range.Range Std.Usize) (claims : Slice check.One)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice check.One) ×
    Bool) ((Slice check.One) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (claims, good))
  | some i =>
    let (claims1, b) ←
      if i = 0#usize
      then
        do
        let (o1, index_mut_back) ← Slice.index_mut_usize claims i
        let (b1, o2) ← check.One.fold o1 plan store1 wait shown (k1, f, l)
        let s := index_mut_back o2
        ok (s, b1)
      else
        do
        let (o1, index_mut_back) ← Slice.index_mut_usize claims i
        let (b1, o2) ← check.One.fold o1 plan store1 wait none1 (k1, f, l)
        let s := index_mut_back o2
        ok (s, b1)
    ok (cont (iter1, claims1, good && b))

/-- [seed_engine::check::fold_slots]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.fold_slots_loop
  (iter : core.ops.range.Range Std.Usize) (claims : Slice check.One)
  (plan : program.Plan) (store1 : store.Store) (wait : Bool)
  (shown : store.Data) (k1 : k.K) (f : fq.F) (l : lam.Lam) (good : Bool)
  (none1 : store.Data) :
  Result ((Slice check.One) × Bool)
  := do
  loop
    (fun (iter1, claims1, good1) => check.fold_slots_loop.body plan store1 wait
      shown k1 f l none1 iter1 claims1 good1)
    (iter, claims, good)

/-- [seed_engine::check::fold_slots]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.fold_slots
  (claims : Slice check.One) (plan : program.Plan) (store1 : store.Store)
  (p : (Bool × program.Ring)) (shown : store.Data)
  (coins : mldsa.keccak.Stream) :
  Result (Bool × (Slice check.One) × mldsa.keccak.Stream)
  := do
  let (wait, ring) := p
  let (coins1, k1, f, l) ←
    match ring with
    | program.Ring.Bit =>
      do
      let (f1, coins2) ← fq.F.draw coins
      ok (coins2, k.K.ZERO, f1, lam.Lam.ZERO)
    | program.Ring.Residue =>
      do
      let (f1, coins2) ← fq.F.draw coins
      ok (coins2, k.K.ZERO, f1, lam.Lam.ZERO)
    | program.Ring.K =>
      do
      let (k2, coins2) ← k.K.draw coins
      ok (coins2, k2, fq.F.ZERO, lam.Lam.ZERO)
    | program.Ring.F =>
      do
      let (f1, coins2) ← fq.F.draw coins
      ok (coins2, k.K.ZERO, f1, lam.Lam.ZERO)
    | program.Ring.Z _ =>
      do
      let (f1, coins2) ← fq.F.draw coins
      ok (coins2, k.K.ZERO, f1, lam.Lam.ZERO)
    | program.Ring.L n =>
      do
      let (l1, coins2) ← lam.Lam.draw coins n
      ok (coins2, k.K.ZERO, fq.F.ZERO, l1)
    | program.Ring.P =>
      do
      let (f1, coins2) ← fq.F.draw coins
      ok (coins2, k.K.ZERO, f1, lam.Lam.ZERO)
    | program.Ring.Six =>
      do
      let (f1, coins2) ← fq.F.draw coins
      ok (coins2, k.K.ZERO, f1, lam.Lam.ZERO)
    | program.Ring.Short =>
      do
      let (f1, coins2) ← fq.F.draw coins
      ok (coins2, k.K.ZERO, f1, lam.Lam.ZERO)
    | program.Ring.P26 =>
      do
      let (f1, coins2) ← fq.F.draw coins
      ok (coins2, k.K.ZERO, f1, lam.Lam.ZERO)
    | program.Ring.Large =>
      do
      let (f1, coins2) ← fq.F.draw coins
      ok (coins2, k.K.ZERO, f1, lam.Lam.ZERO)
    | program.Ring.Large6 =>
      do
      let (f1, coins2) ← fq.F.draw coins
      ok (coins2, k.K.ZERO, f1, lam.Lam.ZERO)
  let none1 ←
    match ring with
    | program.Ring.Bit =>
      do
      let s ← store.Data.f shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
      ok (store.Data.F v)
    | program.Ring.Residue =>
      do
      let s ← store.Data.f shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
      ok (store.Data.F v)
    | program.Ring.K =>
      do
      let s ← store.Data.k shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO i
      ok (store.Data.K v)
    | program.Ring.F =>
      do
      let s ← store.Data.f shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
      ok (store.Data.F v)
    | program.Ring.Z _ =>
      do
      let s ← store.Data.f shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
      ok (store.Data.F v)
    | program.Ring.L _ =>
      do
      let s ← store.Data.l shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO i
      ok (store.Data.L v)
    | program.Ring.P =>
      do
      let s ← store.Data.f shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
      ok (store.Data.F v)
    | program.Ring.Six =>
      do
      let s ← store.Data.f shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
      ok (store.Data.F v)
    | program.Ring.Short =>
      do
      let s ← store.Data.f shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
      ok (store.Data.F v)
    | program.Ring.P26 =>
      do
      let s ← store.Data.f shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
      ok (store.Data.F v)
    | program.Ring.Large =>
      do
      let s ← store.Data.f shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
      ok (store.Data.F v)
    | program.Ring.Large6 =>
      do
      let s ← store.Data.f shown
      let i := Slice.len s
      let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i
      ok (store.Data.F v)
  let i := Slice.len claims
  let (claims1, good) ←
    check.fold_slots_loop { start := 0#usize, «end» := i } claims plan store1
      wait shown k1 f l true none1
  ok (good, claims1, coins1)

/-- [seed_engine::check::{seed_engine::check::Claim}::fold]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Claim.fold
  (self : check.Claim) (plan : program.Plan) (folds : program.Folds)
  (store1 : store.Store) (level : Std.Usize) (coins : mldsa.keccak.Stream) :
  Result (Bool × check.Claim × mldsa.keccak.Stream)
  := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Place)
      folds.levels level
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps p
  match s.out with
  | none => ok (false, self, coins)
  | some kept =>
    let wait ← if folds.split
               then ok (level = 0#usize)
               else ok false
    let shown ← store.Store.point store1 kept
    let (r, n) ←
      match folds.ring with
      | program.Ring.Bit => ok (program.Ring.Bit, 0#usize)
      | program.Ring.Residue => ok (program.Ring.Residue, 0#usize)
      | program.Ring.K => ok (program.Ring.K, 0#usize)
      | program.Ring.F => ok (program.Ring.F, 0#usize)
      | program.Ring.Z _ => ok (folds.ring, 0#usize)
      | program.Ring.L n1 => ok (folds.ring, n1)
      | program.Ring.P => ok (program.Ring.P, 0#usize)
      | program.Ring.Six => ok (program.Ring.Six, 0#usize)
      | program.Ring.Short => ok (program.Ring.Short, 0#usize)
      | program.Ring.P26 => ok (program.Ring.P26, 0#usize)
      | program.Ring.Large => ok (program.Ring.Large, 0#usize)
      | program.Ring.Large6 => ok (program.Ring.Large6, 0#usize)
    match self with
    | check.Either.K s1 =>
      let s2 ← store.Data.k shown
      let (k1, coins1) ← k.K.draw coins
      let (b, s3) ←
        check.Side.fold k.K.Insts.Seed_engineCheckBig s1 plan store1 wait s2 k1
      ok (b, check.Either.K s3, coins1)
    | check.Either.F s1 =>
      let s2 ← store.Data.f shown
      let (f, coins1) ← fq.F.draw coins
      let (b, s3) ←
        check.Side.fold fq.F.Insts.Seed_engineCheckBig s1 plan store1 wait s2 f
      ok (b, check.Either.F s3, coins1)
    | check.Either.Narrow s1 =>
      let s2 ← store.Data.l shown
      let (l, coins1) ← lam.Lam.draw coins n
      let (b, s3) ←
        check.ring.Side.fold U32.Insts.Seed_engineLamWord s1 store1 s2 l
      ok (b, check.Either.Narrow s3, coins1)
    | check.Either.Wide s1 =>
      let s2 ← store.Data.l shown
      let (l, coins1) ← lam.Lam.draw coins n
      let (b, s3) ←
        check.ring.Side.fold U64.Insts.Seed_engineLamWord s1 store1 s2 l
      ok (b, check.Either.Wide s3, coins1)
    | check.Either.Six s1 =>
      let s2 ← store.Data.six shown
      let (s3, coins1) ← prime.Six.draw coins
      let (b, s4) ←
        check.Side.fold prime.Six.Insts.Seed_engineCheckBig s1 plan store1 wait
          s2 s3
      ok (b, check.Either.Six s4, coins1)
    | check.Either.P s1 =>
      let s2 ← store.Data.p shown
      let (p1, coins1) ← fp.P.draw coins
      let (b, s3) ←
        check.Side.fold fp.P.Insts.Seed_engineCheckBig s1 plan store1 wait s2
          p1
      ok (b, check.Either.P s3, coins1)
    | check.Either.Large s1 =>
      let s2 ← store.Data.large shown
      let (s3, coins1) ← large.Six.draw coins
      let (b, s4) ←
        check.Side.fold large.Six.Insts.Seed_engineCheckBig s1 plan store1 wait
          s2 s3
      ok (b, check.Either.Large s4, coins1)
    | check.Either.BySlot claims =>
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut claims)
      let (b, s2, coins1) ←
        check.fold_slots s1 plan store1 (wait, r) shown coins
      let claims1 := deref_mut_back s2
      ok (b, check.Either.BySlot claims1, coins1)

/-- [seed_engine::check::{seed_engine::check::Claim}::values_in]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Claim.values_in
  (self : check.Claim) (k1 : Std.Usize) (plan : program.Plan)
  (folds : program.Folds) (store1 : store.Store) (level : Std.Usize) :
  Result store.Data
  := do
  match self with
  | check.Either.K _ => ok store.Data.None
  | check.Either.F _ => ok store.Data.None
  | check.Either.Narrow _ => ok store.Data.None
  | check.Either.Wide _ => ok store.Data.None
  | check.Either.Six _ => ok store.Data.None
  | check.Either.P _ => ok store.Data.None
  | check.Either.Large _ => ok store.Data.None
  | check.Either.BySlot claims =>
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.One)
        claims k1
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        folds.blocks level
    check.One.values o plan store1 i

/-- [seed_engine::check::{seed_engine::check::Claim}::left_in]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Claim.left_in
  (self : check.Claim) (k1 : Std.Usize) : Result store.Data := do
  match self with
  | check.Either.K _ => ok store.Data.None
  | check.Either.F _ => ok store.Data.None
  | check.Either.Narrow _ => ok store.Data.None
  | check.Either.Wide _ => ok store.Data.None
  | check.Either.Six _ => ok store.Data.None
  | check.Either.P _ => ok store.Data.None
  | check.Either.Large _ => ok store.Data.None
  | check.Either.BySlot claims =>
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.One)
        claims k1
    check.One.left o

/-- [seed_engine::check::{seed_engine::check::Claim}::left]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Claim.left (self : check.Claim) : Result store.Data := do
  match self with
  | check.Either.K s =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) 
        s.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ k1 ] : Array k.K 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    k.K.Insts.Seed_engineCheckWhole.wrap ret
  | check.Either.F s =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) 
        s.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array fq.F 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    fq.F.Insts.Seed_engineCheckWhole.wrap ret
  | check.Either.Narrow s =>
    check.ring.Side.left U32.Insts.Seed_engineLamWord s
  | check.Either.Wide s => check.ring.Side.left U64.Insts.Seed_engineLamWord s
  | check.Either.Six s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prime.Six) 
        s.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s1 ] : Array prime.Six
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    prime.Six.Insts.Seed_engineCheckWhole.wrap ret
  | check.Either.P s =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) 
        s.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    fp.P.Insts.Seed_engineCheckWhole.wrap ret
  | check.Either.Large s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice large.Six) 
        s.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s1 ] : Array large.Six
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.Large ret)
  | check.Either.BySlot _ => ok store.Data.None

/-- [seed_engine::check::{seed_engine::check::Claim}::tested]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.Claim.tested
  (self : check.Claim) (plan : program.Plan) (folds : program.Folds)
  (store1 : store.Store) :
  Result store.Data
  := do
  match self with
  | check.Either.K s =>
    let v ← check.Side.tested k.K.Insts.Seed_engineCheckBig s plan folds store1
    k.K.Insts.Seed_engineCheckWhole.wrap v
  | check.Either.F s =>
    let v ←
      check.Side.tested fq.F.Insts.Seed_engineCheckBig s plan folds store1
    fq.F.Insts.Seed_engineCheckWhole.wrap v
  | check.Either.Narrow s =>
    check.ring.Side.tested U32.Insts.Seed_engineLamWord s plan folds store1
  | check.Either.Wide s =>
    check.ring.Side.tested U64.Insts.Seed_engineLamWord s plan folds store1
  | check.Either.Six s =>
    let v ←
      check.Side.tested prime.Six.Insts.Seed_engineCheckBig s plan folds store1
    prime.Six.Insts.Seed_engineCheckWhole.wrap v
  | check.Either.P s =>
    let v ←
      check.Side.tested fp.P.Insts.Seed_engineCheckBig s plan folds store1
    fp.P.Insts.Seed_engineCheckWhole.wrap v
  | check.Either.Large s =>
    let v ←
      check.Side.tested large.Six.Insts.Seed_engineCheckBig s plan folds store1
    ok (store.Data.Large v)
  | check.Either.BySlot claims =>
    let s := alloc.vec.Vec.deref claims
    check.tested_slots s plan folds store1

end seed_engine
