-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
import Rust.Seed.Funs.Field
import Rust.Seed.Funs.Log
import Rust.Seed.Funs.Open
import Rust.Seed.Funs.Setup
import Rust.Seed.Funs.Source
import Rust.Seed.Funs.Wire
import Rust.Seed.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::deal::sum]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.sum
  (g : Slice Std.U16) (point : Slice Std.U16) (len : Std.Usize) :
  Result (Array Std.U16 36#usize)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U16) point { «end» := len }
  let out ← field.hankel 36#usize g s
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U16) point
      { start := len }
  let s3 ← field.add_assign s1 s2
  ok (to_slice_mut_back s3)

/-- [varve::deal::ROWS]
    Source: 'varve/src/deal.rs' -/
@[global_simps, irreducible] def _root_.varve.deal.ROWS : Std.Usize := 36#usize

/-- [varve::deal::weigh]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.weigh
  (run : Array Std.U8 48#usize) (kind : Std.Usize) (dealer : Std.U16)
  (parts : Slice (Array Std.U8 48#usize)) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← lift (UScalar.cast .U8 kind)
  let i1 ← lift (UScalar.cast .U8 dealer)
  let i2 ← len + deal.ROWS
  let i3 ← i2 - 1#usize
  hash.weigh run i i1 parts i3

/-- [varve::deal::stream]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.stream
  (run : Array Std.U8 48#usize) (kind : Std.Usize) (dealer : Std.U16)
  («to» : Std.U16) (key : Array Std.U8 32#usize) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← lift (UScalar.cast .U8 kind)
  let i1 ← lift (UScalar.cast .U8 dealer)
  let i2 ← lift (UScalar.cast .U8 «to»)
  let i3 ← len + deal.ROWS
  hash.stream run i i1 i2 key i3

/-- [varve::deal::carry]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.carry
  (s : deal.Sharing) (nodes : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize) (x : Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let w ← field.weights nodes x
  let skip ← if s.zero
             then ok 1#usize
             else ok 0#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U16) w { start := skip }
  let i := Slice.len rows
  let v ← field.first i
  let s2 := alloc.vec.Vec.deref v
  field.combine s1 rows s2 0#usize len

/-- [varve::deal::{varve::deal::Frame}::point]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.point
  (self : deal.Frame) (kind : Std.Usize) (dealer : Std.U16) (j : Std.U16)
  («at» : Slice Std.U16) (digests : Slice (Array Std.U8 48#usize))
  (sums : Slice (alloc.vec.Vec Std.U16)) (key : Array Std.U8 32#usize)
  (rest : Slice Std.U8) :
  Result (Option ((zeroize.Zeroizing (alloc.vec.Vec Std.U16)) × Std.Usize))
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Sharing)
      self.sharings kind
  let v ← deal.stream self.run kind dealer j key s.len
  let point ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v
  let o ← setup.place «at» j
  let b := core.option.Option.is_none o
  if b
  then
    let i ← s.len + deal.ROWS
    let used ← field.packed_len i
    let i1 := Slice.len rest
    if i1 < used
    then ok none
    else
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U16.Insts.ZeroizeDefaultIsZeroes)) point
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rest
          { «end» := used }
      let i2 ← s.len + deal.ROWS
      let o1 ← field.unpack s2 i2
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s3 := alloc.vec.Vec.deref val
        let s4 ← field.add_assign s1 s3
        let v2 ← deal.weigh self.run kind dealer digests s.len
        let s5 := alloc.vec.Vec.deref v2
        let v3 := deref_mut_back1 s4
        let point1 := deref_mut_back v3
        let v4 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U16.Insts.ZeroizeDefaultIsZeroes)) point1
        let s6 := alloc.vec.Vec.deref v4
        let found ← deal.sum s5 s6 s.len
        let s7 ← lift (Array.to_slice found)
        let v5 ← deal.carry s «at» sums deal.ROWS j
        let s8 := alloc.vec.Vec.deref v5
        let b1 ← field.equal s7 s8
        let passes ← ct.open core.core.marker.CopyBool b1
        let (v6, deref_mut_back2) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U16.Insts.ZeroizeDefaultIsZeroes)) point1
        let (s9, index_mut_back) ←
          alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U16) v6
            { start := s.len }
        let s10 ←
          Slice.Insts.ZeroizeZeroize.zeroize U16.Insts.ZeroizeDefaultIsZeroes
            s9
        let v7 := index_mut_back s10
        let point2 := deref_mut_back2 v7
        let (v8, deref_mut_back3) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U16.Insts.ZeroizeDefaultIsZeroes)) point2
        let v9 ← alloc.vec.Vec.truncate Global v8 s.len
        if passes
        then let point3 := deref_mut_back3 v9
             ok (some (point3, used))
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((zeroize.Zeroizing (alloc.vec.Vec Std.U16)) × Std.Usize) residual
  else
    let v1 ← deal.weigh self.run kind dealer digests s.len
    let s1 := alloc.vec.Vec.deref v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) point
    let s2 := alloc.vec.Vec.deref v2
    let found ← deal.sum s1 s2 s.len
    let s3 ← lift (Array.to_slice found)
    let v3 ← deal.carry s «at» sums deal.ROWS j
    let s4 := alloc.vec.Vec.deref v3
    let b1 ← field.equal s3 s4
    let passes ← ct.open core.core.marker.CopyBool b1
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) point
    let (s5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U16) v4 { start := s.len }
    let s6 ←
      Slice.Insts.ZeroizeZeroize.zeroize U16.Insts.ZeroizeDefaultIsZeroes s5
    let v5 := index_mut_back s6
    let point1 := deref_mut_back v5
    let (v6, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) point1
    let v7 ← alloc.vec.Vec.truncate Global v6 s.len
    if passes
    then let point2 := deref_mut_back1 v7
         ok (some (point2, 0#usize))
    else ok none

/-- [varve::deal::{varve::deal::Frame}::node_rows]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.node_rows
  (self : deal.Frame) (kind : Std.Usize) : Result Std.Usize := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Sharing)
      self.sharings kind
  if s.zero
  then ok s.degree
  else s.degree + 1#usize

/-- [varve::deal::nodes]: loop body 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.nodes_loop.body
  (members : Slice Std.U16) (dealer_at : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← dealer_at + k
    let i1 := Slice.len members
    let i2 ← i % i1
    let i3 ← Slice.index_usize members i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [varve::deal::nodes]: loop 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.nodes_loop
  (iter : core.ops.range.Range Std.Usize) (members : Slice Std.U16)
  (dealer_at : Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => deal.nodes_loop.body members dealer_at iter1 out1)
    (iter, out)

/-- [varve::deal::nodes]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.nodes
  (members : Slice Std.U16) (dealer_at : Std.Usize) (degree : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#u16 ] : Array Std.U16
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i ← degree + 1#usize
  deal.nodes_loop { start := 1#usize, «end» := i } members dealer_at ret

/-- [varve::deal::{varve::deal::Frame}::points]: loop body 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.Frame.points_loop.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (dealer : Std.U16) (j : Std.U16) (digests : Slice (Array Std.U8 48#usize))
  (sums : Slice (alloc.vec.Vec Std.U16)) (key : Array Std.U8 32#usize)
  (rest : Slice Std.U8) (dealer_at : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (shares : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  (used : Std.Usize) (row : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) × Std.Usize × Std.Usize)
    (Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i1 := Slice.len rest
    if used = i1
    then ok (done (some shares))
    else ok (done none)
  | some kind =>
    let s := alloc.vec.Vec.deref v
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Sharing)
        v2 kind
    let «at» ← deal.nodes s dealer_at s1.degree
    let i1 ←
      deal.Frame.node_rows
        { run := a, n := i, members := v, keys := v1, sharings := v2 } kind
    let next ← row + i1
    let s2 := alloc.vec.Vec.deref «at»
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (alloc.vec.Vec Std.U16)) sums { start := row, «end» := next }
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) rest
        { start := used }
    let o1 ←
      deal.Frame.point
        { run := a, n := i, members := v, keys := v1, sharings := v2 } kind
        dealer j s2 digests s3 key s4
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (point, bytes) := val
      let shares1 ← alloc.vec.Vec.push shares point
      let used1 ← used + bytes
      ok (cont (iter1, shares1, used1, next))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) residual
      ok (done o2)

/-- [varve::deal::{varve::deal::Frame}::points]: loop 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.Frame.points_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (dealer : Std.U16) (j : Std.U16) (digests : Slice (Array Std.U8 48#usize))
  (sums : Slice (alloc.vec.Vec Std.U16)) (key : Array Std.U8 32#usize)
  (rest : Slice Std.U8) (dealer_at : Std.Usize)
  (shares : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  (used : Std.Usize) (row : Std.Usize) :
  Result (Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  := do
  loop
    (fun (iter1, shares1, used1, row1) => deal.Frame.points_loop.body a i v v1
      v2 dealer j digests sums key rest dealer_at iter1 shares1 used1 row1)
    (iter, shares, used, row)

/-- [varve::deal::{varve::deal::Frame}::points]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.points
  (self : deal.Frame) (dealer : Std.U16) (j : Std.U16)
  (digests : Slice (Array Std.U8 48#usize))
  (sums : Slice (alloc.vec.Vec Std.U16)) (key : Array Std.U8 32#usize)
  (rest : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  := do
  let s := alloc.vec.Vec.deref self.members
  let o ← setup.place s dealer
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len self.sharings
    deal.Frame.points_loop { start := 0#usize, «end» := i } self.run 
      self.n self.members self.keys self.sharings dealer j digests sums key
      rest val (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
      0#usize 0#usize
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) residual

/-- [varve::deal::{varve::deal::Frame}::receive]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.receive
  (self : deal.Frame) (dealer : Std.U16) (j : Std.U16)
  (digests : Slice (Array Std.U8 48#usize))
  (sums : Slice (alloc.vec.Vec Std.U16)) (dk : Slice Std.U8)
  (part : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  := do
  let i := Slice.len part
  if i < wire.CAPSULE
  then ok none
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) part
        { «end» := wire.CAPSULE }
    let o ← ext.decapsulate dk s
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) val
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
          { start := wire.CAPSULE }
      deal.Frame.points self dealer j digests sums a s1
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) residual

/-- [varve::deal::{varve::deal::Frame}::sums]: loop body 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.Frame.sums_loop0.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (iter : core.ops.range.Range Std.Usize) (count1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count1)
  | some kind =>
    let i1 ←
      deal.Frame.node_rows
        { run := a, n := i, members := v, keys := v1, sharings := v2 } kind
    let count2 ← count1 + i1
    ok (cont (iter1, count2))

/-- [varve::deal::{varve::deal::Frame}::sums]: loop 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.Frame.sums_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (count1 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count2) => deal.Frame.sums_loop0.body a i v v1 v2 iter1
      count2)
    (iter, count1)

/-- [varve::deal::{varve::deal::Frame}::sums]: loop body 1:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.Frame.sums_loop1.body
  (values : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))) (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let i ← k * deal.ROWS
    let i1 ← k + 1#usize
    let i2 ← i1 * deal.ROWS
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
        values { start := i, «end» := i2 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU16 s
    let rows1 ← alloc.vec.Vec.push rows v
    ok (cont (iter1, rows1))

/-- [varve::deal::{varve::deal::Frame}::sums]: loop 1:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.Frame.sums_loop1
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U16)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, rows1) => deal.Frame.sums_loop1.body values iter1 rows1)
    (iter, rows)

/-- [varve::deal::{varve::deal::Frame}::sums]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.sums
  (self : deal.Frame) (body : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  let i := alloc.vec.Vec.len self.sharings
  let count1 ←
    deal.Frame.sums_loop0 { start := 0#usize, «end» := i } self.run self.n
      self.members self.keys self.sharings 0#usize
  let i1 ← count1 * deal.ROWS
  let o ← field.unpack body i1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let rows ←
      deal.Frame.sums_loop1 { start := 0#usize, «end» := count1 } val
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U16))
    ok (some rows)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U16)) residual

/-- [varve::deal::coins]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.coins
  (seed : source.Source) («to» : Std.U16) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  source.Source.key seed 1#u8 «to»

/-- [varve::deal::{varve::deal::Frame}::reopen]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.reopen
  (self : deal.Frame) (dealer : Std.U16) (j : Std.U16)
  (digests : Slice (Array Std.U8 48#usize))
  (sums : Slice (alloc.vec.Vec Std.U16)) (m : Array Std.U8 32#usize)
  (rest : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  := do
  let s := alloc.vec.Vec.deref self.members
  let o ← setup.place s j
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.keys val
    let s1 := alloc.vec.Vec.deref v
    let o1 ← ext.encapsulate s1 m
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (part, key) := val1
      let part1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 part rest
      let s2 := alloc.vec.Vec.deref part1
      let a ← log.part_digest s2
      let i ← lift (UScalar.cast .Usize j)
      let i1 ← i - 1#usize
      let a1 ← Slice.index_usize digests i1
      let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a1
      if b
      then ok none
      else
        let a2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) key
        deal.Frame.points self dealer j digests sums a2 rest
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) residual

/-- [varve::deal::{impl core::clone::Clone for varve::deal::Sharing}::clone]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Sharing.Insts.CoreCloneClone.clone
  (self : deal.Sharing) : Result deal.Sharing := do
  ok self

/-- Trait implementation: [varve::deal::{impl core::clone::Clone for varve::deal::Sharing}]
    Source: 'varve/src/deal.rs' -/
@[reducible]
def _root_.varve.deal.Sharing.Insts.CoreCloneClone : core.clone.Clone deal.Sharing := {
  clone := deal.Sharing.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [varve::deal::{impl core::marker::Copy for varve::deal::Sharing}]
    Source: 'varve/src/deal.rs' -/
@[reducible]
def _root_.varve.deal.Sharing.Insts.CoreMarkerCopy : core.marker.Copy deal.Sharing := {
  cloneInst := deal.Sharing.Insts.CoreCloneClone
}

/-- [varve::deal::sums_at]: loop body 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.sums_at_loop.body
  (g : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ← Slice.index_usize rows k
    let s := alloc.vec.Vec.deref v
    let a ← deal.sum g s len
    let s1 ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 out s1
    ok (cont (iter1, out1))

/-- [varve::deal::sums_at]: loop 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.sums_at_loop
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => deal.sums_at_loop.body g rows len iter1 out1)
    (iter, out)

/-- [varve::deal::sums_at]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.sums_at
  (g : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i := Slice.len rows
  deal.sums_at_loop { start := 0#usize, «end» := i } g rows len out

/-- [varve::deal::digests_of]: loop body 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.digests_of_loop.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize parts j
    let s := alloc.vec.Vec.deref v
    let a ← log.part_digest s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [varve::deal::digests_of]: loop 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.digests_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, out1) => deal.digests_of_loop.body parts iter1 out1)
    (iter, out)

/-- [varve::deal::digests_of]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.digests_of
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  let i := Slice.len parts
  deal.digests_of_loop { start := 0#usize, «end» := i } parts
    (alloc.vec.Vec.new (Array Std.U8 48#usize))

/-- [varve::deal::wipe]: loop body 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.wipe_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U16))) (Slice (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let (v, index_mut_back) ← Slice.index_mut_usize rows i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes) v
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [varve::deal::wipe]: loop 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.wipe_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U16)) :
  Result (Slice (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, rows1) => deal.wipe_loop.body iter1 rows1)
    (iter, rows)

/-- [varve::deal::wipe]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.wipe
  (rows : Slice (alloc.vec.Vec Std.U16)) :
  Result (Slice (alloc.vec.Vec Std.U16))
  := do
  let i := Slice.len rows
  deal.wipe_loop { start := 0#usize, «end» := i } rows

/-- [varve::deal::{varve::deal::Frame}::rows]: loop body 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.Frame.rows_loop.body
  (a : Array Std.U8 48#usize) (kind : Std.Usize) (me : Std.U16)
  («at» : Slice Std.U16)
  (keys : Slice (zeroize.Zeroizing (Array Std.U8 32#usize))) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))) (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let i1 ← Slice.index_usize «at» k
    let i2 ← Slice.index_usize «at» k
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← i3 - 1#usize
    let z ← Slice.index_usize keys i4
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let v ← deal.stream a kind me i1 a1 i
    let rows1 ← alloc.vec.Vec.push rows v
    ok (cont (iter1, rows1))

/-- [varve::deal::{varve::deal::Frame}::rows]: loop 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.Frame.rows_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (kind : Std.Usize) (me : Std.U16) («at» : Slice Std.U16)
  (keys : Slice (zeroize.Zeroizing (Array Std.U8 32#usize))) (i : Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, rows1) => deal.Frame.rows_loop.body a kind me «at» keys i
      iter1 rows1)
    (iter, rows)

/-- [varve::deal::{varve::deal::Frame}::rows]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.rows
  (self : deal.Frame) (kind : Std.Usize) (me : Std.U16) («at» : Slice Std.U16)
  (keys : Slice (zeroize.Zeroizing (Array Std.U8 32#usize)))
  (constants : Slice Std.U16) (seed : source.Source) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U16))
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Sharing)
      self.sharings kind
  let rows ←
    if s.zero
    then ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U16))
    else
      do
      let i := Slice.len constants
      let i1 ← i + deal.ROWS
      let row := alloc.vec.Vec.with_capacity Std.U16 i1
      let row1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU16 row constants
      let i2 ← lift (UScalar.cast .U16 kind)
      let blinds ← source.Source.values seed 2#u8 i2 deal.ROWS
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U16.Insts.ZeroizeDefaultIsZeroes)) blinds
      let s1 := alloc.vec.Vec.deref v
      let row2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 row1 s1
      alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)) row2
  let i := Slice.len «at»
  deal.Frame.rows_loop { start := 1#usize, «end» := i } self.run kind me «at»
    keys s.len rows

/-- [varve::deal::{varve::deal::Frame}::hand_out]: loop body 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.Frame.hand_out_loop.body
  (a : Array Std.U8 48#usize) (v : alloc.vec.Vec Std.U16) (kind : Std.Usize)
  (me : Std.U16) («at» : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16))
  (keys : Slice (zeroize.Zeroizing (Array Std.U8 32#usize))) (s : deal.Sharing)
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) ((Slice (alloc.vec.Vec Std.U8)) × deal.Sharing))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, s))
  | some m =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v m
    if j != me
    then
      let o1 ← setup.place «at» j
      let b := core.option.Option.is_none o1
      if b
      then
        let i ← s.len + deal.ROWS
        let point ← deal.carry s «at» rows i j
        let i1 ← lift (UScalar.cast .Usize j)
        let i2 ← i1 - 1#usize
        let z ← Slice.index_usize keys i2
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let v1 ← deal.stream a kind me j a1 s.len
        let pad ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v1
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut point)
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U16.Insts.ZeroizeDefaultIsZeroes)) pad
        let s2 := alloc.vec.Vec.deref v2
        let s3 ← field.sub_assign s1 s2
        let point1 := deref_mut_back s3
        let s4 := alloc.vec.Vec.deref point1
        let i3 ← lift (UScalar.cast .Usize j)
        let i4 ← i3 - 1#usize
        let (v3, index_mut_back) ← Slice.index_mut_usize parts i4
        let v4 ← field.pack s4 v3
        let s5 := index_mut_back v4
        ok (cont (iter1, s5))
      else ok (cont (iter1, parts))
    else ok (cont (iter1, parts))

/-- [varve::deal::{varve::deal::Frame}::hand_out]: loop 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.Frame.hand_out_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (v : alloc.vec.Vec Std.U16) (kind : Std.Usize) (me : Std.U16)
  («at» : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16))
  (keys : Slice (zeroize.Zeroizing (Array Std.U8 32#usize)))
  (parts : Slice (alloc.vec.Vec Std.U8)) (s : deal.Sharing) :
  Result ((Slice (alloc.vec.Vec Std.U8)) × deal.Sharing)
  := do
  loop
    (fun (iter1, parts1) => deal.Frame.hand_out_loop.body a v kind me «at» rows
      keys s iter1 parts1)
    (iter, parts)

/-- [varve::deal::{varve::deal::Frame}::hand_out]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.hand_out
  (self : deal.Frame) (kind : Std.Usize) (me : Std.U16) («at» : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16))
  (keys : Slice (zeroize.Zeroizing (Array Std.U8 32#usize)))
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U16) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Sharing)
      self.sharings kind
  let i := alloc.vec.Vec.len self.members
  let (parts1, s1) ←
    deal.Frame.hand_out_loop { start := 0#usize, «end» := i } self.run
      self.members kind me «at» rows keys parts s
  let i1 ← s1.len + deal.ROWS
  let own ← deal.carry s1 «at» rows i1 me
  let (s2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U16) own { start := s1.len }
  let s3 ←
    Slice.Insts.ZeroizeZeroize.zeroize U16.Insts.ZeroizeDefaultIsZeroes s2
  let own1 := index_mut_back s3
  let own2 ← alloc.vec.Vec.truncate Global own1 s1.len
  ok (own2, parts1)

/-- [varve::deal::{varve::deal::Frame}::capsule]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.capsule
  (self : deal.Frame) (me : Std.U16) (j : Std.U16) (seed : source.Source) :
  Result (Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
    32#usize))))
  := do
  if j != me
  then
    let s := alloc.vec.Vec.deref self.members
    let o ← setup.place s j
    match o with
    | none =>
      let a := Array.repeat 32#usize 0#u8
      let z ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      ok (some (alloc.vec.Vec.new Std.U8, z))
    | some m =>
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.keys m
      let s1 := alloc.vec.Vec.deref v
      let z ← deal.coins seed j
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      ext.encapsulate s1 a
  else
    let a := Array.repeat 32#usize 0#u8
    let z ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    ok (some (alloc.vec.Vec.new Std.U8, z))

/-- [varve::deal::{varve::deal::Frame}::capsules]: loop body 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.Frame.capsules_loop.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (me : Std.U16) (seed : source.Source) (iter : core.ops.range.Range Std.U16)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (keys : alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8
    32#usize)))) (Option ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (some (parts, keys)))
  | some j =>
    let o1 ←
      deal.Frame.capsule
        { run := a, n := i, members := v, keys := v1, sharings := v2 } me j
        seed
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (capsule, key) := val
      let parts1 ← alloc.vec.Vec.push parts capsule
      let keys1 ← alloc.vec.Vec.push keys key
      ok (cont (iter1, parts1, keys1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
          (zeroize.Zeroizing (Array Std.U8 32#usize)))) residual
      ok (done o2)

/-- [varve::deal::{varve::deal::Frame}::capsules]: loop 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.Frame.capsules_loop
  (iter : core.ops.range.Range Std.U16) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (me : Std.U16) (seed : source.Source)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (keys : alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize))) :
  Result (Option ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (zeroize.Zeroizing (Array Std.U8 32#usize)))))
  := do
  loop
    (fun (iter1, parts1, keys1) => deal.Frame.capsules_loop.body a i v v1 v2 me
      seed iter1 parts1 keys1)
    (iter, parts, keys)

/-- [varve::deal::{varve::deal::Frame}::capsules]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.capsules
  (self : deal.Frame) (me : Std.U16) (seed : source.Source) :
  Result (Option ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (zeroize.Zeroizing (Array Std.U8 32#usize)))))
  := do
  let keys :=
    alloc.vec.Vec.with_capacity (zeroize.Zeroizing (Array Std.U8 32#usize))
      self.n
  let i ← lift (UScalar.cast .U16 self.n)
  let i1 ← i + 1#u16
  deal.Frame.capsules_loop { start := 1#u16, «end» := i1 } self.run self.n
    self.members self.keys self.sharings me seed (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U8)) keys

/-- [varve::deal::{varve::deal::Frame}::deal]: loop body 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.Frame.deal_loop0.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (me : Std.U16)
  (constants : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  (seed : source.Source) (me_at : Std.Usize)
  (keys : alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (all_rows : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  (own : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    Std.U16))) × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))) × (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U16)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, all_rows, own))
  | some kind =>
    let s := alloc.vec.Vec.deref v
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Sharing)
        v2 kind
    let «at» ← deal.nodes s me_at s1.degree
    let s2 := alloc.vec.Vec.deref «at»
    let s3 := alloc.vec.Vec.deref keys
    let z ← Slice.index_usize constants kind
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) z
    let s4 := alloc.vec.Vec.deref v3
    let rows ←
      deal.Frame.rows
        { run := a, n := i, members := v, keys := v1, sharings := v2 } kind me
        s2 s3 s4 seed
    let s5 := alloc.vec.Vec.deref «at»
    let s6 := alloc.vec.Vec.deref rows
    let s7 := alloc.vec.Vec.deref keys
    let (s8, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parts)
    let (v4, s9) ←
      deal.Frame.hand_out
        { run := a, n := i, members := v, keys := v1, sharings := v2 } kind me
        s5 s6 s7 s8
    let z1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v4
    let own1 ← alloc.vec.Vec.push own z1
    let all_rows1 ← alloc.vec.Vec.push all_rows rows
    let parts1 := deref_mut_back s9
    ok (cont (iter1, parts1, all_rows1, own1))

/-- [varve::deal::{varve::deal::Frame}::deal]: loop 0:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.Frame.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (me : Std.U16)
  (constants : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  (seed : source.Source) (me_at : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (keys : alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize)))
  (all_rows : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  (own : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U16))) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  := do
  loop
    (fun (iter1, parts1, all_rows1, own1) => deal.Frame.deal_loop0.body a i v
      v1 v2 me constants seed me_at keys iter1 parts1 all_rows1 own1)
    (iter, parts, all_rows, own)

/-- [varve::deal::{varve::deal::Frame}::deal]: loop body 1:
    Source: 'varve/src/deal.rs' -/
@[rust_loop_body]
def _root_.varve.deal.Frame.deal_loop1.body
  (a : Array Std.U8 48#usize) (v : alloc.vec.Vec deal.Sharing) (me : Std.U16)
  (digests : alloc.vec.Vec (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize)
  (all_rows : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  (sums : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U16))) × (alloc.vec.Vec Std.U16))
    (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some kind =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Sharing)
        v kind
    let s1 := alloc.vec.Vec.deref digests
    let v1 ← deal.weigh a kind me s1 s.len
    let s2 := alloc.vec.Vec.deref v1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U16))) all_rows kind
    let s3 := alloc.vec.Vec.deref v2
    let sums1 ← deal.sums_at s2 s3 s.len sums
    let (v3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec Std.U16))) all_rows kind
    let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v3)
    let s5 ← deal.wipe s4
    let v4 := deref_mut_back s5
    let all_rows1 := index_mut_back v4
    ok (cont (iter1, all_rows1, sums1))

/-- [varve::deal::{varve::deal::Frame}::deal]: loop 1:
    Source: 'varve/src/deal.rs' -/
@[rust_loop]
def _root_.varve.deal.Frame.deal_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (v : alloc.vec.Vec deal.Sharing) (me : Std.U16)
  (all_rows : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  (digests : alloc.vec.Vec (Array Std.U8 48#usize))
  (sums : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, all_rows1, sums1) => deal.Frame.deal_loop1.body a v me digests
      iter1 all_rows1 sums1)
    (iter, all_rows, sums)

/-- [varve::deal::{varve::deal::Frame}::deal]:
    Source: 'varve/src/deal.rs' -/
def _root_.varve.deal.Frame.deal
  (self : deal.Frame) (me : Std.U16)
  (constants : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  (seed : source.Source) :
  Result (Option deal.Dealt)
  := do
  let s := alloc.vec.Vec.deref self.members
  let o ← setup.place s me
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← deal.Frame.capsules self me seed
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (parts, keys) := val1
      let i := alloc.vec.Vec.len self.sharings
      let (parts1, all_rows, own) ←
        deal.Frame.deal_loop0 { start := 0#usize, «end» := i } self.run 
          self.n self.members self.keys self.sharings me constants seed val
          parts keys (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec
          Std.U16))) (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec
          Std.U16)))
      let s1 := alloc.vec.Vec.deref parts1
      let digests ← deal.digests_of s1
      let i1 := alloc.vec.Vec.len self.sharings
      let sums ←
        deal.Frame.deal_loop1 { start := 0#usize, «end» := i1 } self.run
          self.sharings me all_rows digests (alloc.vec.Vec.new Std.U16)
      let s2 := alloc.vec.Vec.deref sums
      let v ← open.packed s2
      ok (some { body := v, parts := parts1, own })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        deal.Dealt residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      deal.Dealt residual

end varve
