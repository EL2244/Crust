-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.Pack
import Rust.GyreHelpedBatch.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::levels::BLIND]
    Source: 'gyre-helped/src/levels.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.levels.BLIND : Std.Usize := 16#usize

/-- [gyre_helped::levels::seeded]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.seeded_loop.body
  (m : Std.Usize) (dealer : Std.Usize) (holder : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (is_helper : Bool)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    if is_helper
    then
      let i ← dealer + 1#usize
      let i1 ← i + t
      let i2 ← i1 % m
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, true, out1))
    else
      let i ← holder + t
      let i1 ← i % m
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, false, out1))

/-- [gyre_helped::levels::seeded]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.seeded_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (dealer : Std.Usize)
  (is_helper : Bool) (holder : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, is_helper1, out1) => levels.seeded_loop.body m dealer holder
      iter1 is_helper1 out1)
    (iter, is_helper, out)

/-- [gyre_helped::levels::seeded]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.seeded
  (m : Std.Usize) (h : Std.Usize) (dealer : Std.Usize) (is_helper : Bool)
  (holder : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize h
  levels.seeded_loop { start := 0#usize, «end» := h } m dealer is_helper holder
    out

/-- [gyre_helped::levels::is_seeded]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.is_seeded_loop.body
  (seeds : Slice Std.Usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some t =>
    let i ← Slice.index_usize seeds t
    if i = a
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [gyre_helped::levels::is_seeded]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.is_seeded_loop
  (iter : core.ops.range.Range Std.Usize) (seeds : Slice Std.Usize)
  (a : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => levels.is_seeded_loop.body seeds a iter1 found1)
    (iter, found)

/-- [gyre_helped::levels::is_seeded]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.is_seeded
  (seeds : Slice Std.Usize) (a : Std.Usize) : Result Bool := do
  let i := Slice.len seeds
  levels.is_seeded_loop { start := 0#usize, «end» := i } seeds a false

/-- [gyre_helped::levels::mask_seeds]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.mask_seeds_loop.body
  (holders : Std.Usize) (a : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← a + t
    let i1 ← i % holders
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [gyre_helped::levels::mask_seeds]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.mask_seeds_loop
  (iter : core.ops.range.Range Std.Usize) (holders : Std.Usize) (a : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => levels.mask_seeds_loop.body holders a iter1 out1)
    (iter, out)

/-- [gyre_helped::levels::mask_seeds]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.mask_seeds
  (holders : Std.Usize) (threshold : Std.Usize) (a : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize threshold
  levels.mask_seeds_loop { start := 0#usize, «end» := threshold } holders a out

/-- [gyre_helped::levels::stream]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.stream
  (key1 : Array Std.U8 32#usize) (run : Array Std.U8 64#usize)
  (what : levels.Use) (dealer : Std.Usize) (receiver : Std.Usize) :
  Result hash.Stream
  := do
  let i ← lift (UScalar.cast .U32 dealer)
  let a ← lift (core.num.U32.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U32 receiver)
  let b ← lift (core.num.U32.to_le_bytes i1)
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 102#u8, 111#u8, 114#u8, 109#u8, 115#u8
        ]))
  let s1 ← lift (Array.to_slice key1)
  let s2 ← lift (Array.to_slice run)
  let what1 := read_discriminant what
  let i2 ← lift (IScalar.hcast .U8 what1)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  let s4 ← lift (Array.to_slice a)
  let s5 ← lift (Array.to_slice b)
  let s6 ← lift (Array.to_slice (Array.make 5#usize [ s1, s2, s3, s4, s5 ]))
  hash.stream s s6

/-- [gyre_helped::levels::pad]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.pad_loop.body
  (add_pads : Bool) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U32) (s : hash.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    hash.Stream) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let (p, s1) ← hash.uniform s
    let i1 ←
      if add_pads
      then do
           let i2 ← Slice.index_usize values i
           mldsa.ring.add i2 p
      else do
           let i2 ← Slice.index_usize values i
           mldsa.ring.sub i2 p
    let s2 ← Slice.update values i i1
    ok (cont (iter1, s2, s1))

/-- [gyre_helped::levels::pad]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.pad_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (add_pads : Bool) (s : hash.Stream) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values1, s1) => levels.pad_loop.body add_pads iter1 values1
      s1)
    (iter, values, s)

/-- [gyre_helped::levels::pad]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.pad
  (key1 : Array Std.U8 32#usize) (run : Array Std.U8 64#usize)
  (what : levels.Use) (p : (Std.Usize × Std.Usize)) (values : Slice Std.U32)
  (add_pads : Bool) :
  Result (Slice Std.U32)
  := do
  let (dealer, receiver) := p
  let s ← levels.stream key1 run what dealer receiver
  let i := Slice.len values
  levels.pad_loop { start := 0#usize, «end» := i } values add_pads s

/-- [gyre_helped::levels::mask_tables]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.mask_tables_loop0.body
  (seeds : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some t =>
    let i ← Slice.index_usize seeds t
    let i1 ← pack.point i
    let nodes1 ← alloc.vec.Vec.push nodes i1
    ok (cont (iter1, nodes1))

/-- [gyre_helped::levels::mask_tables]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.mask_tables_loop0
  (iter : core.ops.range.Range Std.Usize) (seeds : Slice Std.Usize)
  (nodes : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, nodes1) => levels.mask_tables_loop0.body seeds iter1 nodes1)
    (iter, nodes)

/-- [gyre_helped::levels::mask_tables]: loop body 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.mask_tables_loop1.body
  (seeds : Slice Std.Usize) (nodes : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let b ← levels.is_seeded seeds j
    if b
    then
      let rows1 ← alloc.vec.Vec.push rows (alloc.vec.Vec.new Std.U32)
      ok (cont (iter1, rows1))
    else
      let s := alloc.vec.Vec.deref nodes
      let i ← pack.point j
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
      let v ← pack.weights s s1
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v 0#usize
      let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v1
      let rows1 ← alloc.vec.Vec.push rows v2
      ok (cont (iter1, rows1))

/-- [gyre_helped::levels::mask_tables]: loop 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.mask_tables_loop1
  (iter : core.ops.range.Range Std.Usize) (seeds : Slice Std.Usize)
  (nodes : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, rows1) => levels.mask_tables_loop1.body seeds nodes iter1
      rows1)
    (iter, rows)

/-- [gyre_helped::levels::mask_tables]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.mask_tables
  (holders : Std.Usize) (seeds : Slice Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let i := Slice.len seeds
  let nodes := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len seeds
  let nodes1 ←
    levels.mask_tables_loop0 { start := 0#usize, «end» := i1 } seeds nodes
  let s := alloc.vec.Vec.deref nodes1
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 0#u32 ]))
  let v ← pack.weights s s1
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) v 0#usize
  let zero ← alloc.vec.CloneVec.clone core.clone.CloneU32 v1
  let rows := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) holders
  let rows1 ←
    levels.mask_tables_loop1 { start := 0#usize, «end» := holders } seeds
      nodes1 rows
  ok (zero, rows1)

/-- [gyre_helped::levels::level_places]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.level_places_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← pack.lane s
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [gyre_helped::levels::level_places]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.level_places_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => levels.level_places_loop.body iter1 out1)
    (iter, out)

/-- [gyre_helped::levels::level_places]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.level_places
  (level : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let out := alloc.vec.Vec.with_capacity Std.U32 level
  levels.level_places_loop { start := 0#usize, «end» := level } out

/-- [gyre_helped::levels::to_places]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.to_places_loop.body
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some a =>
    let i ← pack.point a
    let nodes1 ← alloc.vec.Vec.push nodes i
    ok (cont (iter1, nodes1))

/-- [gyre_helped::levels::to_places]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.to_places_loop
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, nodes1) => levels.to_places_loop.body iter1 nodes1)
    (iter, nodes)

/-- [gyre_helped::levels::to_places]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.to_places
  (m : Std.Usize) (places : Slice Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let nodes := alloc.vec.Vec.with_capacity Std.U32 m
  let nodes1 ← levels.to_places_loop { start := 0#usize, «end» := m } nodes
  let s := alloc.vec.Vec.deref nodes1
  pack.weights s places

/-- [gyre_helped::levels::test]: loop body 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.test_loop0_loop0.body
  (lists : Slice (alloc.vec.Vec Std.U32)) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (column : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some a =>
    let v ← Slice.index_usize lists a
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v e
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        column a
    let column1 := index_mut_back i
    ok (cont (iter1, column1))

/-- [gyre_helped::levels::test]: loop 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.test_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lists : Slice (alloc.vec.Vec Std.U32)) (column : alloc.vec.Vec Std.U32)
  (e : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, column1) => levels.test_loop0_loop0.body lists e iter1
      column1)
    (iter, column)

/-- [gyre_helped::levels::test]: loop body 2:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.test_loop0_loop1.body
  (lists : Slice (alloc.vec.Vec Std.U32)) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (column : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some a =>
    let v ← Slice.index_usize lists a
    let i ← levels.BLIND + e
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        column a
    let column1 := index_mut_back i1
    ok (cont (iter1, column1))

/-- [gyre_helped::levels::test]: loop 2:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.test_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (lists : Slice (alloc.vec.Vec Std.U32)) (column : alloc.vec.Vec Std.U32)
  (e : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, column1) => levels.test_loop0_loop1.body lists e iter1
      column1)
    (iter, column)

/-- [gyre_helped::levels::test]: loop body 3:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.test_loop0_loop2.body
  (to_levels : Slice (alloc.vec.Vec Std.U32)) (column : alloc.vec.Vec Std.U32)
  (at_zero : Std.U32) (iter : core.ops.range.Range Std.Usize) (lanes_ok : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes_ok)
  | some s =>
    let v ← Slice.index_usize to_levels s
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref column
    let i ← pack.dot s1 s2
    if i != at_zero
    then ok (cont (iter1, false))
    else ok (cont (iter1, lanes_ok))

/-- [gyre_helped::levels::test]: loop 3:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.test_loop0_loop2
  (iter : core.ops.range.Range Std.Usize)
  (to_levels : Slice (alloc.vec.Vec Std.U32)) (column : alloc.vec.Vec Std.U32)
  (lanes_ok : Bool) (at_zero : Std.U32) :
  Result Bool
  := do
  loop
    (fun (iter1, lanes_ok1) => levels.test_loop0_loop2.body to_levels column
      at_zero iter1 lanes_ok1)
    (iter, lanes_ok)

/-- [gyre_helped::levels::test]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.test_loop0.body
  (geo : pack.Geometry) (m : Std.Usize) (h : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (lists : Slice (alloc.vec.Vec Std.U32)) (level : Std.Usize)
  (to_levels : Slice (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (column : alloc.vec.Vec Std.U32)
  (degrees_ok : Bool) (lanes_ok : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool × Bool) (Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (degrees_ok, lanes_ok))
  | some e =>
    let column1 ←
      levels.test_loop0_loop0 { start := 0#usize, «end» := geo.m } lists column
        e
    let degrees_ok1 : Bool ←
      if degrees_ok
      then
        let s := alloc.vec.Vec.deref column1
        pack.Geometry.fits
          {
            m,
            h,
            k := i,
            d := i1,
            to_lanes := v,
            to_points := v1,
            seeded := v2,
            fill := v3,
            solved := v4,
            cover := v5,
            extract := v6
          } s geo.h
      else ok false
    let v7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v 0#usize
    let s := alloc.vec.Vec.deref v7
    let s1 := alloc.vec.Vec.deref column1
    let at_zero ← pack.dot s s1
    let column2 ←
      levels.test_loop0_loop1 { start := 0#usize, «end» := geo.m } lists
        column1 e
    let degrees_ok2 : Bool ←
      if degrees_ok1
      then
        do
        let s2 := alloc.vec.Vec.deref column2
        let i2 ← level + geo.h
        let i3 ← i2 - 1#usize
        pack.Geometry.fits
          {
            m,
            h,
            k := i,
            d := i1,
            to_lanes := v,
            to_points := v1,
            seeded := v2,
            fill := v3,
            solved := v4,
            cover := v5,
            extract := v6
          } s2 i3
      else ok false
    let lanes_ok1 ←
      levels.test_loop0_loop2 { start := 0#usize, «end» := level } to_levels
        column2 lanes_ok at_zero
    ok (cont (iter1, column2, degrees_ok2, lanes_ok1))

/-- [gyre_helped::levels::test]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.test_loop0
  (geo : pack.Geometry) (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (h : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (lists : Slice (alloc.vec.Vec Std.U32)) (level : Std.Usize)
  (to_levels : Slice (alloc.vec.Vec Std.U32)) (column : alloc.vec.Vec Std.U32)
  (degrees_ok : Bool) (lanes_ok : Bool) :
  Result (Bool × Bool)
  := do
  loop
    (fun (iter1, column1, degrees_ok1, lanes_ok1) => levels.test_loop0.body geo
      m h i i1 v v1 v2 v3 v4 v5 v6 lists level to_levels iter1 column1
      degrees_ok1 lanes_ok1)
    (iter, column, degrees_ok, lanes_ok)

/-- [gyre_helped::levels::test]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.test
  (geo : pack.Geometry) (lists : Slice (alloc.vec.Vec Std.U32))
  (level : Std.Usize) (to_levels : Slice (alloc.vec.Vec Std.U32)) :
  Result (core.result.Result Unit levels.Refusal)
  := do
  let column ← alloc.vec.from_elem core.clone.CloneU32 0#u32 geo.m
  let (degrees_ok, lanes_ok) ←
    levels.test_loop0 geo { start := 0#usize, «end» := levels.BLIND } 
      geo.m geo.h geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill
      geo.solved geo.cover geo.extract lists level to_levels column true true
  if degrees_ok
  then
    if lanes_ok
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err levels.Refusal.Lane)
  else ok (core.result.Result.Err levels.Refusal.Degree)

/-- [gyre_helped::levels::blind_of]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.blind_of_loop.body
  (points : Slice Std.U32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : Array Std.U32 16#usize)
  (l : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize) × (Array Std.U32 16#usize)) ((Array Std.U32 16#usize) × (Array
    Std.U32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, l))
  | some e =>
    let i ← «from» + e
    let i1 ← 2#usize * i
    let i2 ← Slice.index_usize points i1
    let a ← Array.update s e i2
    let i3 ← «from» + e
    let i4 ← 2#usize * i3
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize points i5
    let a1 ← Array.update l e i6
    ok (cont (iter1, a, a1))

/-- [gyre_helped::levels::blind_of]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.blind_of_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  («from» : Std.Usize) (s : Array Std.U32 16#usize)
  (l : Array Std.U32 16#usize) :
  Result ((Array Std.U32 16#usize) × (Array Std.U32 16#usize))
  := do
  loop
    (fun (iter1, s1, l1) => levels.blind_of_loop.body points «from» iter1 s1
      l1)
    (iter, s, l)

/-- [gyre_helped::levels::blind_of]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.blind_of
  (points : Slice Std.U32) («from» : Std.Usize) :
  Result ((extension.Ext 16#usize) × (extension.Ext 16#usize))
  := do
  let s := Array.repeat 16#usize 0#u32
  let l := Array.repeat 16#usize 0#u32
  let (s1, l1) ←
    levels.blind_of_loop { start := 0#usize, «end» := levels.BLIND } points
      «from» s l
  ok (s1, l1)

/-- [gyre_helped::levels::combination]: loop body 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.combination_loop0_loop0.body
  (gamma : extension.Ext 16#usize) (points : Slice (alloc.vec.Vec Std.U32))
  (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (share : extension.Ext 16#usize) (level : extension.Ext 16#usize)
  (power : extension.Ext 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    16#usize) × (extension.Ext 16#usize) × (extension.Ext 16#usize))
    ((extension.Ext 16#usize) × (extension.Ext 16#usize) × (extension.Ext
    16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, level, power))
  | some c =>
    let v ← Slice.index_usize points d
    let i ← 2#usize * c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let e ← extension.Ext.scale power i1
    let share1 ← extension.Ext.plus share e
    let v1 ← Slice.index_usize points d
    let i2 ← 2#usize * c
    let i3 ← i2 + 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i3
    let e1 ← extension.Ext.scale power i4
    let level1 ← extension.Ext.plus level e1
    let power1 ← extension.Ext.times power gamma
    ok (cont (iter1, share1, level1, power1))

/-- [gyre_helped::levels::combination]: loop 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.combination_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (gamma : extension.Ext 16#usize)
  (points : Slice (alloc.vec.Vec Std.U32)) (share : extension.Ext 16#usize)
  (level : extension.Ext 16#usize) (power : extension.Ext 16#usize)
  (d : Std.Usize) :
  Result ((extension.Ext 16#usize) × (extension.Ext 16#usize) × (extension.Ext
    16#usize))
  := do
  loop
    (fun (iter1, share1, level1, power1) => levels.combination_loop0_loop0.body
      gamma points d iter1 share1 level1 power1)
    (iter, share, level, power)

/-- [gyre_helped::levels::combination]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.combination_loop0.body
  (gamma : extension.Ext 16#usize) (points : Slice (alloc.vec.Vec Std.U32))
  (keyed : Slice Std.Usize) (blinds : Slice Bool)
  (iter : core.ops.range.Range Std.Usize) (share : extension.Ext 16#usize)
  (level : extension.Ext 16#usize) (power : extension.Ext 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    16#usize) × (extension.Ext 16#usize) × (extension.Ext 16#usize))
    ((extension.Ext 16#usize) × (extension.Ext 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, level))
  | some d =>
    let i ← Slice.index_usize keyed d
    let (share1, level1, power1) ←
      levels.combination_loop0_loop0 { start := 0#usize, «end» := i } gamma
        points share level power d
    let b ← Slice.index_usize blinds d
    if b
    then
      let v ← Slice.index_usize points d
      let s := alloc.vec.Vec.deref v
      let i1 ← Slice.index_usize keyed d
      let (s1, l) ← levels.blind_of s i1
      let share2 ← extension.Ext.plus share1 s1
      let level2 ← extension.Ext.plus level1 l
      ok (cont (iter1, share2, level2, power1))
    else ok (cont (iter1, share1, level1, power1))

/-- [gyre_helped::levels::combination]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.combination_loop0
  (iter : core.ops.range.Range Std.Usize) (gamma : extension.Ext 16#usize)
  (points : Slice (alloc.vec.Vec Std.U32)) (keyed : Slice Std.Usize)
  (blinds : Slice Bool) (share : extension.Ext 16#usize)
  (level : extension.Ext 16#usize) (power : extension.Ext 16#usize) :
  Result ((extension.Ext 16#usize) × (extension.Ext 16#usize))
  := do
  loop
    (fun (iter1, share1, level1, power1) => levels.combination_loop0.body gamma
      points keyed blinds iter1 share1 level1 power1)
    (iter, share, level, power)

/-- [gyre_helped::levels::combination]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.combination
  (gamma : extension.Ext 16#usize) (points : Slice (alloc.vec.Vec Std.U32))
  (keyed : Slice Std.Usize) (blinds : Slice Bool) :
  Result ((extension.Ext 16#usize) × (extension.Ext 16#usize))
  := do
  let i := Slice.len points
  levels.combination_loop0 { start := 0#usize, «end» := i } gamma points keyed
    blinds (extension.Ext.ZERO 16#usize) (extension.Ext.ZERO 16#usize) gamma

/-- [gyre_helped::levels::from_streams]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.from_streams_loop.body
  (iter : core.ops.range.Range Std.Usize) (share : hash.Stream)
  (level : hash.Stream) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    hash.Stream × (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (i, share1) ← hash.uniform share
    let out1 ← alloc.vec.Vec.push out i
    let (i1, level1) ← hash.uniform level
    let out2 ← alloc.vec.Vec.push out1 i1
    ok (cont (iter1, share1, level1, out2))

/-- [gyre_helped::levels::from_streams]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.from_streams_loop
  (iter : core.ops.range.Range Std.Usize) (share : hash.Stream)
  (level : hash.Stream) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, share1, level1, out1) => levels.from_streams_loop.body iter1
      share1 level1 out1)
    (iter, share, level, out)

/-- [gyre_helped::levels::from_streams]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.from_streams
  (key1 : Array Std.U8 32#usize) (run : Array Std.U8 64#usize)
  (p : (Std.Usize × Std.Usize)) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let (dealer, receiver) := p
  let share ← levels.stream key1 run levels.Use.Share dealer receiver
  let level ← levels.stream key1 run levels.Use.Level dealer receiver
  let i ← 2#usize * n
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  levels.from_streams_loop { start := 0#usize, «end» := n } share level out

/-- [gyre_helped::levels::at_row]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.at_row_loop.body
  (row : Slice Std.U32) (seeds : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let i ← 1#usize + t
    let i1 ← Slice.index_usize row i
    let i2 ← Slice.index_usize seeds t
    let i3 ← mldsa.ring.mul i1 i2
    let sum1 ← mldsa.ring.add sum i3
    ok (cont (iter1, sum1))

/-- [gyre_helped::levels::at_row]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.at_row_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (seeds : Slice Std.U32) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => levels.at_row_loop.body row seeds iter1 sum1)
    (iter, sum)

/-- [gyre_helped::levels::at_row]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.at_row
  (row : Slice Std.U32) (v : Std.U32) (seeds : Slice Std.U32) :
  Result Std.U32
  := do
  let i ← Slice.index_usize row 0#usize
  let sum ← mldsa.ring.mul i v
  let i1 := Slice.len seeds
  levels.at_row_loop { start := 0#usize, «end» := i1 } row seeds sum

/-- [gyre_helped::levels::deal]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.deal_loop0.body
  (v : alloc.vec.Vec Std.Usize) (keys : Slice (Array Std.U8 32#usize))
  (run : Array Std.U8 64#usize) (dealer : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (shares : alloc.vec.Vec hash.Stream)
  (levels1 : alloc.vec.Vec hash.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hash.Stream) × (alloc.vec.Vec hash.Stream)) ((alloc.vec.Vec hash.Stream) ×
    (alloc.vec.Vec hash.Stream)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shares, levels1))
  | some t =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v t
    let a1 ← Slice.index_usize keys a
    let s ← levels.stream a1 run levels.Use.Share dealer a
    let shares1 ← alloc.vec.Vec.push shares s
    let a2 ← Slice.index_usize keys a
    let s1 ← levels.stream a2 run levels.Use.Level dealer a
    let levels2 ← alloc.vec.Vec.push levels1 s1
    ok (cont (iter1, shares1, levels2))

/-- [gyre_helped::levels::deal]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (keys : Slice (Array Std.U8 32#usize)) (run : Array Std.U8 64#usize)
  (dealer : Std.Usize) (shares : alloc.vec.Vec hash.Stream)
  (levels1 : alloc.vec.Vec hash.Stream) :
  Result ((alloc.vec.Vec hash.Stream) × (alloc.vec.Vec hash.Stream))
  := do
  loop
    (fun (iter1, shares1, levels2) => levels.deal_loop0.body v keys run dealer
      iter1 shares1 levels2)
    (iter, shares, levels1)

/-- [gyre_helped::levels::deal]: loop body 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.deal_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some b =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v b
    let b1 ← alloc.vec.Vec.is_empty Global v1
    if b1
    then
      let v2 := alloc.vec.Vec.with_capacity Std.U32 0#usize
      let points1 ← alloc.vec.Vec.push points v2
      ok (cont (iter1, points1))
    else
      let i := Slice.len values
      let i1 ← 2#usize * i
      let v2 := alloc.vec.Vec.with_capacity Std.U32 i1
      let points1 ← alloc.vec.Vec.push points v2
      ok (cont (iter1, points1))

/-- [gyre_helped::levels::deal]: loop 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.deal_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (values : Slice Std.U32)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, points1) => levels.deal_loop1.body v values iter1 points1)
    (iter, points)

/-- [gyre_helped::levels::deal]: loop body 3:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.deal_loop2_loop0.body
  (iter : core.ops.range.Range Std.Usize) (shares : alloc.vec.Vec hash.Stream)
  (levels1 : alloc.vec.Vec hash.Stream) (s : alloc.vec.Vec Std.U32)
  (l : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hash.Stream) × (alloc.vec.Vec hash.Stream) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec hash.Stream) × (alloc.vec.Vec
    hash.Stream) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shares, levels1, s, l))
  | some t =>
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        hash.Stream) shares t
    let (i, s2) ← hash.uniform s1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) s
        t
    let (s3, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        hash.Stream) levels1 t
    let (i1, s4) ← hash.uniform s3
    let (_, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) l
        t
    let l1 := index_mut_back3 i1
    let levels2 := index_mut_back2 s4
    let s5 := index_mut_back1 i
    let shares1 := index_mut_back s2
    ok (cont (iter1, shares1, levels2, s5, l1))

/-- [gyre_helped::levels::deal]: loop 3:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.deal_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (shares : alloc.vec.Vec hash.Stream)
  (levels1 : alloc.vec.Vec hash.Stream) (s : alloc.vec.Vec Std.U32)
  (l : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec hash.Stream) × (alloc.vec.Vec hash.Stream) ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, shares1, levels2, s1, l1) => levels.deal_loop2_loop0.body
      iter1 shares1 levels2 s1 l1)
    (iter, shares, levels1, s, l)

/-- [gyre_helped::levels::deal]: loop body 4:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.deal_loop2_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (values : Slice Std.U32)
  (s : alloc.vec.Vec Std.U32) (l : alloc.vec.Vec Std.U32) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some b =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v b
    let b1 ← alloc.vec.Vec.is_empty Global v2
    if b1
    then ok (cont (iter1, points))
    else
      let (v3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) points b
      let v4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v b
      let s1 := alloc.vec.Vec.deref v4
      let i ← Slice.index_usize values c
      let s2 := alloc.vec.Vec.deref s
      let i1 ← levels.at_row s1 i s2
      let v5 ← alloc.vec.Vec.push v3 i1
      let points1 := index_mut_back v5
      let (v6, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) points1 b
      let v7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v1 b
      let s3 := alloc.vec.Vec.deref v7
      let i2 ← Slice.index_usize values c
      let s4 := alloc.vec.Vec.deref l
      let i3 ← levels.at_row s3 i2 s4
      let v8 ← alloc.vec.Vec.push v6 i3
      let points2 := index_mut_back1 v8
      ok (cont (iter1, points2))

/-- [gyre_helped::levels::deal]: loop 4:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.deal_loop2_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (values : Slice Std.U32)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (s : alloc.vec.Vec Std.U32)
  (l : alloc.vec.Vec Std.U32) (c : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, points1) => levels.deal_loop2_loop1.body v v1 values s l c
      iter1 points1)
    (iter, points)

/-- [gyre_helped::levels::deal]: loop body 2:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.deal_loop2.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (values : Slice Std.U32)
  (m : Std.Usize) (h : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (shares : alloc.vec.Vec hash.Stream) (levels1 : alloc.vec.Vec hash.Stream)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (s : alloc.vec.Vec Std.U32)
  (l : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hash.Stream) × (alloc.vec.Vec hash.Stream) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (points, s, l))
  | some c =>
    let (shares1, levels2, s1, l1) ←
      levels.deal_loop2_loop0 { start := 0#usize, «end» := h } shares levels1 s
        l
    let points1 ←
      levels.deal_loop2_loop1 { start := 0#usize, «end» := m } v v1 values
        points s1 l1 c
    ok (cont (iter1, shares1, levels2, points1, s1, l1))

/-- [gyre_helped::levels::deal]: loop 2:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.deal_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (values : Slice Std.U32)
  (m : Std.Usize) (h : Std.Usize) (shares : alloc.vec.Vec hash.Stream)
  (levels1 : alloc.vec.Vec hash.Stream)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (s : alloc.vec.Vec Std.U32)
  (l : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, shares1, levels2, points1, s1, l1) => levels.deal_loop2.body v
      v1 values m h iter1 shares1 levels2 points1 s1 l1)
    (iter, shares, levels1, points, s, l)

/-- [gyre_helped::levels::deal]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.deal
  (form : levels.Form) (keys : Slice (Array Std.U8 32#usize))
  (run : Array Std.U8 64#usize) (dealer : Std.Usize) (values : Slice Std.U32) :
  Result levels.Dealt
  := do
  let m := alloc.vec.Vec.len form.share
  let h := alloc.vec.Vec.len form.seeds
  let shares := alloc.vec.Vec.with_capacity hash.Stream h
  let levels1 := alloc.vec.Vec.with_capacity hash.Stream h
  let (shares1, levels2) ←
    levels.deal_loop0 { start := 0#usize, «end» := h } form.seeds keys run
      dealer shares levels1
  let points := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) m
  let points1 ←
    levels.deal_loop1 { start := 0#usize, «end» := m } form.share values points
  let s ← alloc.vec.from_elem core.clone.CloneU32 0#u32 h
  let l ← alloc.vec.from_elem core.clone.CloneU32 0#u32 h
  let i := Slice.len values
  let (points2, s1, l1) ←
    levels.deal_loop2 { start := 0#usize, «end» := i } form.share form.level
      values m h shares1 levels2 points1 s l
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) l1
  ok { points := points2 }

/-- [gyre_helped::levels::{impl core::ops::drop::Drop for gyre_helped::levels::Dealt}::drop]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.Dealt.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [gyre_helped::levels::{impl core::ops::drop::Drop for gyre_helped::levels::Dealt}::drop]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.Dealt.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v1) => levels.Dealt.Insts.CoreOpsDropDrop.drop_loop.body iter1
      v1)
    (iter, v)

/-- [gyre_helped::levels::{impl core::ops::drop::Drop for gyre_helped::levels::Dealt}::drop]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.Dealt.Insts.CoreOpsDropDrop.drop
  (self : levels.Dealt) : Result levels.Dealt := do
  let i := alloc.vec.Vec.len self.points
  let v ←
    levels.Dealt.Insts.CoreOpsDropDrop.drop_loop
      { start := 0#usize, «end» := i } self.points
  ok { points := v }

/-- [gyre_helped::levels::level_row]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.level_row_loop0.body
  (row : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (first : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some s =>
    let i ← Slice.index_usize row s
    let first1 ← mldsa.ring.add first i
    ok (cont (iter1, first1))

/-- [gyre_helped::levels::level_row]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.level_row_loop0
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (first : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, first1) => levels.level_row_loop0.body row iter1 first1)
    (iter, first)

/-- [gyre_helped::levels::level_row]: loop body 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.level_row_loop1.body
  (row : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Slice.index_usize row t
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [gyre_helped::levels::level_row]: loop 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.level_row_loop1
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => levels.level_row_loop1.body row iter1 out1)
    (iter, out)

/-- [gyre_helped::levels::level_row]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.level_row
  (row : Slice Std.U32) (level : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len row
  let i1 ← i - level
  let i2 ← i1 + 1#usize
  let out := alloc.vec.Vec.with_capacity Std.U32 i2
  let first ←
    levels.level_row_loop0 { start := 0#usize, «end» := level } row 0#u32
  let out1 ← alloc.vec.Vec.push out first
  let i3 := Slice.len row
  levels.level_row_loop1 { start := level, «end» := i3 } row out1

/-- [gyre_helped::levels::{gyre_helped::levels::Form}::new]: loop body 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.Form.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (level_nodes : alloc.vec.Vec Std.U32)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done level_nodes)
  | some s =>
    let i ← pack.lane s
    let level_nodes1 ← alloc.vec.Vec.push level_nodes i
    ok (cont (iter1, level_nodes1))

/-- [gyre_helped::levels::{gyre_helped::levels::Form}::new]: loop 0:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.Form.new_loop0
  (iter : core.ops.range.Range Std.Usize) (level_nodes : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, level_nodes1) => levels.Form.new_loop0.body iter1
      level_nodes1)
    (iter, level_nodes)

/-- [gyre_helped::levels::{gyre_helped::levels::Form}::new]: loop body 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.Form.new_loop1.body
  (seeds : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (share_nodes : alloc.vec.Vec Std.U32) (level_nodes : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share_nodes, level_nodes))
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        seeds t
    let i1 ← pack.point i
    let share_nodes1 ← alloc.vec.Vec.push share_nodes i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        seeds t
    let i3 ← pack.point i2
    let level_nodes1 ← alloc.vec.Vec.push level_nodes i3
    ok (cont (iter1, share_nodes1, level_nodes1))

/-- [gyre_helped::levels::{gyre_helped::levels::Form}::new]: loop 1:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.Form.new_loop1
  (iter : core.ops.range.Range Std.Usize) (seeds : alloc.vec.Vec Std.Usize)
  (share_nodes : alloc.vec.Vec Std.U32) (level_nodes : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, share_nodes1, level_nodes1) => levels.Form.new_loop1.body
      seeds iter1 share_nodes1 level_nodes1)
    (iter, share_nodes, level_nodes)

/-- [gyre_helped::levels::{gyre_helped::levels::Form}::new]: loop body 2:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.levels.Form.new_loop2.body
  (level : Std.Usize) (seeds : alloc.vec.Vec Std.Usize)
  (share_nodes : alloc.vec.Vec Std.U32) (level_nodes : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (share : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (levels1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, levels1))
  | some b =>
    let s := alloc.vec.Vec.deref seeds
    let b1 ← levels.is_seeded s b
    if b1
    then
      let share1 ← alloc.vec.Vec.push share (alloc.vec.Vec.new Std.U32)
      let levels2 ← alloc.vec.Vec.push levels1 (alloc.vec.Vec.new Std.U32)
      ok (cont (iter1, share1, levels2))
    else
      let s1 := alloc.vec.Vec.deref share_nodes
      let i ← pack.point b
      let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
      let v ← pack.weights s1 s2
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v 0#usize
      let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v1
      let share1 ← alloc.vec.Vec.push share v2
      let s3 := alloc.vec.Vec.deref level_nodes
      let i1 ← pack.point b
      let s4 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
      let v3 ← pack.weights s3 s4
      let v4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v3 0#usize
      let s5 := alloc.vec.Vec.deref v4
      let v5 ← levels.level_row s5 level
      let levels2 ← alloc.vec.Vec.push levels1 v5
      ok (cont (iter1, share1, levels2))

/-- [gyre_helped::levels::{gyre_helped::levels::Form}::new]: loop 2:
    Source: 'gyre-helped/src/levels.rs' -/
@[rust_loop]
def _root_.gyre_helped.levels.Form.new_loop2
  (iter : core.ops.range.Range Std.Usize) (level : Std.Usize)
  (seeds : alloc.vec.Vec Std.Usize) (share_nodes : alloc.vec.Vec Std.U32)
  (level_nodes : alloc.vec.Vec Std.U32)
  (share : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (levels1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, share1, levels2) => levels.Form.new_loop2.body level seeds
      share_nodes level_nodes iter1 share1 levels2)
    (iter, share, levels1)

/-- [gyre_helped::levels::{gyre_helped::levels::Form}::new]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.Form.new
  (m : Std.Usize) (level : Std.Usize) (seeds : alloc.vec.Vec Std.Usize) :
  Result levels.Form
  := do
  let h := alloc.vec.Vec.len seeds
  let i ← h + 1#usize
  let share_nodes := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← level + h
  let level_nodes := alloc.vec.Vec.with_capacity Std.U32 i1
  let share_nodes1 ← alloc.vec.Vec.push share_nodes 0#u32
  let level_nodes1 ←
    levels.Form.new_loop0 { start := 0#usize, «end» := level } level_nodes
  let (share_nodes2, level_nodes2) ←
    levels.Form.new_loop1 { start := 0#usize, «end» := h } seeds share_nodes1
      level_nodes1
  let share := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) m
  let levels1 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) m
  let (share1, levels2) ←
    levels.Form.new_loop2 { start := 0#usize, «end» := m } level seeds
      share_nodes2 level_nodes2 share levels1
  ok { seeds, share := share1, level := levels2 }

/-- [gyre_helped::levels::{impl core::clone::Clone for gyre_helped::levels::Use}::clone]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.Use.Insts.CoreCloneClone.clone
  (self : levels.Use) : Result levels.Use := do
  ok self

/-- Trait implementation: [gyre_helped::levels::{impl core::clone::Clone for gyre_helped::levels::Use}]
    Source: 'gyre-helped/src/levels.rs' -/
@[reducible]
def _root_.gyre_helped.levels.Use.Insts.CoreCloneClone : core.clone.Clone levels.Use := {
  clone := levels.Use.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::levels::{impl core::marker::Copy for gyre_helped::levels::Use}]
    Source: 'gyre-helped/src/levels.rs' -/
@[reducible]
def _root_.gyre_helped.levels.Use.Insts.CoreMarkerCopy : core.marker.Copy levels.Use := {
  cloneInst := levels.Use.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre_helped::levels::{impl core::ops::drop::Drop for gyre_helped::levels::Dealt}]
    Source: 'gyre-helped/src/levels.rs' -/
@[reducible]
def _root_.gyre_helped.levels.Dealt.Insts.CoreOpsDropDrop : core.ops.drop.Drop levels.Dealt := {
  drop := levels.Dealt.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::levels::{impl core::clone::Clone for gyre_helped::levels::Refusal}::clone]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.Refusal.Insts.CoreCloneClone.clone
  (self : levels.Refusal) : Result levels.Refusal := do
  ok self

/-- Trait implementation: [gyre_helped::levels::{impl core::clone::Clone for gyre_helped::levels::Refusal}]
    Source: 'gyre-helped/src/levels.rs' -/
@[reducible]
def _root_.gyre_helped.levels.Refusal.Insts.CoreCloneClone : core.clone.Clone levels.Refusal := {
  clone := levels.Refusal.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::levels::{impl core::marker::Copy for gyre_helped::levels::Refusal}]
    Source: 'gyre-helped/src/levels.rs' -/
@[reducible]
def _root_.gyre_helped.levels.Refusal.Insts.CoreMarkerCopy : core.marker.Copy levels.Refusal := {
  cloneInst := levels.Refusal.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre_helped::levels::{impl core::marker::StructuralPartialEq for gyre_helped::levels::Refusal}]
    Source: 'gyre-helped/src/levels.rs' -/
@[reducible]
def _root_.gyre_helped.levels.Refusal.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq levels.Refusal := {
}

/-- [gyre_helped::levels::{impl core::cmp::PartialEq<gyre_helped::levels::Refusal> for gyre_helped::levels::Refusal}::eq]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.Refusal.Insts.CoreCmpPartialEqRefusal.eq
  (self : levels.Refusal) (other : levels.Refusal) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [gyre_helped::levels::{impl core::cmp::PartialEq<gyre_helped::levels::Refusal> for gyre_helped::levels::Refusal}]
    Source: 'gyre-helped/src/levels.rs' -/
@[reducible]
impl_def levels.Refusal.Insts.CoreCmpPartialEqRefusal : core.cmp.PartialEq
  levels.Refusal levels.Refusal := {
  eq := levels.Refusal.Insts.CoreCmpPartialEqRefusal.eq
  ne := core.cmp.PartialEq.ne.trait_default
    levels.Refusal.Insts.CoreCmpPartialEqRefusal
}

/-- [gyre_helped::levels::{impl core::cmp::Eq for gyre_helped::levels::Refusal}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.Refusal.Insts.CoreCmpEq.assert_fields_are_eq
  (self : levels.Refusal) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::levels::{impl core::cmp::Eq for gyre_helped::levels::Refusal}]
    Source: 'gyre-helped/src/levels.rs' -/
@[reducible]
def _root_.gyre_helped.levels.Refusal.Insts.CoreCmpEq : core.cmp.Eq levels.Refusal := {
  partialEqInst := levels.Refusal.Insts.CoreCmpPartialEqRefusal
  assert_fields_are_eq := levels.Refusal.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::levels::{impl core::fmt::Debug for gyre_helped::levels::Refusal}::fmt]:
    Source: 'gyre-helped/src/levels.rs' -/
def _root_.gyre_helped.levels.Refusal.Insts.CoreFmtDebug.fmt
  (self : levels.Refusal) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | levels.Refusal.Degree => core.fmt.Formatter.write_str f (Rust.toStr "Degree")
  | levels.Refusal.Lane => core.fmt.Formatter.write_str f (Rust.toStr "Lane")

/-- Trait implementation: [gyre_helped::levels::{impl core::fmt::Debug for gyre_helped::levels::Refusal}]
    Source: 'gyre-helped/src/levels.rs' -/
@[reducible]
def _root_.gyre_helped.levels.Refusal.Insts.CoreFmtDebug : core.fmt.Debug levels.Refusal := {
  fmt := levels.Refusal.Insts.CoreFmtDebug.fmt
}

end gyre_helped
