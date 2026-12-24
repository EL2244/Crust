-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngine.Types
import Rust.LargeEngine.Ext
import Rust.LargeEngine.Funs.Base
import Rust.LargeEngine.Funs.Points
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : Ext]

/-- [large_engine::huge::big]: loop body 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.big_loop.body
  (a : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize a c
    let i1 ← lift (UScalar.hcast .I64 i)
    let i2 ← lift (IScalar.hcast .U128 i1)
    let a1 ← Array.update out c i2
    ok (cont (iter1, a1))

/-- [large_engine::huge::big]: loop 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.big_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (out : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, out1) => huge.big_loop.body a iter1 out1)
    (iter, out)

/-- [large_engine::huge::big]:
    Source: 'large-engine/src/huge.rs' -/
def _root_.large_engine.huge.big
  (a : Array Std.U64 8#usize) : Result (Array Std.U128 8#usize) := do
  let out := Array.repeat 8#usize 0#u128
  huge.big_loop { start := 0#usize, «end» := 8#usize } a out

/-- [large_engine::huge::double]:
    Source: 'large-engine/src/huge.rs' -/
def _root_.large_engine.huge.double
  (a : Array Std.U128 8#usize) : Result (Array Std.U128 8#usize) := do
  let i ← Array.index_usize a 7#usize
  let top ← lift (core.num.U128.wrapping_sub 0#u128 i)
  let i1 ← Array.index_usize a 0#usize
  let i2 ← lift (core.num.U128.wrapping_add i1 top)
  let i3 ← Array.index_usize a 1#usize
  let i4 ← Array.index_usize a 2#usize
  let i5 ← lift (core.num.U128.wrapping_add i4 top)
  let i6 ← Array.index_usize a 3#usize
  let i7 ← lift (core.num.U128.wrapping_add i6 top)
  let i8 ← Array.index_usize a 4#usize
  let i9 ← Array.index_usize a 5#usize
  let i10 ← Array.index_usize a 6#usize
  ok (Array.make 8#usize [ top, i2, i3, i5, i7, i8, i9, i10 ])

/-- [large_engine::huge::sub]: loop body 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.sub_loop.body
  (a : Array Std.U128 8#usize) (b : Array Std.U128 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize a c
    let i1 ← Array.index_usize b c
    let i2 ← lift (core.num.U128.wrapping_sub i i1)
    let a1 ← Array.update out c i2
    ok (cont (iter1, a1))

/-- [large_engine::huge::sub]: loop 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.sub_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U128 8#usize)
  (b : Array Std.U128 8#usize) (out : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, out1) => huge.sub_loop.body a b iter1 out1)
    (iter, out)

/-- [large_engine::huge::sub]:
    Source: 'large-engine/src/huge.rs' -/
def _root_.large_engine.huge.sub
  (a : Array Std.U128 8#usize) (b : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u128
  huge.sub_loop { start := 0#usize, «end» := 8#usize } a b out

/-- [large_engine::huge::mul]: loop body 1:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.mul_loop0_loop0.body
  (b : Array Std.U128 8#usize) (shifted : Array Std.U128 8#usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let i ← Array.index_usize out d
    let i1 ← Array.index_usize shifted d
    let i2 ← Array.index_usize b c
    let i3 ← lift (core.num.U128.wrapping_mul i1 i2)
    let i4 ← lift (core.num.U128.wrapping_add i i3)
    let a ← Array.update out d i4
    ok (cont (iter1, a))

/-- [large_engine::huge::mul]: loop 1:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.mul_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U128 8#usize)
  (out : Array Std.U128 8#usize) (shifted : Array Std.U128 8#usize)
  (c : Std.Usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, out1) => huge.mul_loop0_loop0.body b shifted c iter1 out1)
    (iter, out)

/-- [large_engine::huge::mul]: loop body 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.mul_loop0.body
  (b : Array Std.U128 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U128 8#usize) (shifted : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize) × (Array Std.U128 8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      huge.mul_loop0_loop0 { start := 0#usize, «end» := 8#usize } b out shifted
        c
    let shifted1 ← huge.double shifted
    ok (cont (iter1, out1, shifted1))

/-- [large_engine::huge::mul]: loop 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.mul_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U128 8#usize)
  (out : Array Std.U128 8#usize) (shifted : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, out1, shifted1) => huge.mul_loop0.body b iter1 out1 shifted1)
    (iter, out, shifted)

/-- [large_engine::huge::mul]:
    Source: 'large-engine/src/huge.rs' -/
def _root_.large_engine.huge.mul
  (a : Array Std.U128 8#usize) (b : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u128
  huge.mul_loop0 { start := 0#usize, «end» := 8#usize } b out a

/-- [large_engine::huge::inverse]: loop body 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.inverse_loop.body
  (a : Array Std.U128 8#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some c =>
    let i ← Array.index_usize a c
    let i1 ← lift (UScalar.cast .U64 i)
    let a1 ← Array.update low c i1
    ok (cont (iter1, a1))

/-- [large_engine::huge::inverse]: loop 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.inverse_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U128 8#usize)
  (low : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, low1) => huge.inverse_loop.body a iter1 low1)
    (iter, low)

/-- [large_engine::huge::inverse]:
    Source: 'large-engine/src/huge.rs' -/
def _root_.large_engine.huge.inverse
  (a : Array Std.U128 8#usize) : Result (Array Std.U128 8#usize) := do
  let low := Array.repeat 8#usize 0#u64
  let low1 ← huge.inverse_loop { start := 0#usize, «end» := 8#usize } a low
  let a1 ← points.inverse base.Wide.Insts.Large_engineBaseBaseU64 low1
  let out ← huge.big a1
  let a2 ← points.constant 2#u64
  let a3 ← huge.big a2
  let a4 ← huge.mul a out
  let a5 ← huge.sub a3 a4
  huge.mul out a5

/-- [large_engine::huge::lagrange]: loop body 1:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.lagrange_loop0_loop0.body
  (nodes : Slice (Array Std.U64 8#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (product : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    8#usize)) (Array Std.U128 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some k =>
    if k != i
    then
      let a ← Slice.index_usize nodes i
      let a1 ← huge.big a
      let a2 ← Slice.index_usize nodes k
      let a3 ← huge.big a2
      let a4 ← huge.sub a1 a3
      let product1 ← huge.mul product a4
      ok (cont (iter1, product1))
    else ok (cont (iter1, product))

/-- [large_engine::huge::lagrange]: loop 1:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.lagrange_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U64 8#usize)) (i : Std.Usize)
  (product : Array Std.U128 8#usize) :
  Result (Array Std.U128 8#usize)
  := do
  loop
    (fun (iter1, product1) => huge.lagrange_loop0_loop0.body nodes i iter1
      product1)
    (iter, product)

/-- [large_engine::huge::lagrange]: loop body 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.lagrange_loop0.body
  (nodes : Slice (Array Std.U64 8#usize)) (n : Std.Usize)
  (one : Array Std.U128 8#usize) (iter : core.ops.range.Range Std.Usize)
  (below : alloc.vec.Vec (Array Std.U128 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U128 8#usize))) (alloc.vec.Vec (Array Std.U128 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some i =>
    let product ←
      huge.lagrange_loop0_loop0 { start := 0#usize, «end» := n } nodes i one
    let a ← huge.inverse product
    let below1 ← alloc.vec.Vec.push below a
    ok (cont (iter1, below1))

/-- [large_engine::huge::lagrange]: loop 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.lagrange_loop0
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U64 8#usize)) (n : Std.Usize)
  (one : Array Std.U128 8#usize)
  (below : alloc.vec.Vec (Array Std.U128 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U128 8#usize))
  := do
  loop
    (fun (iter1, below1) => huge.lagrange_loop0.body nodes n one iter1 below1)
    (iter, below)

/-- [large_engine::huge::lagrange]: loop body 3:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.lagrange_loop1_loop0.body
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) (n : Std.Usize) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (after : alloc.vec.Vec (Array Std.U128 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U128 8#usize))) (alloc.vec.Vec (Array Std.U128 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done after)
  | some k =>
    let i ← n - k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U128 8#usize)) after i
    let a1 ← Slice.index_usize «at» x
    let a2 ← huge.big a1
    let i1 ← n - 1#usize
    let i2 ← i1 - k
    let a3 ← Slice.index_usize nodes i2
    let a4 ← huge.big a3
    let a5 ← huge.sub a2 a4
    let a6 ← huge.mul a a5
    let i3 ← n - 1#usize
    let i4 ← i3 - k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U128 8#usize)) after i4
    let after1 := index_mut_back a6
    ok (cont (iter1, after1))

/-- [large_engine::huge::lagrange]: loop 3:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.lagrange_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) (n : Std.Usize)
  (after : alloc.vec.Vec (Array Std.U128 8#usize)) (x : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U128 8#usize))
  := do
  loop
    (fun (iter1, after1) => huge.lagrange_loop1_loop0.body nodes «at» n x iter1
      after1)
    (iter, after)

/-- [large_engine::huge::lagrange]: loop body 4:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.lagrange_loop1_loop1.body
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize))
  (below : alloc.vec.Vec (Array Std.U128 8#usize))
  (after : alloc.vec.Vec (Array Std.U128 8#usize)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U128 8#usize))
  (before : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U128 8#usize)) × (Array Std.U128 8#usize)) (alloc.vec.Vec (Array
    Std.U128 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U128 8#usize)) below i
    let i1 ← i + 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U128 8#usize)) after i1
    let a2 ← huge.mul before a1
    let a3 ← huge.mul a a2
    let out1 ← alloc.vec.Vec.push out a3
    let a4 ← Slice.index_usize «at» x
    let a5 ← huge.big a4
    let a6 ← Slice.index_usize nodes i
    let a7 ← huge.big a6
    let a8 ← huge.sub a5 a7
    let before1 ← huge.mul before a8
    ok (cont (iter1, out1, before1))

/-- [large_engine::huge::lagrange]: loop 4:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.lagrange_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize))
  (below : alloc.vec.Vec (Array Std.U128 8#usize))
  (out : alloc.vec.Vec (Array Std.U128 8#usize))
  (after : alloc.vec.Vec (Array Std.U128 8#usize)) (x : Std.Usize)
  (before : Array Std.U128 8#usize) :
  Result (alloc.vec.Vec (Array Std.U128 8#usize))
  := do
  loop
    (fun (iter1, out1, before1) => huge.lagrange_loop1_loop1.body nodes «at»
      below after x iter1 out1 before1)
    (iter, out, before)

/-- [large_engine::huge::lagrange]: loop body 2:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.lagrange_loop1.body
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) (n : Std.Usize)
  (one : Array Std.U128 8#usize)
  (below : alloc.vec.Vec (Array Std.U128 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U128 8#usize))
  (after : alloc.vec.Vec (Array Std.U128 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U128 8#usize)) × (alloc.vec.Vec (Array Std.U128 8#usize)))
    (alloc.vec.Vec (Array Std.U128 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let after1 ←
      huge.lagrange_loop1_loop0 { start := 0#usize, «end» := n } nodes «at» n
        after x
    let out1 ←
      huge.lagrange_loop1_loop1 { start := 0#usize, «end» := n } nodes «at»
        below out after1 x one
    ok (cont (iter1, out1, after1))

/-- [large_engine::huge::lagrange]: loop 2:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.lagrange_loop1
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) (n : Std.Usize)
  (one : Array Std.U128 8#usize)
  (below : alloc.vec.Vec (Array Std.U128 8#usize))
  (out : alloc.vec.Vec (Array Std.U128 8#usize))
  (after : alloc.vec.Vec (Array Std.U128 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U128 8#usize))
  := do
  loop
    (fun (iter1, out1, after1) => huge.lagrange_loop1.body nodes «at» n one
      below iter1 out1 after1)
    (iter, out, after)

/-- [large_engine::huge::lagrange]:
    Source: 'large-engine/src/huge.rs' -/
def _root_.large_engine.huge.lagrange
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U128 8#usize))
  := do
  let n := Slice.len nodes
  let a ← points.constant 1#u64
  let one ← huge.big a
  let below := alloc.vec.Vec.with_capacity (Array Std.U128 8#usize) n
  let i := Slice.len «at»
  let i1 ← n * i
  let out := alloc.vec.Vec.with_capacity (Array Std.U128 8#usize) i1
  let i2 ← n + 1#usize
  let after ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU128)
      one i2
  let below1 ←
    huge.lagrange_loop0 { start := 0#usize, «end» := n } nodes n one below
  let i3 := Slice.len «at»
  huge.lagrange_loop1 { start := 0#usize, «end» := i3 } nodes «at» n one below1
    out after

/-- [large_engine::huge::matrix]: loop body 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.matrix_loop.body
  («at» : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let i1 ← Slice.index_usize «at» i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← Slice.index_usize «at» i
    let i4 ← Slice.index_usize «at» i
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← lift (IScalar.hcast .U128 i5)
    let i7 ← lift (core.num.U128.wrapping_sub i3 i6)
    let i8 ← i7 >>> 64#i32
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i
    let i9 ← lift (UScalar.cast .U64 i8)
    let v2 := index_mut_back1 i9
    let v3 := index_mut_back i2
    ok (cont (iter1, v3, v2))

/-- [large_engine::huge::matrix]: loop 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.matrix_loop
  (iter : core.ops.range.Range Std.Usize) («at» : Slice Std.U128)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v2, v3) => huge.matrix_loop.body «at» iter1 v2 v3)
    (iter, v, v1)

/-- [large_engine::huge::matrix]:
    Source: 'large-engine/src/huge.rs' -/
def _root_.large_engine.huge.matrix
  («at» : Slice Std.U128) (cols : Std.Usize) : Result base.Matrix := do
  let i := Slice.len «at»
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize cols 1#usize
  let i2 ← i / i1
  let out ← base.Matrix.new i2 cols
  let i3 := Slice.len «at»
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let i4 := Slice.len «at»
  let (v1, v2) ←
    huge.matrix_loop { start := 0#usize, «end» := i4 } «at» out.at v
  ok { out with «at» := v1, high := v2 }

/-- [large_engine::huge::expand]: loop body 2:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.expand_loop0_loop0_loop0.body
  (cols : Std.Usize) (i : Std.Usize) (column : Array Std.U128 8#usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let i1 ← Array.index_usize column d
    let i2 ← i / cols
    let i3 ← i2 * 8#usize
    let i4 ← i3 + d
    let i5 ← i4 * cols
    let i6 ← i5 * 8#usize
    let i7 ← i % cols
    let i8 ← i7 * 8#usize
    let i9 ← i6 + i8
    let i10 ← i9 + c
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        out i10
    let out1 := index_mut_back i1
    ok (cont (iter1, out1))

/-- [large_engine::huge::expand]: loop 2:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.expand_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cols : Std.Usize)
  (out : alloc.vec.Vec Std.U128) (i : Std.Usize)
  (column : Array Std.U128 8#usize) (c : Std.Usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, out1) => huge.expand_loop0_loop0_loop0.body cols i column c
      iter1 out1)
    (iter, out)

/-- [large_engine::huge::expand]: loop body 1:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.expand_loop0_loop0.body
  (cols : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U128) (column : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128) × (Array Std.U128 8#usize)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      huge.expand_loop0_loop0_loop0 { start := 0#usize, «end» := 8#usize } cols
        out i column c
    let column1 ← huge.double column
    ok (cont (iter1, out1, column1))

/-- [large_engine::huge::expand]: loop 1:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.expand_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cols : Std.Usize)
  (out : alloc.vec.Vec Std.U128) (i : Std.Usize)
  (column : Array Std.U128 8#usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, out1, column1) => huge.expand_loop0_loop0.body cols i iter1
      out1 column1)
    (iter, out, column)

/-- [large_engine::huge::expand]: loop body 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.expand_loop0.body
  (elements : Slice (Array Std.U128 8#usize)) (cols : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let column ← Slice.index_usize elements i
    let out1 ←
      huge.expand_loop0_loop0 { start := 0#usize, «end» := 8#usize } cols out i
        column
    ok (cont (iter1, out1))

/-- [large_engine::huge::expand]: loop 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.expand_loop0
  (iter : core.ops.range.Range Std.Usize)
  (elements : Slice (Array Std.U128 8#usize)) (cols : Std.Usize)
  (out : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, out1) => huge.expand_loop0.body elements cols iter1 out1)
    (iter, out)

/-- [large_engine::huge::expand]:
    Source: 'large-engine/src/huge.rs' -/
def _root_.large_engine.huge.expand
  (elements : Slice (Array Std.U128 8#usize)) (cols : Std.Usize) :
  Result base.Matrix
  := do
  let i := Slice.len elements
  let i1 ← 64#usize * i
  let out ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i1
  let i2 := Slice.len elements
  let out1 ←
    huge.expand_loop0 { start := 0#usize, «end» := i2 } elements cols out
  let s := alloc.vec.Vec.deref out1
  let i3 ← 8#usize * cols
  huge.matrix s i3

/-- [large_engine::huge::invert]: loop body 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.invert_loop0.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i * n
    let i2 ← i1 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        out i2
    let out1 := index_mut_back 1#u128
    ok (cont (iter1, out1))

/-- [large_engine::huge::invert]: loop 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.invert_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (out : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, out1) => huge.invert_loop0.body n iter1 out1)
    (iter, out)

/-- [large_engine::huge::invert]: loop body 2:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.invert_loop1_loop0.body
  (n : Std.Usize) (a : alloc.vec.Vec Std.U128) (c : Std.Usize)
  (pivot : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← pivot + 1#usize
  if i < n
  then
    let i1 ← pivot * n
    let i2 ← i1 + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) a i2
    let i4 ← lift (i3 &&& 1#u128)
    if i4 = 0#u128
    then let pivot1 ← pivot + 1#usize
         ok (cont pivot1)
    else ok (done pivot)
  else ok (done pivot)

/-- [large_engine::huge::invert]: loop 2:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.invert_loop1_loop0
  (n : Std.Usize) (a : alloc.vec.Vec Std.U128) (c : Std.Usize)
  (pivot : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun pivot1 => huge.invert_loop1_loop0.body n a c pivot1)
    pivot

/-- [large_engine::huge::invert]: loop body 3:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.invert_loop1_loop1.body
  (n : Std.Usize) (a : alloc.vec.Vec Std.U128) (c : Std.Usize)
  (pivot : Std.Usize) (iter : core.ops.range.Range Std.Usize) («by» : Std.U128)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «by»)
  | some _ =>
    let i ← pivot * n
    let i1 ← i + c
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) a i1
    let i3 ← lift (core.num.U128.wrapping_mul i2 «by»)
    let i4 ← lift (core.num.U128.wrapping_sub 2#u128 i3)
    let by1 ← lift (core.num.U128.wrapping_mul «by» i4)
    ok (cont (iter1, by1))

/-- [large_engine::huge::invert]: loop 3:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.invert_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (a : alloc.vec.Vec Std.U128) (c : Std.Usize) (pivot : Std.Usize)
  («by» : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, by1) => huge.invert_loop1_loop1.body n a c pivot iter1 by1)
    (iter, «by»)

/-- [large_engine::huge::invert]: loop body 4:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.invert_loop1_loop2.body
  (n : Std.Usize) (c : Std.Usize) (pivot : Std.Usize) («by» : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U128)
  (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128) × (alloc.vec.Vec Std.U128)) ((alloc.vec.Vec Std.U128) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, out))
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
    let i ← c * n
    let i1 ← i + k
    let i2 ← pivot * n
    let i3 ← i2 + k
    let s1 ← core.slice.Slice.swap s i1 i3
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out)
    let i4 ← c * n
    let i5 ← i4 + k
    let i6 ← pivot * n
    let i7 ← i6 + k
    let s3 ← core.slice.Slice.swap s2 i5 i7
    let a1 := deref_mut_back s1
    let i8 ← c * n
    let i9 ← i8 + k
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) a1
        i9
    let i11 ← lift (core.num.U128.wrapping_mul i10 «by»)
    let out1 := deref_mut_back1 s3
    let i12 ← c * n
    let i13 ← i12 + k
    let i14 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) out1
        i13
    let i15 ← lift (core.num.U128.wrapping_mul i14 «by»)
    let i16 ← c * n
    let i17 ← i16 + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        a1 i17
    let i18 ← c * n
    let i19 ← i18 + k
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        out1 i19
    let out2 := index_mut_back1 i15
    let a2 := index_mut_back i11
    ok (cont (iter1, a2, out2))

/-- [large_engine::huge::invert]: loop 4:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.invert_loop1_loop2
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (a : alloc.vec.Vec Std.U128) (out : alloc.vec.Vec Std.U128) (c : Std.Usize)
  (pivot : Std.Usize) («by» : Std.U128) :
  Result ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, a1, out1) => huge.invert_loop1_loop2.body n c pivot «by» iter1
      a1 out1)
    (iter, a, out)

/-- [large_engine::huge::invert]: loop body 6:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.invert_loop1_loop3_loop0.body
  (n : Std.Usize) (c : Std.Usize) (r : Std.Usize) (factor : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U128)
  (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128) × (alloc.vec.Vec Std.U128)) ((alloc.vec.Vec Std.U128) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, out))
  | some k =>
    let i ← r * n
    let i1 ← i + k
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) a i1
    let i3 ← c * n
    let i4 ← i3 + k
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) a i4
    let i6 ← lift (core.num.U128.wrapping_mul factor i5)
    let i7 ← lift (core.num.U128.wrapping_sub i2 i6)
    let i8 ← r * n
    let i9 ← i8 + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        a i9
    let i10 ← r * n
    let i11 ← i10 + k
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) out
        i11
    let i13 ← c * n
    let i14 ← i13 + k
    let i15 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) out
        i14
    let i16 ← lift (core.num.U128.wrapping_mul factor i15)
    let i17 ← lift (core.num.U128.wrapping_sub i12 i16)
    let i18 ← r * n
    let i19 ← i18 + k
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        out i19
    let out1 := index_mut_back1 i17
    let a1 := index_mut_back i7
    ok (cont (iter1, a1, out1))

/-- [large_engine::huge::invert]: loop 6:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.invert_loop1_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (a : alloc.vec.Vec Std.U128) (out : alloc.vec.Vec Std.U128) (c : Std.Usize)
  (r : Std.Usize) (factor : Std.U128) :
  Result ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, a1, out1) => huge.invert_loop1_loop3_loop0.body n c r factor
      iter1 a1 out1)
    (iter, a, out)

/-- [large_engine::huge::invert]: loop body 5:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.invert_loop1_loop3.body
  (n : Std.Usize) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec Std.U128) (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128) × (alloc.vec.Vec Std.U128)) ((alloc.vec.Vec Std.U128) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, out))
  | some r =>
    let i ← r * n
    let i1 ← i + c
    let factor ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) a i1
    let (r1, i2) ←
      if r = c
      then ok (iter1, 0#usize)
      else
        do
        let i3 ← if factor = 0#u128
                 then ok 0#usize
                 else ok n
        ok (iter1, i3)
    let (a1, out1) ←
      huge.invert_loop1_loop3_loop0 { start := 0#usize, «end» := i2 } n a out c
        r factor
    ok (cont (r1, a1, out1))

/-- [large_engine::huge::invert]: loop 5:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.invert_loop1_loop3
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (a : alloc.vec.Vec Std.U128) (out : alloc.vec.Vec Std.U128) (c : Std.Usize) :
  Result ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, a1, out1) => huge.invert_loop1_loop3.body n c iter1 a1 out1)
    (iter, a, out)

/-- [large_engine::huge::invert]: loop body 1:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.invert_loop1.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec Std.U128) (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128) × (alloc.vec.Vec Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let pivot ← huge.invert_loop1_loop0 n a c c
    let i ← pivot * n
    let i1 ← i + c
    let «by» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) a i1
    let by1 ←
      huge.invert_loop1_loop1 { start := 0#usize, «end» := 6#usize } n a c
        pivot «by»
    let (a1, out1) ←
      huge.invert_loop1_loop2 { start := 0#usize, «end» := n } n a out c pivot
        by1
    let (a2, out2) ←
      huge.invert_loop1_loop3 { start := 0#usize, «end» := n } n a1 out1 c
    ok (cont (iter1, a2, out2))

/-- [large_engine::huge::invert]: loop 1:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.invert_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (a : alloc.vec.Vec Std.U128) (out : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, a1, out1) => huge.invert_loop1.body n iter1 a1 out1)
    (iter, a, out)

/-- [large_engine::huge::invert]:
    Source: 'large-engine/src/huge.rs' -/
def _root_.large_engine.huge.invert
  («at» : Slice Std.U128) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  let a ← alloc.slice.Slice.to_vec core.clone.CloneU128 «at»
  let i ← n * n
  let out ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i
  let out1 ← huge.invert_loop0 { start := 0#usize, «end» := n } n out
  huge.invert_loop1 { start := 0#usize, «end» := n } n a out1

/-- [large_engine::huge::duals]: loop body 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop_body]
def _root_.large_engine.huge.duals_loop.body
  (t : Array Std.U64 15#usize) (iter : core.ops.range.Range Std.Usize)
  («at» : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← i % 8#usize
    let i3 ← i1 + i2
    let i4 ← Array.index_usize t i3
    let i5 ← lift (UScalar.hcast .I64 i4)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        «at» i
    let i6 ← lift (IScalar.hcast .U128 i5)
    let at1 := index_mut_back i6
    ok (cont (iter1, at1))

/-- [large_engine::huge::duals]: loop 0:
    Source: 'large-engine/src/huge.rs' -/
@[rust_loop]
def _root_.large_engine.huge.duals_loop
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U64 15#usize)
  («at» : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, at1) => huge.duals_loop.body t iter1 at1)
    (iter, «at»)

/-- [large_engine::huge::duals]:
    Source: 'large-engine/src/huge.rs' -/
def _root_.large_engine.huge.duals : Result base.Matrix := do
  let t ← points.traces base.Wide.Insts.Large_engineBaseBaseU64
  let «at» ← alloc.vec.from_elem core.clone.CloneU128 0#u128 64#usize
  let at1 ← huge.duals_loop { start := 0#usize, «end» := 64#usize } t «at»
  let s := alloc.vec.Vec.deref at1
  let v ← huge.invert s 8#usize
  let s1 := alloc.vec.Vec.deref v
  huge.matrix s1 8#usize

/-- [large_engine::points::map]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.map
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) :
  Result base.Matrix
  := do
  let r ← baseBaseInst.RING
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Huge
  if b
  then
    let v ← huge.lagrange nodes «at»
    let s := alloc.vec.Vec.deref v
    let i := Slice.len nodes
    huge.expand s i
  else
    let v ← points.lagrange baseBaseInst nodes «at»
    let s := alloc.vec.Vec.deref v
    let i := Slice.len nodes
    points.expand baseBaseInst s i

end large_engine
