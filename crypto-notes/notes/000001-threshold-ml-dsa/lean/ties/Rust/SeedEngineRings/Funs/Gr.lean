-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRings.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::gr::ONE]
    Source: 'seed-engine/src/gr.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.gr.ONE : Array Std.U64 8#usize :=
  Array.make 8#usize [ 1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64 ]

/-- [seed_engine::gr::mask]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.mask (n : Std.Usize) : Result Std.U64 := do
  let i ← 1#u64 <<< n
  i - 1#u64

/-- [seed_engine::gr::lift]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.lift_loop.body
  (a : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← lift (UScalar.cast .U64 a)
    let i1 ← i >>> c
    let i2 ← lift (i1 &&& 1#u64)
    let a1 ← Array.update out c i2
    ok (cont (iter1, a1))

/-- [seed_engine::gr::lift]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.lift_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.U8)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => gr.lift_loop.body a iter1 out1)
    (iter, out)

/-- [seed_engine::gr::lift]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.lift (a : Std.U8) : Result (Array Std.U64 8#usize) := do
  let out := Array.repeat 8#usize 0#u64
  gr.lift_loop { start := 0#usize, «end» := 8#usize } a out

/-- [seed_engine::gr::sub]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.sub_loop.body
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize a c
    let i1 ← Array.index_usize b c
    let i2 ← lift (core.num.U64.wrapping_sub i i1)
    let a1 ← Array.update out c i2
    ok (cont (iter1, a1))

/-- [seed_engine::gr::sub]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.sub_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => gr.sub_loop.body a b iter1 out1)
    (iter, out)

/-- [seed_engine::gr::sub]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.sub
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  gr.sub_loop { start := 0#usize, «end» := 8#usize } a b out

/-- [seed_engine::gr::double]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.double_loop.body
  (i : Std.Usize) (i1 : Std.U8) (a : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let below ←
      if c > 0#usize
      then do
           let i2 ← c - 1#usize
           Array.index_usize a i2
      else ok 0#u64
    let i2 ← i - 1#usize
    let i3 ← Array.index_usize a i2
    let i4 ← lift (UScalar.cast .U64 i1)
    let i5 ← i4 >>> c
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← lift (core.num.U64.wrapping_mul i3 i6)
    let i8 ← lift (core.num.U64.wrapping_sub below i7)
    let a1 ← Array.update out c i8
    ok (cont (iter1, a1))

/-- [seed_engine::gr::double]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.double_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (a : Array Std.U64 8#usize) (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => gr.double_loop.body i i1 a iter1 out1)
    (iter, out)

/-- [seed_engine::gr::double]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.double
  (e : small.Small) (a : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  gr.double_loop { start := 0#usize, «end» := e.m } e.m e.low a out

/-- [seed_engine::gr::sub_low]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.sub_low_loop.body
  (i : Std.U8) (top : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (wide : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some c =>
    let i1 ← Slice.index_usize wide c
    let i2 ← lift (UScalar.cast .U64 i)
    let i3 ← i2 >>> c
    let i4 ← lift (i3 &&& 1#u64)
    let i5 ← lift (core.num.U64.wrapping_mul top i4)
    let i6 ← lift (core.num.U64.wrapping_sub i1 i5)
    let s ← Slice.update wide c i6
    ok (cont (iter1, s))

/-- [seed_engine::gr::sub_low]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.sub_low_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (wide : Slice Std.U64)
  (top : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, wide1) => gr.sub_low_loop.body i top iter1 wide1)
    (iter, wide)

/-- [seed_engine::gr::sub_low]:
    Source: 'seed-engine/src/gr.rs' -/
@[reducible]
def _root_.seed_engine.gr.sub_low
  (e : small.Small) (wide : Slice Std.U64) (top : Std.U64) :
  Result (Slice Std.U64)
  := do
  gr.sub_low_loop { start := 0#usize, «end» := e.m } e.low wide top

/-- [seed_engine::gr::mul]: loop body 1:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.mul_loop0_loop0.body
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U64 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    15#usize)) (Array Std.U64 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some d =>
    let i ← c + d
    let i1 ← Array.index_usize wide i
    let i2 ← Array.index_usize a c
    let i3 ← Array.index_usize b d
    let i4 ← lift (core.num.U64.wrapping_mul i2 i3)
    let i5 ← lift (core.num.U64.wrapping_add i1 i4)
    let i6 ← c + d
    let a1 ← Array.update wide i6 i5
    ok (cont (iter1, a1))

/-- [seed_engine::gr::mul]: loop 1:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.mul_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) (wide : Array Std.U64 15#usize) (c : Std.Usize) :
  Result (Array Std.U64 15#usize)
  := do
  loop
    (fun (iter1, wide1) => gr.mul_loop0_loop0.body a b c iter1 wide1)
    (iter, wide)

/-- [seed_engine::gr::mul]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.mul_loop0.body
  (i : Std.Usize) (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U64 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    15#usize)) (Array Std.U64 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some c =>
    let wide1 ← gr.mul_loop0_loop0 { start := 0#usize, «end» := i } a b wide c
    ok (cont (iter1, wide1))

/-- [seed_engine::gr::mul]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.mul_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize)
  (wide : Array Std.U64 15#usize) :
  Result (Array Std.U64 15#usize)
  := do
  loop
    (fun (iter1, wide1) => gr.mul_loop0.body i a b iter1 wide1)
    (iter, wide)

/-- [seed_engine::gr::mul]: loop body 2:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.mul_loop1.body
  (i : Std.Usize) (i1 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (wide : Array Std.U64 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    15#usize)) (Array Std.U64 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some k1 =>
    let i2 ← 2#usize * i
    let i3 ← i2 - 2#usize
    let i4 ← i3 - k1
    let top ← Array.index_usize wide i4
    let i5 ← i - 2#usize
    let i6 ← i5 - k1
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) wide
        { start := i6 }
    let s1 ← gr.sub_low { m := i, low := i1 } s top
    let wide1 := index_mut_back s1
    ok (cont (iter1, wide1))

/-- [seed_engine::gr::mul]: loop 2:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.mul_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (wide : Array Std.U64 15#usize) :
  Result (Array Std.U64 15#usize)
  := do
  loop
    (fun (iter1, wide1) => gr.mul_loop1.body i i1 iter1 wide1)
    (iter, wide)

/-- [seed_engine::gr::mul]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.mul
  (e : small.Small) (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let wide := Array.repeat 15#usize 0#u64
  let wide1 ← gr.mul_loop0 { start := 0#usize, «end» := e.m } e.m a b wide
  let i ← e.m - 1#usize
  let wide2 ← gr.mul_loop1 { start := 0#usize, «end» := i } e.m e.low wide1
  let out := Array.repeat 8#usize 0#u64
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) out
      { «end» := e.m }
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) wide2
      { «end» := e.m }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  ok (index_mut_back s2)

/-- [seed_engine::gr::inverse]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.inverse_loop0.body
  (a : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some c =>
    let i ← Array.index_usize a c
    let i1 ← lift (i &&& 1#u64)
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← i2 <<< c
    let low1 ← lift (low ||| i3)
    ok (cont (iter1, low1))

/-- [seed_engine::gr::inverse]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.inverse_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (low : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, low1) => gr.inverse_loop0.body a iter1 low1)
    (iter, low)

/-- [seed_engine::gr::inverse]: loop body 1:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.inverse_loop1.body
  (i : Std.Usize) (i1 : Std.U8) (a : Array Std.U64 8#usize)
  (two : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.I32)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some _ =>
    let a1 ← gr.mul { m := i, low := i1 } a out
    let a2 ← gr.sub two a1
    let out1 ← gr.mul { m := i, low := i1 } out a2
    ok (cont (iter1, out1))

/-- [seed_engine::gr::inverse]: loop 1:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.inverse_loop1
  (iter : core.ops.range.Range Std.I32) (i : Std.Usize) (i1 : Std.U8)
  (a : Array Std.U64 8#usize) (out : Array Std.U64 8#usize)
  (two : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => gr.inverse_loop1.body i i1 a two iter1 out1)
    (iter, out)

/-- [seed_engine::gr::inverse]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.inverse
  (e : small.Small) (a : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let low ← gr.inverse_loop0 { start := 0#usize, «end» := e.m } a 0#u8
  let i ← small.Small.inverse e low
  let out ← gr.lift i
  let a1 ← Array.update gr.ONE 0#usize 2#u64
  gr.inverse_loop1 { start := 0#i32, «end» := 6#i32 } e.m e.low a out a1

/-- [seed_engine::gr::phi]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.phi_loop.body
  (e : small.Small) (set : Std.U32) (x : Std.U8) (a : Std.U8)
  (iter : core.ops.range.Range Std.I32) («over» : Array Std.U64 8#usize)
  (under : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array Std.U64 8#usize)
    × (Array Std.U64 8#usize)) ((Array Std.U64 8#usize) × (Array Std.U64
    8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done («over», under))
  | some u =>
    let i ← set >>> u
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let a1 ← gr.lift x
      let i2 ← lift (IScalar.hcast .U8 u)
      let i3 ← i2 + 1#u8
      let a2 ← gr.lift i3
      let a3 ← gr.sub a1 a2
      let over1 ← gr.mul e «over» a3
      let a4 ← gr.lift a
      let i4 ← lift (IScalar.hcast .U8 u)
      let i5 ← i4 + 1#u8
      let a5 ← gr.lift i5
      let a6 ← gr.sub a4 a5
      let under1 ← gr.mul e under a6
      ok (cont (iter1, over1, under1))
    else ok (cont (iter1, «over», under))

/-- [seed_engine::gr::phi]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.phi_loop
  (iter : core.ops.range.Range Std.I32) (e : small.Small) (set : Std.U32)
  (x : Std.U8) (a : Std.U8) («over» : Array Std.U64 8#usize)
  (under : Array Std.U64 8#usize) :
  Result ((Array Std.U64 8#usize) × (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, over1, under1) => gr.phi_loop.body e set x a iter1 over1
      under1)
    (iter, «over», under)

/-- [seed_engine::gr::phi]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.phi
  (e : small.Small) (set : Std.U32) (x : Std.U8) (a : Std.U8) :
  Result (Array Std.U64 8#usize)
  := do
  let («over», under) ←
    gr.phi_loop { start := 0#i32, «end» := 32#i32 } e set x a gr.ONE gr.ONE
  let a1 ← gr.inverse e under
  gr.mul e «over» a1

/-- [seed_engine::gr::lagrange]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.lagrange
  (e : small.Small) (panel : Std.U32) (j : Std.Usize) (a : Std.U8) :
  Result (Array Std.U64 8#usize)
  := do
  let i ← 1#u32 <<< j
  let i1 ← lift (~~~ i)
  let i2 ← lift (panel &&& i1)
  let i3 ← lift (UScalar.cast .U8 j)
  let i4 ← i3 + 1#u8
  gr.phi e i2 a i4

/-- [seed_engine::gr::columns]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.columns_loop.body
  (i : Std.Usize) (i1 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U64 8#usize) 8#usize)
  (column : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 8#usize) × (Array Std.U64 8#usize)) (Array (Array Std.U64 8#usize)
    8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let a ← Array.update out d column
    let column1 ← gr.double { m := i, low := i1 } column
    ok (cont (iter1, a, column1))

/-- [seed_engine::gr::columns]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.columns_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (out : Array (Array Std.U64 8#usize) 8#usize)
  (column : Array Std.U64 8#usize) :
  Result (Array (Array Std.U64 8#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1, column1) => gr.columns_loop.body i i1 iter1 out1
      column1)
    (iter, out, column)

/-- [seed_engine::gr::columns]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.columns
  (e : small.Small) (a : Array Std.U64 8#usize) :
  Result (Array (Array Std.U64 8#usize) 8#usize)
  := do
  let a1 := Array.repeat 8#usize 0#u64
  let out := Array.repeat 8#usize a1
  gr.columns_loop { start := 0#usize, «end» := e.m } e.m e.low out a

/-- [seed_engine::gr::RUN]
    Source: 'seed-engine/src/gr.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.gr.RUN : Std.Usize := 128#usize

/-- [seed_engine::gr::add_narrow]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.add_narrow_loop.body
  (x : Slice Std.U64) (factor : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← Slice.index_usize into i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i4 factor)
    let i6 ← lift (core.num.U64.wrapping_add i1 i5)
    let s ← Slice.update into i i6
    ok (cont (iter1, s))

/-- [seed_engine::gr::add_narrow]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.add_narrow_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  (x : Slice Std.U64) (factor : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => gr.add_narrow_loop.body x factor iter1 into1)
    (iter, into)

/-- [seed_engine::gr::add_narrow]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.add_narrow
  (into : Slice Std.U64) (x : Slice Std.U64) (factor : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← lift (UScalar.cast .U32 factor)
  let factor1 ← lift (UScalar.cast .U64 i)
  let i1 := Slice.len into
  gr.add_narrow_loop { start := 0#usize, «end» := i1 } into x factor1

/-- [seed_engine::gr::add_full]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.add_full_loop.body
  (x : Slice Std.U64) (factor : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← Slice.index_usize into i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U64.wrapping_mul i2 factor)
    let i4 ← lift (core.num.U64.wrapping_add i1 i3)
    let s ← Slice.update into i i4
    ok (cont (iter1, s))

/-- [seed_engine::gr::add_full]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.add_full_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  (x : Slice Std.U64) (factor : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => gr.add_full_loop.body x factor iter1 into1)
    (iter, into)

/-- [seed_engine::gr::add_full]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.add_full
  (into : Slice Std.U64) (x : Slice Std.U64) (factor : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len into
  gr.add_full_loop { start := 0#usize, «end» := i } into x factor

/-- [seed_engine::gr::add_times]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.add_times
  (into : Slice Std.U64) (x : Slice Std.U64) (factor : Std.U64) (n : Std.Usize)
  :
  Result (Slice Std.U64)
  := do
  if n <= 32#usize
  then gr.add_narrow into x factor
  else gr.add_full into x factor

/-- [seed_engine::gr::add_run]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.add_run_loop.body
  (x : Slice Std.U64) (count : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize) (c : Std.Usize)
  (n : Std.Usize) (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some d =>
    let i ← d * count
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := len }
    let a ← Array.index_usize «by» d
    let i1 ← Array.index_usize a c
    let into1 ← gr.add_times into s1 i1 n
    ok (cont (iter1, into1))

/-- [seed_engine::gr::add_run]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.add_run_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  (x : Slice Std.U64) (count : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize) (c : Std.Usize)
  (n : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => gr.add_run_loop.body x count «by» c n len iter1
      into1)
    (iter, into)

/-- [seed_engine::gr::add_run]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.add_run
  (m : Std.Usize) (into : Slice Std.U64) (x : Slice Std.U64)
  (count : Std.Usize) («by» : Array (Array Std.U64 8#usize) 8#usize)
  (c : Std.Usize) (n : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let len := Slice.len into
  gr.add_run_loop { start := 0#usize, «end» := m } into x count «by» c n len

/-- [seed_engine::gr::add_scaled]: loop body 1:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.add_scaled_loop0_loop0.body
  (i : Std.Usize) (x : Slice Std.U64) (n : Std.Usize) (count : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize) («at» : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i1 ← c * count
    let i2 ← i1 + «at»
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) out
        { start := i2 }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := len }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := «at» }
    let s3 ← gr.add_run i s1 s2 count «by» c n
    let s4 := index_mut_back1 s3
    let out1 := index_mut_back s4
    ok (cont (iter1, out1))

/-- [seed_engine::gr::add_scaled]: loop 1:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.add_scaled_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) (n : Std.Usize) (count : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize) («at» : Std.Usize)
  (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => gr.add_scaled_loop0_loop0.body i x n count «by» «at»
      len iter1 out1)
    (iter, out)

/-- [seed_engine::gr::add_scaled]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.add_scaled_loop0.body
  (i : Std.Usize) (x : Slice Std.U64) (n : Std.Usize) (count : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize) (out : Slice Std.U64)
  («at» : Std.Usize) :
  Result (ControlFlow ((Slice Std.U64) × Std.Usize) (Slice Std.U64))
  := do
  if «at» < count
  then
    let i1 ← count - «at»
    let len ← if i1 < gr.RUN
              then count - «at»
              else ok gr.RUN
    let out1 ←
      gr.add_scaled_loop0_loop0 { start := 0#usize, «end» := i } i out x n
        count «by» «at» len
    let at1 ← «at» + len
    ok (cont (out1, at1))
  else ok (done out)

/-- [seed_engine::gr::add_scaled]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.add_scaled_loop0
  (i : Std.Usize) (out : Slice Std.U64) (x : Slice Std.U64) (n : Std.Usize)
  (count : Std.Usize) («by» : Array (Array Std.U64 8#usize) 8#usize)
  («at» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (out1, at1) => gr.add_scaled_loop0.body i x n count «by» out1 at1)
    (out, «at»)

/-- [seed_engine::gr::add_scaled]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.add_scaled
  (e : small.Small) (out : Slice Std.U64) (x : Slice Std.U64)
  (a : Array Std.U64 8#usize) (n : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  let count ← i / e.m
  let «by» ← gr.columns e a
  gr.add_scaled_loop0 e.m out x n count «by» 0#usize

/-- [seed_engine::gr::first]: loop body 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop_body]
def _root_.seed_engine.gr.first_loop.body
  (x : Slice Std.U64) (count : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← d * count
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := count }
    let a ← Array.index_usize «by» d
    let i1 ← Array.index_usize a 0#usize
    let s3 ← gr.add_full s s2 i1
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [seed_engine::gr::first]: loop 0:
    Source: 'seed-engine/src/gr.rs' -/
@[rust_loop]
def _root_.seed_engine.gr.first_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (count : Std.Usize) («by» : Array (Array Std.U64 8#usize) 8#usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => gr.first_loop.body x count «by» iter1 out1)
    (iter, out)

/-- [seed_engine::gr::first]:
    Source: 'seed-engine/src/gr.rs' -/
def _root_.seed_engine.gr.first
  (e : small.Small) (x : Slice Std.U64) (a : Array Std.U64 8#usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len x
  let count ← i / e.m
  let «by» ← gr.columns e a
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  gr.first_loop { start := 0#usize, «end» := e.m } x count «by» out

end seed_engine
