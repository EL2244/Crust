-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRelay.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::bundle::indicator]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.indicator_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (s : Std.Usize) (x : Std.U8) (e : small.Small)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    if t != s
    then
      let i3 ←
        keys.Terms.slot
          { n := i, f := i1, holders := a, long := l, slots := i2 } t
      let i4 ← lift (x ^^^ i3)
      let i5 ←
        keys.Terms.slot
          { n := i, f := i1, holders := a, long := l, slots := i2 } s
      let i6 ←
        keys.Terms.slot
          { n := i, f := i1, holders := a, long := l, slots := i2 } t
      let i7 ← lift (i5 ^^^ i6)
      let i8 ← small.Small.inverse e i7
      let i9 ← small.Small.mul e i4 i8
      let out1 ← small.Small.mul e out i9
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::bundle::indicator]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.indicator_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (s : Std.Usize)
  (x : Std.U8) (e : small.Small) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => bundle.indicator_loop.body i i1 a l i2 s x e iter1
      out1)
    (iter, out)

/-- [seed_engine::bundle::indicator]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.indicator
  (terms1 : keys.Terms) (s : Std.Usize) (x : Std.U8) : Result Std.U8 := do
  let e ← keys.Terms.small terms1
  bundle.indicator_loop { start := 0#usize, «end» := terms1.slots } terms1.n
    terms1.f terms1.holders terms1.long terms1.slots s x e 1#u8

/-- [seed_engine::bundle::word]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.word_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (e : small.Small) (x : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i3 ←
      keys.Terms.slot { n := i, f := i1, holders := a, long := l, slots := i2 }
        s
    let i4 ← lift (x ^^^ i3)
    let out1 ← small.Small.mul e out i4
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::word]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.word_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (e : small.Small) (x : Std.U8) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => bundle.word_loop0.body i i1 a l i2 e x iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::word]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.word_loop1.body
  (crew : Std.U32) (e : small.Small) (x : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← crew >>> l
    let i1 ← lift (i &&& 1#u32)
    if i1 = 0#u32
    then
      let i2 ← lift (UScalar.cast .U8 l)
      let i3 ← i2 + 1#u8
      let i4 ← lift (x ^^^ i3)
      let out1 ← small.Small.mul e out i4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::bundle::word]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.word_loop1
  (iter : core.ops.range.Range Std.Usize) (crew : Std.U32) (e : small.Small)
  (x : Std.U8) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => bundle.word_loop1.body crew e x iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::word]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.word
  (terms1 : keys.Terms) (crew : Std.U32) (j : Std.Usize) : Result Std.U8 := do
  let e ← keys.Terms.small terms1
  let i ← lift (UScalar.cast .U8 j)
  let x ← i + 1#u8
  let out ←
    bundle.word_loop0 { start := 0#usize, «end» := terms1.slots } terms1.n
      terms1.f terms1.holders terms1.long terms1.slots e x 1#u8
  bundle.word_loop1 { start := 0#usize, «end» := terms1.n } crew e x out

/-- [seed_engine::bundle::RUN]
    Source: 'seed-engine/src/bundle.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.bundle.RUN : Std.Usize := 16#usize

/-- [seed_engine::bundle::xor_into]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.xor_into_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize «to» i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update «to» i i3
    ok (cont (iter1, s))

/-- [seed_engine::bundle::xor_into]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.xor_into_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => bundle.xor_into_loop.body x iter1 to1)
    (iter, «to»)

/-- [seed_engine::bundle::xor_into]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.xor_into
  («to» : Slice Std.U64) (x : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len «to»
  bundle.xor_into_loop { start := 0#usize, «end» := i } «to» x

/-- [seed_engine::bundle::and_into]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.and_into_loop.body
  (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← lift (i1 &&& i2)
    let i4 ← Slice.index_usize «to» i
    let i5 ← lift (i4 ^^^ i3)
    let s ← Slice.update «to» i i5
    ok (cont (iter1, s))

/-- [seed_engine::bundle::and_into]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.and_into_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => bundle.and_into_loop.body x y iter1 to1)
    (iter, «to»)

/-- [seed_engine::bundle::and_into]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.and_into
  («to» : Slice Std.U64) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len «to»
  bundle.and_into_loop { start := 0#usize, «end» := i } «to» x y

/-- [seed_engine::bundle::add_low]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_low_loop.body
  (i : Std.U8) (top : Array Std.U64 16#usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array Std.U64 16#usize) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    16#usize) 15#usize)) (Array (Array Std.U64 16#usize) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some c =>
    let i1 ← i >>> c
    let i2 ← lift (i1 &&& 1#u8)
    if i2 = 1#u8
    then
      let i3 ← «at» + c
      let (a, index_mut_back) ← Array.index_mut_usize p i3
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let s1 ← lift (Array.to_slice top)
      let s2 ← bundle.xor_into s s1
      let a1 := to_slice_mut_back s2
      let a2 := index_mut_back a1
      ok (cont (iter1, a2))
    else ok (cont (iter1, p))

/-- [seed_engine::bundle::add_low]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_low_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8)
  (p : Array (Array Std.U64 16#usize) 15#usize) (top : Array Std.U64 16#usize)
  («at» : Std.Usize) :
  Result (Array (Array Std.U64 16#usize) 15#usize)
  := do
  loop
    (fun (iter1, p1) => bundle.add_low_loop.body i top «at» iter1 p1)
    (iter, p)

/-- [seed_engine::bundle::add_low]:
    Source: 'seed-engine/src/bundle.rs' -/
@[reducible]
def _root_.seed_engine.bundle.add_low
  (e : small.Small) (p : Array (Array Std.U64 16#usize) 15#usize)
  (top : Array Std.U64 16#usize) («at» : Std.Usize) :
  Result (Array (Array Std.U64 16#usize) 15#usize)
  := do
  bundle.add_low_loop { start := 0#usize, «end» := e.m } e.low p top «at»

/-- [seed_engine::bundle::lower]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.lower_loop.body
  (i : Std.Usize) (i1 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array Std.U64 16#usize) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    16#usize) 15#usize)) (Array (Array Std.U64 16#usize) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k1 =>
    let i2 ← 2#usize * i
    let i3 ← i2 - 2#usize
    let i4 ← i3 - k1
    let top ← Array.index_usize p i4
    let i5 ← i - 2#usize
    let i6 ← i5 - k1
    let p1 ← bundle.add_low { m := i, low := i1 } p top i6
    ok (cont (iter1, p1))

/-- [seed_engine::bundle::lower]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.lower_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (p : Array (Array Std.U64 16#usize) 15#usize) :
  Result (Array (Array Std.U64 16#usize) 15#usize)
  := do
  loop
    (fun (iter1, p1) => bundle.lower_loop.body i i1 iter1 p1)
    (iter, p)

/-- [seed_engine::bundle::lower]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.lower
  (e : small.Small) (p : Array (Array Std.U64 16#usize) 15#usize) :
  Result (Array (Array Std.U64 16#usize) 15#usize)
  := do
  let i ← e.m - 1#usize
  bundle.lower_loop { start := 0#usize, «end» := i } e.m e.low p

/-- [seed_engine::bundle::add_product]: loop body 2:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_product_loop0_loop0_loop0.body
  (x : Slice Std.U64) (y : Slice Std.U64) (w : Std.Usize) («from» : Std.Usize)
  (len : Std.Usize) (a : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array Std.U64 16#usize) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    16#usize) 15#usize)) (Array (Array Std.U64 16#usize) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some b =>
    let i ← a + b
    let (a1, index_mut_back) ← Array.index_mut_usize p i
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a1
        { «end» := len }
    let i1 ← a * w
    let i2 ← i1 + «from»
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i2 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := len }
    let i3 ← b * w
    let i4 ← i3 + «from»
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) y
        { start := i4 }
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s3
        { «end» := len }
    let s5 ← bundle.and_into s s2 s4
    let a2 := index_mut_back1 s5
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [seed_engine::bundle::add_product]: loop 2:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_product_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) (w : Std.Usize) («from» : Std.Usize)
  (p : Array (Array Std.U64 16#usize) 15#usize) (len : Std.Usize)
  (a : Std.Usize) :
  Result (Array (Array Std.U64 16#usize) 15#usize)
  := do
  loop
    (fun (iter1, p1) => bundle.add_product_loop0_loop0_loop0.body x y w «from»
      len a iter1 p1)
    (iter, p)

/-- [seed_engine::bundle::add_product]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_product_loop0_loop0.body
  (m : Std.Usize) (x : Slice Std.U64) (y : Slice Std.U64) (w : Std.Usize)
  («from» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array Std.U64 16#usize) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    16#usize) 15#usize)) (Array (Array Std.U64 16#usize) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some a =>
    let p1 ←
      bundle.add_product_loop0_loop0_loop0 { start := 0#usize, «end» := m } x y
        w «from» p len a
    ok (cont (iter1, p1))

/-- [seed_engine::bundle::add_product]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_product_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) (w : Std.Usize) («from» : Std.Usize)
  (p : Array (Array Std.U64 16#usize) 15#usize) (len : Std.Usize) :
  Result (Array (Array Std.U64 16#usize) 15#usize)
  := do
  loop
    (fun (iter1, p1) => bundle.add_product_loop0_loop0.body m x y w «from» len
      iter1 p1)
    (iter, p)

/-- [seed_engine::bundle::add_product]: loop body 3:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_product_loop0_loop1.body
  (w : Std.Usize) («from» : Std.Usize)
  (p : Array (Array Std.U64 16#usize) 15#usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * w
    let i1 ← i + «from»
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) out
        { start := i1 }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := len }
    let a ← Array.index_usize p c
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a
        { «end» := len }
    let s3 ← bundle.xor_into s1 s2
    let s4 := index_mut_back1 s3
    let out1 := index_mut_back s4
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::add_product]: loop 3:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_product_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) (w : Std.Usize)
  («from» : Std.Usize) (p : Array (Array Std.U64 16#usize) 15#usize)
  (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => bundle.add_product_loop0_loop1.body w «from» p len
      iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::add_product]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_product_loop0.body
  (m : Std.Usize) (i : Std.U8) (x : Slice Std.U64) (y : Slice Std.U64)
  (w : Std.Usize) (out : Slice Std.U64) («from» : Std.Usize)
  (p : Array (Array Std.U64 16#usize) 15#usize) :
  Result (ControlFlow ((Slice Std.U64) × Std.Usize × (Array (Array Std.U64
    16#usize) 15#usize)) ((Slice Std.U64) × (Array (Array Std.U64 16#usize)
    15#usize)))
  := do
  if «from» < w
  then
    let i1 ← w - «from»
    let len ← if i1 < bundle.RUN
              then w - «from»
              else ok bundle.RUN
    let a := Array.repeat 16#usize 0#u64
    let p1 := Array.repeat 15#usize a
    let p2 ←
      bundle.add_product_loop0_loop0 { start := 0#usize, «end» := m } m x y w
        «from» p1 len
    let p3 ← bundle.lower { m, low := i } p2
    let out1 ←
      bundle.add_product_loop0_loop1 { start := 0#usize, «end» := m } out w
        «from» p3 len
    let from1 ← «from» + len
    ok (cont (out1, from1, p3))
  else ok (done (out, p))

/-- [seed_engine::bundle::add_product]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_product_loop0
  (m : Std.Usize) (i : Std.U8) (out : Slice Std.U64) (x : Slice Std.U64)
  (y : Slice Std.U64) (w : Std.Usize) («from» : Std.Usize)
  (p : Array (Array Std.U64 16#usize) 15#usize) :
  Result ((Slice Std.U64) × (Array (Array Std.U64 16#usize) 15#usize))
  := do
  loop
    (fun (out1, from1, p1) => bundle.add_product_loop0.body m i x y w out1
      from1 p1)
    (out, «from», p)

/-- [seed_engine::bundle::add_product]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.add_product
  (e : small.Small) (out : Slice Std.U64) (x : Slice Std.U64)
  (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  let w ← i / e.m
  let a := Array.repeat 16#usize 0#u64
  let p := Array.repeat 15#usize a
  let (out1, p1) ← bundle.add_product_loop0 e.m e.low out x y w 0#usize p
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) p1
  ok out1

/-- [seed_engine::bundle::add_wire]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.add_wire
  (out : Slice Std.U64) (store1 : store.Store) (wire1 : Option program.Wire) :
  Result (Slice Std.U64)
  := do
  match wire1 with
  | none => ok out
  | some w =>
    let d ← store.Store.point store1 w
    let s ← store.Data.words d
    bundle.xor_into out s

/-- [seed_engine::bundle::form]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.form_loop.body
  (i : Std.Usize) (i1 : Std.U8) (store1 : store.Store)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let d ← store.Store.point store1 a
    let s1 ← store.Data.words d
    let d1 ← store.Store.point store1 b
    let s2 ← store.Data.words d1
    let s3 ← bundle.add_product { m := i, low := i1 } s s1 s2
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::form]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.form_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (store1 : store.Store) (out : alloc.vec.Vec Std.U64)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => bundle.form_loop.body i i1 store1 v iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::form]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.form
  (e : small.Small) (store1 : store.Store) (step : program.Step) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← core.num.Usize.div_ceil step.count 64#usize
  let i1 ← e.m * i
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let out1 ←
    match step.dot with
    | none => ok out
    | some d =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let s1 ← terms.dot.points store1 d e s
      ok (deref_mut_back s1)
  match step.form with
  | none =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
    let s1 ← bundle.add_wire s store1 step.mask
    ok (deref_mut_back s1)
  | some form =>
    let i2 := alloc.vec.Vec.len form.products
    let out2 ←
      bundle.form_loop { start := 0#usize, «end» := i2 } e.m e.low store1 out1
        form.products
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out2)
    let s1 ← bundle.add_wire s store1 form.linear
    let out3 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out3)
    let s3 ← bundle.add_wire s2 store1 step.mask
    ok (deref_mut_back1 s3)

/-- [seed_engine::bundle::runs]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.runs_loop.body
  («at» : Std.Usize) (count : Std.Usize) (points : Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 4#usize)) (done1 : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.Usize 4#usize)) × Std.Usize)
    (alloc.vec.Vec (Array Std.Usize 4#usize)))
  := do
  if done1 < count
  then
    let i ← «at» + done1
    let b ← i / points
    let i1 ← «at» + done1
    let first ← i1 % points
    let i2 ← points - first
    let i3 ← count - done1
    let len ← if i2 < i3
              then points - first
              else count - done1
    let out1 ←
      alloc.vec.Vec.push out (Array.make 4#usize [ b, first, done1, len ] :
        Array Std.Usize 4#usize)
    let done2 ← done1 + len
    ok (cont (out1, done2))
  else ok (done out)

/-- [seed_engine::bundle::runs]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.runs_loop
  («at» : Std.Usize) (count : Std.Usize) (points : Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 4#usize)) (done1 : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 4#usize))
  := do
  loop
    (fun (out1, done2) => bundle.runs_loop.body «at» count points out1 done2)
    (out, done1)

/-- [seed_engine::bundle::runs]:
    Source: 'seed-engine/src/bundle.rs' -/
@[reducible]
def _root_.seed_engine.bundle.runs
  («at» : Std.Usize) (count : Std.Usize) (points : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 4#usize))
  := do
  bundle.runs_loop «at» count points (alloc.vec.Vec.new (Array Std.Usize
    4#usize)) 0#usize

/-- [seed_engine::bundle::lay]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.lay_loop0_loop0.body
  (x : Slice Std.U64) (m : Std.Usize) (w : Std.Usize) (each : Std.Usize)
  (part : Array Std.Usize 4#usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some c =>
    let i ← Array.index_usize part 0#usize
    let i1 ← i * m
    let i2 ← i1 + c
    let i3 ← i2 * w
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) blocks
        { start := i3 }
    let (into, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s { «end» := w }
    let i4 ← Array.index_usize part 1#usize
    let i5 ← c * each
    let i6 ← c + 1#usize
    let i7 ← i6 * each
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i5, «end» := i7 }
    let i8 ← Array.index_usize part 2#usize
    let i9 ← Array.index_usize part 3#usize
    let into1 ← wire.copy_bits into i4 s1 i8 i9
    let s2 := index_mut_back1 into1
    let blocks1 := index_mut_back s2
    ok (cont (iter1, blocks1))

/-- [seed_engine::bundle::lay]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.lay_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U64)
  (x : Slice Std.U64) (m : Std.Usize) (w : Std.Usize) (each : Std.Usize)
  (part : Array Std.Usize 4#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, blocks1) => bundle.lay_loop0_loop0.body x m w each part iter1
      blocks1)
    (iter, blocks)

/-- [seed_engine::bundle::lay]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.lay_loop0.body
  (x : Slice Std.U64) (m : Std.Usize)
  (parts : alloc.vec.Vec (Array Std.Usize 4#usize)) (w : Std.Usize)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some k1 =>
    let part ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) parts k1
    let blocks1 ←
      bundle.lay_loop0_loop0 { start := 0#usize, «end» := m } blocks x m w each
        part
    ok (cont (iter1, blocks1))

/-- [seed_engine::bundle::lay]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.lay_loop0
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U64)
  (x : Slice Std.U64) (m : Std.Usize)
  (parts : alloc.vec.Vec (Array Std.Usize 4#usize)) (w : Std.Usize)
  (each : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, blocks1) => bundle.lay_loop0.body x m parts w each iter1
      blocks1)
    (iter, blocks)

/-- [seed_engine::bundle::lay]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.lay
  (blocks : Slice Std.U64) (x : Slice Std.U64) (m : Std.Usize)
  («at» : Std.Usize) (count : Std.Usize) (points : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let parts ← bundle.runs «at» count points
  let w ← core.num.Usize.div_ceil points 64#usize
  let each ← core.num.Usize.div_ceil count 64#usize
  let i := alloc.vec.Vec.len parts
  bundle.lay_loop0 { start := 0#usize, «end» := i } blocks x m parts w each

/-- [seed_engine::bundle::read]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.read_loop0_loop0.body
  (bytes : Slice Std.U8) (w : Std.Usize) (each : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some i =>
    let i1 ← c * each
    let i2 ← i1 + i
    let i3 ← Slice.index_usize bytes i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i % 8#usize
    let i6 ← 8#usize * i5
    let i7 ← i4 <<< i6
    let i8 ← c * w
    let i9 ← i / 8#usize
    let i10 ← i8 + i9
    let i11 ← Slice.index_usize planes i10
    let i12 ← lift (i11 ||| i7)
    let s ← Slice.update planes i10 i12
    ok (cont (iter1, s))

/-- [seed_engine::bundle::read]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.read_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (planes : Slice Std.U64) (w : Std.Usize) (each : Std.Usize) (c : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, planes1) => bundle.read_loop0_loop0.body bytes w each c iter1
      planes1)
    (iter, planes)

/-- [seed_engine::bundle::read]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.read_loop0.body
  (bytes : Slice Std.U8) (w : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let planes1 ←
      bundle.read_loop0_loop0 { start := 0#usize, «end» := each } bytes planes
        w each c
    ok (cont (iter1, planes1))

/-- [seed_engine::bundle::read]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.read_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (planes : Slice Std.U64) (w : Std.Usize) (each : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, planes1) => bundle.read_loop0.body bytes w each iter1 planes1)
    (iter, planes)

/-- [seed_engine::bundle::read]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.read
  (bytes : Slice Std.U8) (points : Std.Usize) (planes : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let w ← core.num.Usize.div_ceil points 64#usize
  let each ← points / 8#usize
  let planes1 ← core.slice.Slice.fill core.clone.CloneU64 planes 0#u64
  let i := Slice.len planes1
  let w1 ← if w > 0#usize
           then ok w
           else ok 1#usize
  let i1 ← i / w1
  bundle.read_loop0 { start := 0#usize, «end» := i1 } bytes planes1 w each

/-- [seed_engine::bundle::cover]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.cover_loop0.body
  (t : keys.Terms) (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done by_weight)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let i3 ← bundle.word t i2 i
    let i4 ← lift (UScalar.cast .Usize i3)
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) by_weight i4
    let v2 ← alloc.vec.Vec.push v1 i1
    let by_weight1 := index_mut_back v2
    ok (cont (iter1, by_weight1))

/-- [seed_engine::bundle::cover]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.cover_loop0
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U32)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, by_weight1) => bundle.cover_loop0.body t i v iter1 by_weight1)
    (iter, by_weight)

/-- [seed_engine::bundle::cover]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.cover_loop1.body
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (order : alloc.vec.Vec Std.Usize)
  (weights : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (order, weights))
  | some a =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) by_weight a
    let s := alloc.vec.Vec.deref v
    let order1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize order s
    let i := alloc.vec.Vec.len order1
    let i1 ← lift (UScalar.cast .U8 a)
    let weights1 ← alloc.vec.Vec.resize core.clone.CloneU8 weights i i1
    ok (cont (iter1, order1, weights1))

/-- [seed_engine::bundle::cover]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.cover_loop1
  (iter : core.ops.range.Range Std.Usize)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (order : alloc.vec.Vec Std.Usize) (weights : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, order1, weights1) => bundle.cover_loop1.body by_weight iter1
      order1 weights1)
    (iter, order, weights)

/-- [seed_engine::bundle::cover]: loop body 3:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.cover_loop2_loop0.body
  (points : Std.Usize) (i : Std.Usize) (i1 : Std.U8) (w : Std.Usize)
  (order : alloc.vec.Vec Std.Usize) (weights : alloc.vec.Vec Std.U8)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) (planes : alloc.vec.Vec Std.U64) (sum : terms.Part)
  (pads1 : pads.Pads) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (alloc.vec.Vec Std.U64) × terms.Part × pads.Pads) ((Slice Std.U64) ×
    (alloc.vec.Vec Std.U64) × terms.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, planes, sum))
  | some k1 =>
    let i2 ← lanes.LANES * first
    let «at» ← i2 + k1
    let (pads2, sum1) ← pads.Pads.add pads1 k1 sum true
    let i3 ← «at» + 1#usize
    let i4 := alloc.vec.Vec.len order
    let b : Bool ←
      if i3 = i4
      then ok true
      else
        do
        let i5 ← «at» + 1#usize
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            weights i5
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            weights «at»
        ok (i6 != i7)
    match sum1 with
    | terms.Part.Bytes x =>
      if b
      then
        let s := alloc.vec.Vec.deref x
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut planes)
        let s2 ← bundle.read s points s1
        let planes1 := deref_mut_back s2
        let s3 := alloc.vec.Vec.deref planes1
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            weights «at»
        let out1 ← small.Small.add_scaled { m := i, low := i1 } out s3 w i5
        let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut x)
        let s5 ← core.slice.Slice.fill core.clone.CloneU8 s4 0#u8
        let x1 := deref_mut_back1 s5
        ok (cont (iter1, out1, planes1, terms.Part.Bytes x1, pads2))
      else ok (cont (iter1, out, planes, sum1, pads2))
    | terms.Part.Values _ => ok (cont (iter1, out, planes, sum1, pads2))
    | terms.Part.Wide _ _ => ok (cont (iter1, out, planes, sum1, pads2))
    | terms.Part.Primes _ => ok (cont (iter1, out, planes, sum1, pads2))
    | terms.Part.Short _ => ok (cont (iter1, out, planes, sum1, pads2))
    | terms.Part.Large _ => ok (cont (iter1, out, planes, sum1, pads2))

/-- [seed_engine::bundle::cover]: loop 3:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.cover_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Std.Usize)
  (out : Slice Std.U64) (i : Std.Usize) (i1 : Std.U8) (w : Std.Usize)
  (order : alloc.vec.Vec Std.Usize) (weights : alloc.vec.Vec Std.U8)
  (planes : alloc.vec.Vec Std.U64) (sum : terms.Part) (first : Std.Usize)
  (pads1 : pads.Pads) :
  Result ((Slice Std.U64) × (alloc.vec.Vec Std.U64) × terms.Part)
  := do
  loop
    (fun (iter1, out1, planes1, sum1, pads2) => bundle.cover_loop2_loop0.body
      points i i1 w order weights first iter1 out1 planes1 sum1 pads2)
    (iter, out, planes, sum, pads1)

/-- [seed_engine::bundle::cover]: loop body 2:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.cover_loop2.body
  (t : keys.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (r : Std.Usize) (view : Array Std.U8 64#usize) (points : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.U8) (w : Std.Usize)
  (order : alloc.vec.Vec Std.Usize) (weights : alloc.vec.Vec Std.U8)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) (planes : alloc.vec.Vec Std.U64) (sum : terms.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (alloc.vec.Vec Std.U64) × terms.Part) ((Slice Std.U64) × (alloc.vec.Vec
    Std.U64)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (out, planes))
  | some first =>
    let i3 ← lanes.LANES * first
    let rest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.Usize) order { start := i3 }
    let i4 := Slice.len rest
    let these ←
      if i4 < lanes.LANES
      then ok rest
      else
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) rest
          { «end» := lanes.LANES }
    let pads1 ←
      pads.Pads.covers
        {
          terms := t,
          me := i,
          «name» := a,
          pairs := v,
          sets := v1,
          seeds := v2,
          crews := v3,
          covers := v4,
          tag := t1,
          origin := o,
          salt := a1,
          «seal» := o1
        } (Rust.toStr "seed-engine/cover-bits") these r view len
    let i5 := Slice.len these
    let (out1, planes1, sum1) ←
      bundle.cover_loop2_loop0 { start := 0#usize, «end» := i5 } points out i1
        i2 w order weights planes sum first pads1
    ok (cont (iter1, out1, planes1, sum1))

/-- [seed_engine::bundle::cover]: loop 2:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.cover_loop2
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : keys.Tag) (o : keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (points : Std.Usize) (out : Slice Std.U64) (i1 : Std.Usize) (i2 : Std.U8)
  (w : Std.Usize) (order : alloc.vec.Vec Std.Usize)
  (weights : alloc.vec.Vec Std.U8) (len : Std.Usize)
  (planes : alloc.vec.Vec Std.U64) (sum : terms.Part) :
  Result ((Slice Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1, planes1, sum1) => bundle.cover_loop2.body t i a v v1 v2
      v3 v4 t1 o a1 o1 r view points i1 i2 w order weights len iter1 out1
      planes1 sum1)
    (iter, out, planes, sum)

/-- [seed_engine::bundle::cover]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.cover
  (keys1 : keys.Keys) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (points : Std.Usize) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let e ← keys.Terms.small keys1.terms
  let w ← core.num.Usize.div_ceil points 64#usize
  let by_weight ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize)
      (alloc.vec.Vec.new Std.Usize) 256#usize
  let i := alloc.vec.Vec.len keys1.crews
  let by_weight1 ←
    bundle.cover_loop0 { start := 0#usize, «end» := i } keys1.terms keys1.me
      keys1.crews by_weight
  let i1 := alloc.vec.Vec.len keys1.crews
  let order := alloc.vec.Vec.with_capacity Std.Usize i1
  let (order1, weights) ←
    bundle.cover_loop1 { start := 0#usize, «end» := 256#usize } by_weight1
      order (alloc.vec.Vec.new Std.U8)
  let i2 ← e.m * points
  let len ← i2 / 8#usize
  let i3 ← e.m * w
  let planes ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let i4 := alloc.vec.Vec.len order1
  let i5 ← core.num.Usize.div_ceil i4 lanes.LANES
  let (out1, planes1) ←
    bundle.cover_loop2 { start := 0#usize, «end» := i5 } keys1.terms 
      keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds keys1.crews
      keys1.covers keys1.tag keys1.origin keys1.salt keys1.seal r view points
      out e.m e.low w order1 weights len planes (terms.Part.Bytes v)
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) planes1
  ok out1

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::ring]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.Field.ring (self : bundle.Field) : Result program.Ring := do
  if self.short
  then ok program.Ring.Short
  else ok program.Ring.Residue

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::add]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.Field.add
  (self : bundle.Field) (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  if self.short
  then fp.add a b
  else mldsa.ring.add a b

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::sub]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.Field.sub
  (self : bundle.Field) (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  if self.short
  then fp.sub a b
  else mldsa.ring.sub a b

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::mul]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.Field.mul
  (self : bundle.Field) (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  if self.short
  then fp.mul a b
  else mldsa.ring.mul a b

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::inverse]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.Field.inverse
  (self : bundle.Field) (a : Std.U32) : Result Std.U32 := do
  if self.short
  then fp.inverse a
  else fq.inverse a

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::add_scaled]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.Field.add_scaled_loop0.body
  (x : Slice Std.U32) (a : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i ← Slice.index_usize x l
    let i1 ← lift (core.num.U32.wrapping_mul a i)
    let i2 ← Slice.index_usize sum l
    let i3 ← lift (core.num.U32.wrapping_add i1 i2)
    let i4 ← fp.reduce i3
    let s ← Slice.update sum l i4
    ok (cont (iter1, s))

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::add_scaled]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.Field.add_scaled_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (x : Slice Std.U32) (a : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => bundle.Field.add_scaled_loop0.body x a iter1 sum1)
    (iter, sum)

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::add_scaled]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.Field.add_scaled_loop1.body
  (x : Slice Std.U32) (a : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i ← Slice.index_usize sum l
    let i1 ← Slice.index_usize x l
    let i2 ← mldsa.ring.mul a i1
    let i3 ← mldsa.ring.add i i2
    let s ← Slice.update sum l i3
    ok (cont (iter1, s))

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::add_scaled]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.Field.add_scaled_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (x : Slice Std.U32) (a : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => bundle.Field.add_scaled_loop1.body x a iter1 sum1)
    (iter, sum)

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::add_scaled]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.Field.add_scaled
  (self : bundle.Field) (sum : Slice Std.U32) (x : Slice Std.U32) (a : Std.U32)
  :
  Result (Slice Std.U32)
  := do
  if self.short
  then
    let i := Slice.len x
    bundle.Field.add_scaled_loop0 { start := 0#usize, «end» := i } sum x a
  else
    let i := Slice.len x
    bundle.Field.add_scaled_loop1 { start := 0#usize, «end» := i } sum x a

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::add_form]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.Field.add_form
  (self : bundle.Field) (sum : Slice Std.U32) (store1 : store.Store)
  (step : program.Step) (a : Std.U32) :
  Result (Slice Std.U32)
  := do
  let d ← terms.points_of store1 step
  let s ← store.Data.residues d
  let sum1 ← bundle.Field.add_scaled self sum s a
  match step.mask with
  | none => ok sum1
  | some mask =>
    let d1 ← store.Store.point store1 mask
    let s1 ← store.Data.residues d1
    let i ← bundle.Field.sub self 0#u32 a
    bundle.Field.add_scaled self sum1 s1 i

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::zeros]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.Field.zeros_loop0.body
  (self : bundle.Field) (x : Std.U32) (but : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    if s != but
    then
      let i ← lift (UScalar.cast .U32 s)
      let i1 ← bundle.Field.add self x i
      let out1 ← bundle.Field.mul self out i1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::zeros]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.Field.zeros_loop0
  (iter : core.ops.range.Range Std.Usize) (self : bundle.Field) (x : Std.U32)
  (but : Std.Usize) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => bundle.Field.zeros_loop0.body self x but iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::zeros]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.Field.zeros_loop1.body
  (self : bundle.Field) (x : Std.U32) (crew : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← crew >>> l
    let i1 ← lift (i &&& 1#u32)
    if i1 = 0#u32
    then
      let i2 ← lift (UScalar.cast .U32 l)
      let i3 ← i2 + 1#u32
      let i4 ← bundle.Field.sub self x i3
      let out1 ← bundle.Field.mul self out i4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::zeros]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.Field.zeros_loop1
  (iter : core.ops.range.Range Std.Usize) (self : bundle.Field) (x : Std.U32)
  (crew : Std.U32) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => bundle.Field.zeros_loop1.body self x crew iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::{seed_engine::bundle::Field}::zeros]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.Field.zeros
  (self : bundle.Field) (terms1 : keys.Terms) (x : Std.U32) (but : Std.Usize)
  (crew : Std.U32) :
  Result Std.U32
  := do
  let out ←
    bundle.Field.zeros_loop0 { start := 0#usize, «end» := terms1.slots } self x
      but 1#u32
  bundle.Field.zeros_loop1 { start := 0#usize, «end» := terms1.n } self x crew
    out

/-- [seed_engine::bundle::add_pad]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.add_pad
  (field : bundle.Field) (sum : Slice Std.U32) (part : terms.Part)
  (weight : Std.U32) :
  Result ((Slice Std.U32) × terms.Part)
  := do
  match part with
  | terms.Part.Bytes _ => ok (sum, part)
  | terms.Part.Values pad =>
    let s := alloc.vec.Vec.deref pad
    let sum1 ← bundle.Field.add_scaled field sum s weight
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
    let s2 ← core.slice.Slice.fill core.clone.CloneU32 s1 0#u32
    let pad1 := deref_mut_back s2
    ok (sum1, terms.Part.Values pad1)
  | terms.Part.Wide _ _ => ok (sum, part)
  | terms.Part.Primes _ => ok (sum, part)
  | terms.Part.Short pad =>
    let s := alloc.vec.Vec.deref pad
    let sum1 ← bundle.Field.add_scaled field sum s weight
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
    let s2 ← core.slice.Slice.fill core.clone.CloneU32 s1 0#u32
    let pad1 := deref_mut_back s2
    ok (sum1, terms.Part.Short pad1)
  | terms.Part.Large _ => ok (sum, part)

/-- [seed_engine::bundle::cover_residues]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.cover_residues_loop0.body
  (iter : core.ops.range.Range Std.Usize) (order : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done order)
  | some i => let order1 ← alloc.vec.Vec.push order i
              ok (cont (iter1, order1))

/-- [seed_engine::bundle::cover_residues]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.cover_residues_loop0
  (iter : core.ops.range.Range Std.Usize) (order : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, order1) => bundle.cover_residues_loop0.body iter1 order1)
    (iter, order)

/-- [seed_engine::bundle::cover_residues]: loop body 2:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.cover_residues_loop1_loop0.body
  (v : alloc.vec.Vec Std.U32) (b : Bool) (terms1 : keys.Terms) (x : Std.U32)
  (these : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) (part : terms.Part) (pads1 : pads.Pads) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    terms.Part × pads.Pads) ((Slice Std.U32) × keys.Terms × terms.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, terms1, part))
  | some k1 =>
    let (pads2, part1) ← pads.Pads.add pads1 k1 part true
    let i ← Slice.index_usize these k1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← bundle.Field.zeros { short := b } terms1 x terms1.slots i1
    let (sum1, part2) ← bundle.add_pad { short := b } sum part1 i2
    ok (cont (iter1, sum1, part2, pads2))

/-- [seed_engine::bundle::cover_residues]: loop 2:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.cover_residues_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (b : Bool) (sum : Slice Std.U32) (terms1 : keys.Terms) (x : Std.U32)
  (part : terms.Part) (these : Slice Std.Usize) (pads1 : pads.Pads) :
  Result ((Slice Std.U32) × keys.Terms × terms.Part)
  := do
  loop
    (fun (iter1, sum1, part1, pads2) => bundle.cover_residues_loop1_loop0.body
      v b terms1 x these iter1 sum1 part1 pads2)
    (iter, sum, part, pads1)

/-- [seed_engine::bundle::cover_residues]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.cover_residues_loop1.body
  (t : keys.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (r : Std.Usize) (view : Array Std.U8 64#usize) (b : Bool)
  (points : Std.Usize) (x : Std.U32) (order : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (terms1 : keys.Terms) (part : terms.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    keys.Terms × terms.Part) (Slice Std.U32))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done sum)
  | some first =>
    let i1 ← lanes.LANES * first
    let rest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.Usize) order { start := i1 }
    let i2 := Slice.len rest
    let these ←
      if i2 < lanes.LANES
      then ok rest
      else
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) rest
          { «end» := lanes.LANES }
    let pads1 ←
      if b
      then
        do
        let i3 ← 4#usize * points
        let i4 ← i3 + 1024#usize
        pads.Pads.covers
          {
            terms := t,
            me := i,
            «name» := a,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t1,
            origin := o,
            salt := a1,
            «seal» := o1
          } (Rust.toStr "seed-engine/cover-short") these r view i4
      else
        do
        let i3 ← 4#usize * points
        let i4 ← i3 + 1024#usize
        pads.Pads.covers
          {
            terms := t,
            me := i,
            «name» := a,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t1,
            origin := o,
            salt := a1,
            «seal» := o1
          } (Rust.toStr "seed-engine/cover-residues") these r view i4
    let i3 := Slice.len these
    let (sum1, terms2, part1) ←
      bundle.cover_residues_loop1_loop0 { start := 0#usize, «end» := i3 } v3 b
        sum terms1 x part these pads1
    ok (cont (iter1, sum1, terms2, part1))

/-- [seed_engine::bundle::cover_residues]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.cover_residues_loop1
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : keys.Tag) (o : keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (b : Bool) (sum : Slice Std.U32) (terms1 : keys.Terms) (points : Std.Usize)
  (x : Std.U32) (order : alloc.vec.Vec Std.Usize) (part : terms.Part) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1, terms2, part1) => bundle.cover_residues_loop1.body t i a
      v v1 v2 v3 v4 t1 o a1 o1 r view b points x order iter1 sum1 terms2 part1)
    (iter, sum, terms1, part)

/-- [seed_engine::bundle::cover_residues]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.cover_residues
  (keys1 : keys.Keys) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (field : bundle.Field) (sum : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let points := Slice.len sum
  let i ← lift (UScalar.cast .U32 keys1.me)
  let x ← i + 1#u32
  let (b, part) ←
    if field.short
    then
      do
      let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 points
      ok (true, terms.Part.Short v)
    else
      do
      let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 points
      ok (false, terms.Part.Values v)
  let i1 := alloc.vec.Vec.len keys1.crews
  let order ←
    bundle.cover_residues_loop0 { start := 0#usize, «end» := i1 }
      (alloc.vec.Vec.new Std.Usize)
  let i2 := alloc.vec.Vec.len order
  let i3 ← core.num.Usize.div_ceil i2 lanes.LANES
  bundle.cover_residues_loop1 { start := 0#usize, «end» := i3 } keys1.terms
    keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds keys1.crews
    keys1.covers keys1.tag keys1.origin keys1.salt keys1.seal r view b sum
    keys1.terms points x order part

/-- [seed_engine::bundle::send_residues]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.send_residues_loop.body
  (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (store1 : store.Store)
  (r : Std.Usize) (field : bundle.Field) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (x : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U32)
  («at» : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.Usize)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i3 =>
    let i4 ← r - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i4
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i3
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i5
    let r1 ← bundle.Field.ring field
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring r1
    match step.packed with
    | none => ok (cont (iter1, sum, «at»))
    | some s =>
      if b
      then
        let i6 ← lift (UScalar.cast .U32 s)
        let i7 ← bundle.Field.sub field 0#u32 i6
        let i8 ←
          bundle.Field.zeros field
            { n := i, f := i1, holders := a, long := l, slots := i2 } i7 s
            core.num.U32.MAX
        let there ← bundle.Field.inverse field i8
        let i9 ←
          bundle.Field.zeros field
            { n := i, f := i1, holders := a, long := l, slots := i2 } x s
            core.num.U32.MAX
        let factor ← bundle.Field.mul field i9 there
        let i10 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            «at» s
        let (s1, index_mut_back) ←
          alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) sum
            { start := i10 }
        let s2 ← bundle.Field.add_form field s1 store1 step factor
        let (i11, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) «at» s
        let i12 ← i11 + step.count
        let at1 := index_mut_back1 i12
        let sum1 := index_mut_back s2
        ok (cont (iter1, sum1, at1))
      else ok (cont (iter1, sum, «at»))

/-- [seed_engine::bundle::send_residues]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.send_residues_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (store1 : store.Store)
  (r : Std.Usize) (field : bundle.Field) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (x : Std.U32)
  (sum : alloc.vec.Vec Std.U32) («at» : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, sum1, at1) => bundle.send_residues_loop.body v v1 store1 r
      field i i1 a l i2 x iter1 sum1 at1)
    (iter, sum, «at»)

/-- [seed_engine::bundle::send_residues]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.send_residues
  (keys1 : keys.Keys) (plan : program.Plan) (store1 : store.Store)
  (p : (Std.Usize × bundle.Field)) (view : Option (Array Std.U8 64#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (r, field) := p
  let r1 ← bundle.Field.ring field
  let points ← program.Plan.bundle plan r r1
  let i ← lift (UScalar.cast .U32 keys1.me)
  let x ← i + 1#u32
  if points = 0#usize
  then ok out
  else
    let sum ← alloc.vec.from_elem core.clone.CloneU32 0#u32 points
    let «at» ←
      alloc.vec.from_elem core.clone.CloneUsize 0#usize keys1.terms.slots
    let i1 ← r - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) plan.rounds i1
    let i2 := alloc.vec.Vec.len v
    let sum1 ←
      bundle.send_residues_loop { start := 0#usize, «end» := i2 } plan.steps
        plan.rounds store1 r field keys1.terms.n keys1.terms.f
        keys1.terms.holders keys1.terms.long keys1.terms.slots x sum «at»
    let sum2 ←
      match view with
      | none => ok sum1
      | some view1 =>
        do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum1)
        let s1 ← bundle.cover_residues keys1 r view1 field s
        ok (deref_mut_back s1)
    let s := alloc.vec.Vec.deref sum2
    if field.short
    then
      let out1 ← wire.put_values out s 10#usize
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) sum2
      ok out1
    else
      let out1 ← wire.put_values out s 23#usize
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) sum2
      ok out1

/-- [seed_engine::bundle::send_bits]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.send_bits_loop0_loop0.body
  (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (store1 : store.Store)
  (r : Std.Usize) (points : Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : alloc.vec.Vec Std.U64) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.Usize) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i2 =>
    let i3 ← r - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i2
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i4
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        core.cmp.PartialEqUsize step.packed (some s)
    if b
    then
      let b1 ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Bit
      if b1
      then
        let x ← bundle.form { m := i, low := i1 } store1 step
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
        let s2 := alloc.vec.Vec.deref x
        let s3 ← bundle.lay s1 s2 i «at» step.count points
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes) x
        let at1 ← «at» + step.count
        let blocks1 := deref_mut_back s3
        ok (cont (iter1, blocks1, at1))
      else ok (cont (iter1, blocks, «at»))
    else ok (cont (iter1, blocks, «at»))

/-- [seed_engine::bundle::send_bits]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.send_bits_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (store1 : store.Store)
  (r : Std.Usize) (points : Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (blocks : alloc.vec.Vec Std.U64) (s : Std.Usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, blocks1, at1) => bundle.send_bits_loop0_loop0.body v v1 store1
      r points i i1 s iter1 blocks1 at1)
    (iter, blocks, «at»)

/-- [seed_engine::bundle::send_bits]: loop body 2:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.send_bits_loop0_loop1.body
  (i : Std.Usize) (i1 : Std.U8) (w : Std.Usize)
  (blocks : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U64) (factor : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.U8) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let i2 ← b * i
    let i3 ← i2 * w
    let i4 ← b + 1#usize
    let i5 ← i4 * i
    let i6 ← i5 * w
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        blocks { start := i3, «end» := i6 }
    let s2 ← small.Small.add_scaled { m := i, low := i1 } s s1 w factor
    let factor1 ← small.Small.double { m := i, low := i1 } factor
    let sum1 := deref_mut_back s2
    ok (cont (iter1, sum1, factor1))

/-- [seed_engine::bundle::send_bits]: loop 2:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.send_bits_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (w : Std.Usize) (sum : alloc.vec.Vec Std.U64)
  (blocks : alloc.vec.Vec Std.U64) (factor : Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1, factor1) => bundle.send_bits_loop0_loop1.body i i1 w
      blocks iter1 sum1 factor1)
    (iter, sum, factor)

/-- [seed_engine::bundle::send_bits]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.send_bits_loop0.body
  (i : Std.Usize) (plan : program.Plan) (store1 : store.Store) (r : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i3 : Std.Usize) (points : Std.Usize) (i4 : Std.Usize) (i5 : Std.U8)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U64) (blocks : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, blocks))
  | some s =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
    let s2 ← core.slice.Slice.fill core.clone.CloneU64 s1 0#u64
    let i6 ← r - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) plan.rounds i6
    let i7 := alloc.vec.Vec.len v
    let blocks1 := deref_mut_back s2
    let blocks2 ←
      bundle.send_bits_loop0_loop0 { start := 0#usize, «end» := i7 } 
        plan.steps plan.rounds store1 r points i4 i5 blocks1 s 0#usize
    let i8 ← lift (UScalar.cast .U8 i)
    let i9 ← i8 + 1#u8
    let factor ←
      bundle.indicator
        { n := i1, f := i2, holders := a, long := l, slots := i3 } s i9
    let sum1 ←
      bundle.send_bits_loop0_loop1 { start := 0#usize, «end» := i4 } i4 i5 w
        sum blocks2 factor
    ok (cont (iter1, sum1, blocks2))

/-- [seed_engine::bundle::send_bits]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.send_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (r : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i3 : Std.Usize)
  (points : Std.Usize) (i4 : Std.Usize) (i5 : Std.U8) (w : Std.Usize)
  (sum : alloc.vec.Vec Std.U64) (blocks : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sum1, blocks1) => bundle.send_bits_loop0.body i plan store1 r
      i1 i2 a l i3 points i4 i5 w iter1 sum1 blocks1)
    (iter, sum, blocks)

/-- [seed_engine::bundle::send_bits]: loop body 3:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.send_bits_loop1.body
  (points : Std.Usize) (w : Std.Usize) (sum : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * w
    let i1 ← c + 1#usize
    let i2 ← i1 * w
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        sum { start := i, «end» := i2 }
    let out1 ← wire.put_bits out s points
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::send_bits]: loop 3:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.send_bits_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (points : Std.Usize) (w : Std.Usize) (sum : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => bundle.send_bits_loop1.body points w sum iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::send_bits]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.send_bits
  (keys1 : keys.Keys) (plan : program.Plan) (store1 : store.Store)
  (r : Std.Usize) (view : Option (Array Std.U8 64#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let points ← program.Plan.bundle plan r program.Ring.Bit
  if points = 0#usize
  then ok out
  else
    let e ← keys.Terms.small keys1.terms
    let w ← core.num.Usize.div_ceil points 64#usize
    let i ← e.m * w
    let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    let i1 ← e.m * e.m
    let i2 ← i1 * w
    let blocks ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
    let (sum1, blocks1) ←
      bundle.send_bits_loop0 { start := 0#usize, «end» := keys1.terms.slots }
        keys1.me plan store1 r keys1.terms.n keys1.terms.f keys1.terms.holders
        keys1.terms.long keys1.terms.slots points e.m e.low w sum blocks
    let sum2 ←
      match view with
      | none => ok sum1
      | some view1 =>
        do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum1)
        let s1 ← bundle.cover keys1 r view1 points s
        ok (deref_mut_back s1)
    let out1 ←
      bundle.send_bits_loop1 { start := 0#usize, «end» := e.m } out points w
        sum2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) sum2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) blocks1
    ok out1

/-- [seed_engine::bundle::send]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.send
  (keys1 : keys.Keys) (plan : program.Plan) (store1 : store.Store)
  (r : Std.Usize) (view : Option (Array Std.U8 64#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← bundle.send_bits keys1 plan store1 r view out
  let out2 ←
    bundle.send_residues keys1 plan store1 (r, { short := false }) view out1
  bundle.send_residues keys1 plan store1 (r, { short := true }) view out2

/-- [seed_engine::bundle::add_bundle]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_bundle_loop.body
  (plan : program.Plan) (j : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U8) (w : Std.Usize) (values : alloc.vec.Vec Std.U32)
  (others : alloc.vec.Vec Std.U32) (planes : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : bundle.Slots) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bundle.Slots)
    bundle.Slots)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some s =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) «to».bits s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 := alloc.vec.Vec.deref planes
    let i5 ←
      keys.Terms.slot { n := i, f := i1, holders := a, long := l, slots := i2 }
        s
    let i6 ←
      small.Small.lagrange_at { m := i3, low := i4 } plan.parties.preparers j
        i5
    let s3 ← small.Small.add_scaled { m := i3, low := i4 } s1 s2 w i6
    let (v1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) «to».residues s
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s5 := alloc.vec.Vec.deref values
    let i7 ← fq.lagrange_at plan.parties.preparers j s
    let s6 ← bundle.Field.add_scaled { short := false } s4 s5 i7
    let (v2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) «to».short s
    let (s7, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v2)
    let s8 := alloc.vec.Vec.deref others
    let i8 ← fp.lagrange_at plan.parties.preparers j s
    let s9 ← bundle.Field.add_scaled { short := true } s7 s8 i8
    let v3 := deref_mut_back2 s9
    let v4 := index_mut_back2 v3
    let v5 := deref_mut_back1 s6
    let v6 := index_mut_back1 v5
    let v7 := deref_mut_back s3
    let v8 := index_mut_back v7
    ok (cont (iter1, { bits := v8, residues := v6, short := v4 }))

/-- [seed_engine::bundle::add_bundle]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_bundle_loop
  (plan : program.Plan) (iter : core.ops.range.Range Std.Usize) (j : Std.Usize)
  («to» : bundle.Slots) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U8) (w : Std.Usize) (values : alloc.vec.Vec Std.U32)
  (others : alloc.vec.Vec Std.U32) (planes : alloc.vec.Vec Std.U64) :
  Result bundle.Slots
  := do
  loop
    (fun (iter1, to1) => bundle.add_bundle_loop.body plan j i i1 a l i2 i3 i4 w
      values others planes iter1 to1)
    (iter, «to»)

/-- [seed_engine::bundle::add_bundle]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.add_bundle
  (plan : program.Plan) (j : Std.Usize) (message : Slice Std.U8)
  (sizes : Array Std.Usize 3#usize) («to» : bundle.Slots) :
  Result ((core.result.Result Unit Abort) × bundle.Slots)
  := do
  let e ← keys.Terms.small plan.terms
  let i ← Array.index_usize sizes 0#usize
  let i1 ← e.m * i
  let first ← i1 / 8#usize
  let i2 ← Array.index_usize sizes 0#usize
  let w ← core.num.Usize.div_ceil i2 64#usize
  let i3 ← Array.index_usize sizes 1#usize
  let i4 ← program.Ring.bytes program.Ring.Residue i3
  let second ← first + i4
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) message { start := first, «end» := second }
  let i5 ← Array.index_usize sizes 1#usize
  let r ← wire.take_residues s i5
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i6 ← Array.index_usize sizes 2#usize
    let i7 ← program.Ring.bytes program.Ring.Short i6
    let i8 ← second + i7
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := second, «end» := i8 }
    let i9 ← Array.index_usize sizes 2#usize
    let r1 ← fp.take s1 i9
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i10 ← e.m * w
      let planes ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i10
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
          { «end» := first }
      let i11 ← Array.index_usize sizes 0#usize
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut planes)
      let s4 ← bundle.read s2 i11 s3
      let planes1 := deref_mut_back s4
      let to1 ←
        bundle.add_bundle_loop plan
          { start := 0#usize, «end» := plan.terms.slots } j «to» plan.terms.n
          plan.terms.f plan.terms.holders plan.terms.long plan.terms.slots 
          e.m e.low w val val1 planes1
      ok (core.result.Result.Ok (), to1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, «to»)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, «to»)

/-- [seed_engine::bundle::add_bundles]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_bundles_loop.body
  (plan : program.Plan) (messages : Slice (alloc.vec.Vec Std.U8))
  (sizes : Array Std.Usize 3#usize) (iter : core.ops.range.Range Std.Usize)
  («to» : bundle.Slots) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bundle.Slots)
    ((core.result.Result Unit Abort) × bundle.Slots))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), «to»))
  | some j =>
    let v ← Slice.index_usize messages j
    let s := alloc.vec.Vec.deref v
    let (r, to1) ← bundle.add_bundle plan j s sizes «to»
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, to1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, to1))

/-- [seed_engine::bundle::add_bundles]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_bundles_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (messages : Slice (alloc.vec.Vec Std.U8)) (sizes : Array Std.Usize 3#usize)
  («to» : bundle.Slots) :
  Result ((core.result.Result Unit Abort) × bundle.Slots)
  := do
  loop
    (fun (iter1, to1) => bundle.add_bundles_loop.body plan messages sizes iter1
      to1)
    (iter, «to»)

/-- [seed_engine::bundle::add_bundles]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.add_bundles
  (plan : program.Plan) (messages : Slice (alloc.vec.Vec Std.U8))
  (sizes : Array Std.Usize 3#usize) («to» : bundle.Slots) :
  Result ((core.result.Result Unit Abort) × bundle.Slots)
  := do
  let i := Slice.len messages
  bundle.add_bundles_loop { start := 0#usize, «end» := i } plan messages sizes
    «to»

/-- [seed_engine::bundle::lanes_of]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.lanes_of_loop.body
  (planes : Slice Std.U64) (parts : alloc.vec.Vec (Array Std.Usize 4#usize))
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some k1 =>
    let part ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) parts k1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut words)
    let i ← Array.index_usize part 2#usize
    let i1 ← Array.index_usize part 0#usize
    let i2 ← i1 * w
    let i3 ← Array.index_usize part 0#usize
    let i4 ← i3 + 1#usize
    let i5 ← i4 * w
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) planes { start := i2, «end» := i5 }
    let i6 ← Array.index_usize part 1#usize
    let i7 ← Array.index_usize part 3#usize
    let s2 ← wire.copy_bits s i s1 i6 i7
    let words1 := deref_mut_back s2
    ok (cont (iter1, words1))

/-- [seed_engine::bundle::lanes_of]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.lanes_of_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (parts : alloc.vec.Vec (Array Std.Usize 4#usize)) (w : Std.Usize)
  (words : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words1) => bundle.lanes_of_loop.body planes parts w iter1
      words1)
    (iter, words)

/-- [seed_engine::bundle::lanes_of]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.lanes_of
  (planes : Slice Std.U64) («at» : Std.Usize) (count : Std.Usize)
  (points : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let parts ← bundle.runs «at» count points
  let w ← core.num.Usize.div_ceil points 64#usize
  let i ← core.num.Usize.div_ceil count 64#usize
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := alloc.vec.Vec.len parts
  bundle.lanes_of_loop { start := 0#usize, «end» := i1 } planes parts w words

/-- [seed_engine::bundle::reply]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.reply
  (step : program.Step) (slots : bundle.Slots) (points : Std.Usize)
  («at» : Slice (Array Std.Usize 3#usize)) :
  Result ((alloc.vec.Vec Std.U8) × (Slice (Array Std.Usize 3#usize)))
  := do
  match step.packed with
  | none => ok (alloc.vec.Vec.new Std.U8, «at»)
  | some s =>
    let b ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Bit
    if b
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U64)) slots.bits s
      let s1 := alloc.vec.Vec.deref v
      let a ← Slice.index_usize «at» s
      let i ← Array.index_usize a 0#usize
      let v1 ← bundle.lanes_of s1 i step.count points
      let s2 := alloc.vec.Vec.deref v1
      let out ← wire.put_bits (alloc.vec.Vec.new Std.U8) s2 step.count
      let a1 ← Slice.index_usize «at» s
      let i1 ← Array.index_usize a1 0#usize
      let i2 ← i1 + step.count
      let (a2, index_mut_back) ← Slice.index_mut_usize «at» s
      let a3 ← Array.update a2 0#usize i2
      let at1 := index_mut_back a3
      ok (out, at1)
    else
      let b1 ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Short
      if b1
      then
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) slots.short s
        let a ← Slice.index_usize «at» s
        let i ← Array.index_usize a 2#usize
        let a1 ← Slice.index_usize «at» s
        let i1 ← Array.index_usize a1 2#usize
        let i2 ← i1 + step.count
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U32) v { start := i, «end» := i2 }
        let out ← wire.put_values (alloc.vec.Vec.new Std.U8) s1 10#usize
        let a2 ← Slice.index_usize «at» s
        let i3 ← Array.index_usize a2 2#usize
        let i4 ← i3 + step.count
        let (a3, index_mut_back) ← Slice.index_mut_usize «at» s
        let a4 ← Array.update a3 2#usize i4
        let at1 := index_mut_back a4
        ok (out, at1)
      else
        let b2 ←
          program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring
            program.Ring.Residue
        if b2
        then
          let v ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U32)) slots.residues s
          let a ← Slice.index_usize «at» s
          let i ← Array.index_usize a 1#usize
          let a1 ← Slice.index_usize «at» s
          let i1 ← Array.index_usize a1 1#usize
          let i2 ← i1 + step.count
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U32) v { start := i, «end» := i2 }
          let out ← wire.put_values (alloc.vec.Vec.new Std.U8) s1 23#usize
          let a2 ← Slice.index_usize «at» s
          let i3 ← Array.index_usize a2 1#usize
          let i4 ← i3 + step.count
          let (a3, index_mut_back) ← Slice.index_mut_usize «at» s
          let a4 ← Array.update a3 1#usize i4
          let at1 := index_mut_back a4
          ok (out, at1)
        else ok (alloc.vec.Vec.new Std.U8, «at»)

/-- [seed_engine::bundle::open]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.open_loop.body
  (v : alloc.vec.Vec program.Step) (places : alloc.vec.Vec Std.Usize)
  (sizes : Array Std.Usize 3#usize) (slots : bundle.Slots)
  (iter : core.ops.range.Range Std.Usize)
  («at» : alloc.vec.Vec (Array Std.Usize 3#usize))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 3#usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i1
    let i2 ← Array.index_usize sizes 0#usize
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «at»)
    let (v1, s2) ← bundle.reply s slots i2 s1
    let out1 ← alloc.vec.Vec.push out v1
    let at1 := deref_mut_back s2
    ok (cont (iter1, at1, out1))

/-- [seed_engine::bundle::open]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.open_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (places : alloc.vec.Vec Std.Usize) (sizes : Array Std.Usize 3#usize)
  (slots : bundle.Slots) («at» : alloc.vec.Vec (Array Std.Usize 3#usize))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, at1, out1) => bundle.open_loop.body v places sizes slots iter1
      at1 out1)
    (iter, «at», out)

/-- [seed_engine::bundle::open]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.open
  (plan : program.Plan) (r : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← r - 1#usize
  let places ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) plan.rounds i
  let i1 ← program.Plan.bundle plan r program.Ring.Bit
  let i2 ← program.Plan.bundle plan r program.Ring.Residue
  let i3 ← program.Plan.bundle plan r program.Ring.Short
  let s ← keys.Terms.small plan.terms
  let i4 ← Array.index_usize (Array.make 3#usize [ i1, i2, i3 ]) 0#usize
  let i5 ← core.num.Usize.div_ceil i4 64#usize
  let i6 ← s.m * i5
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i6
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v
      plan.terms.slots
  let i7 ← Array.index_usize (Array.make 3#usize [ i1, i2, i3 ]) 1#usize
  let v2 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i7
  let v3 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32) v2
      plan.terms.slots
  let i8 ← Array.index_usize (Array.make 3#usize [ i1, i2, i3 ]) 2#usize
  let v4 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i8
  let v5 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32) v4
      plan.terms.slots
  let (r1, slots) ←
    bundle.add_bundles plan messages (Array.make 3#usize [ i1, i2, i3 ])
      { bits := v1, residues := v3, short := v5 }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a := Array.repeat 3#usize 0#usize
    let «at» ←
      alloc.vec.from_elem (core.clone.CloneArray 3#usize core.clone.CloneUsize)
        a plan.terms.slots
    let i9 := alloc.vec.Vec.len places
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i9
    let i10 := alloc.vec.Vec.len places
    let out1 ←
      bundle.open_loop { start := 0#usize, «end» := i10 } plan.steps places
        (Array.make 3#usize [ i1, i2, i3 ]) slots «at» out
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [seed_engine::bundle::ring_zeros]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_zeros_loop.body
  (e : small.Small) (x : Std.U8) («at» : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← gr.lift x
    let i1 ← Slice.index_usize «at» i
    let a1 ← gr.lift i1
    let a2 ← gr.sub a a1
    let out1 ← gr.mul e out a2
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::ring_zeros]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_zeros_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small) (x : Std.U8)
  («at» : Slice Std.U8) (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => bundle.ring_zeros_loop.body e x «at» iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::ring_zeros]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.ring_zeros
  (e : small.Small) (x : Std.U8) («at» : Slice Std.U8) :
  Result (Array Std.U64 8#usize)
  := do
  let i := Slice.len «at»
  bundle.ring_zeros_loop { start := 0#usize, «end» := i } e x «at» gr.ONE

/-- [seed_engine::bundle::other_slots]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.other_slots_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    if t != s
    then
      let i3 ←
        keys.Terms.slot
          { n := i, f := i1, holders := a, long := l, slots := i2 } t
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::bundle::other_slots]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.other_slots_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (s : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => bundle.other_slots_loop.body i i1 a l i2 s iter1
      out1)
    (iter, out)

/-- [seed_engine::bundle::other_slots]:
    Source: 'seed-engine/src/bundle.rs' -/
@[reducible]
def _root_.seed_engine.bundle.other_slots
  (terms1 : keys.Terms) (s : Std.Usize) : Result (alloc.vec.Vec Std.U8) := do
  bundle.other_slots_loop { start := 0#usize, «end» := terms1.slots } 
    terms1.n terms1.f terms1.holders terms1.long terms1.slots s
    (alloc.vec.Vec.new Std.U8)

/-- [seed_engine::bundle::ring_word]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_word_loop.body
  (e : small.Small) (off : Slice (Array Std.U64 8#usize)) (crew : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← crew >>> l
    let i1 ← lift (i &&& 1#u32)
    if i1 = 0#u32
    then
      let a ← Slice.index_usize off l
      let out1 ← gr.mul e out a
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::bundle::ring_word]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_word_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (off : Slice (Array Std.U64 8#usize)) (crew : Std.U32)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => bundle.ring_word_loop.body e off crew iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::ring_word]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.ring_word
  (e : small.Small) (on_slots : Array Std.U64 8#usize)
  (off : Slice (Array Std.U64 8#usize)) (crew : Std.U32) :
  Result (Array Std.U64 8#usize)
  := do
  let i := Slice.len off
  bundle.ring_word_loop { start := 0#usize, «end» := i } e off crew on_slots

/-- [seed_engine::bundle::add_ring_pad]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.add_ring_pad
  (e : small.Small) (sum : Slice Std.U64) (part : terms.Part)
  (weight : Array Std.U64 8#usize) :
  Result (Slice Std.U64)
  := do
  match part with
  | terms.Part.Bytes _ => ok sum
  | terms.Part.Values _ => ok sum
  | terms.Part.Wide w n =>
    let s := alloc.vec.Vec.deref w
    gr.add_scaled e sum s weight n
  | terms.Part.Primes _ => ok sum
  | terms.Part.Short _ => ok sum
  | terms.Part.Large _ => ok sum

/-- [seed_engine::bundle::add_ring_pads]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_ring_pads_loop.body
  (e : small.Small) (k1 : Std.Usize) (bundles : Slice (Std.Usize × Std.Usize))
  (weight : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (pads1 : pads.Pads) (sums : Slice (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pads.Pads × (Slice
    (alloc.vec.Vec Std.U64))) (pads.Pads × (Slice (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads1, sums))
  | some b =>
    let v ← Slice.index_usize sums b
    let i := alloc.vec.Vec.len v
    let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    let (i1, _) ← Slice.index_usize bundles b
    let (pads2, points) ← pads.Pads.add pads1 k1 (terms.Part.Wide v1 i1) true
    let (v2, index_mut_back) ← Slice.index_mut_usize sums b
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
    let s1 ← bundle.add_ring_pad e s points weight
    let v3 := deref_mut_back s1
    let s2 := index_mut_back v3
    ok (cont (iter1, pads2, s2))

/-- [seed_engine::bundle::add_ring_pads]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_ring_pads_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small) (pads1 : pads.Pads)
  (k1 : Std.Usize) (bundles : Slice (Std.Usize × Std.Usize))
  (weight : Array Std.U64 8#usize) (sums : Slice (alloc.vec.Vec Std.U64)) :
  Result (pads.Pads × (Slice (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, pads2, sums1) => bundle.add_ring_pads_loop.body e k1 bundles
      weight iter1 pads2 sums1)
    (iter, pads1, sums)

/-- [seed_engine::bundle::add_ring_pads]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.add_ring_pads
  (e : small.Small) (pads1 : pads.Pads) (k1 : Std.Usize)
  (bundles : Slice (Std.Usize × Std.Usize)) (weight : Array Std.U64 8#usize)
  (sums : Slice (alloc.vec.Vec Std.U64)) :
  Result (pads.Pads × (Slice (alloc.vec.Vec Std.U64)))
  := do
  let i := Slice.len bundles
  bundle.add_ring_pads_loop { start := 0#usize, «end» := i } e pads1 k1 bundles
    weight sums

/-- [seed_engine::bundle::ring_bytes]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_bytes_loop.body
  (e : small.Small) (bundles : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done len)
  | some b =>
    let (_, i) ← Slice.index_usize bundles b
    let i1 ← e.m * i
    let (i2, _) ← Slice.index_usize bundles b
    let i3 ← wire.bytes i1 i2
    let len1 ← len + i3
    ok (cont (iter1, len1))

/-- [seed_engine::bundle::ring_bytes]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (bundles : Slice (Std.Usize × Std.Usize)) (len : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len1) => bundle.ring_bytes_loop.body e bundles iter1 len1)
    (iter, len)

/-- [seed_engine::bundle::ring_bytes]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.ring_bytes
  (e : small.Small) (bundles : Slice (Std.Usize × Std.Usize)) :
  Result Std.Usize
  := do
  let i := Slice.len bundles
  bundle.ring_bytes_loop { start := 0#usize, «end» := i } e bundles 0#usize

/-- [seed_engine::bundle::ring_cover]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_cover_loop0.body
  (e : small.Small) (x : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (off : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some l =>
    let i ← lift (UScalar.cast .U8 l)
    let i1 ← i + 1#u8
    let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
    let a ← bundle.ring_zeros e x s
    let off1 ← alloc.vec.Vec.push off a
    ok (cont (iter1, off1))

/-- [seed_engine::bundle::ring_cover]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_cover_loop0
  (iter : core.ops.range.Range Std.Usize) (e : small.Small) (x : Std.U8)
  (off : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, off1) => bundle.ring_cover_loop0.body e x iter1 off1)
    (iter, off)

/-- [seed_engine::bundle::ring_cover]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_cover_loop1.body
  (iter : core.ops.range.Range Std.Usize) (order : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done order)
  | some i => let order1 ← alloc.vec.Vec.push order i
              ok (cont (iter1, order1))

/-- [seed_engine::bundle::ring_cover]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_cover_loop1
  (iter : core.ops.range.Range Std.Usize) (order : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, order1) => bundle.ring_cover_loop1.body iter1 order1)
    (iter, order)

/-- [seed_engine::bundle::ring_cover]: loop body 3:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_cover_loop2_loop0.body
  (v : alloc.vec.Vec Std.U32) (bundles : Slice (Std.Usize × Std.Usize))
  (e : small.Small) (on_slots : Array Std.U64 8#usize)
  (off : alloc.vec.Vec (Array Std.U64 8#usize)) (these : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (alloc.vec.Vec Std.U64)) (pads1 : pads.Pads) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64)) × pads.Pads) (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k1 =>
    let s := alloc.vec.Vec.deref off
    let i ← Slice.index_usize these k1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let weight ← bundle.ring_word e on_slots s i1
    let (pads2, sums1) ← bundle.add_ring_pads e pads1 k1 bundles weight sums
    ok (cont (iter1, sums1, pads2))

/-- [seed_engine::bundle::ring_cover]: loop 3:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_cover_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (bundles : Slice (Std.Usize × Std.Usize))
  (sums : Slice (alloc.vec.Vec Std.U64)) (e : small.Small)
  (on_slots : Array Std.U64 8#usize)
  (off : alloc.vec.Vec (Array Std.U64 8#usize)) (these : Slice Std.Usize)
  (pads1 : pads.Pads) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sums1, pads2) => bundle.ring_cover_loop2_loop0.body v bundles
      e on_slots off these iter1 sums1 pads2)
    (iter, sums, pads1)

/-- [seed_engine::bundle::ring_cover]: loop body 2:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_cover_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (i3 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : keys.Tag) (o : keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge) (r : Std.Usize)
  (view : Array Std.U8 64#usize) (bundles : Slice (Std.Usize × Std.Usize))
  (e : small.Small) (on_slots : Array Std.U64 8#usize) (len : Std.Usize)
  (order : alloc.vec.Vec Std.Usize)
  (off : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64))) (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done sums)
  | some first =>
    let i4 ← lanes.LANES * first
    let rest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.Usize) order { start := i4 }
    let i5 := Slice.len rest
    let these ←
      if i5 < lanes.LANES
      then ok rest
      else
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) rest
          { «end» := lanes.LANES }
    let pads1 ←
      pads.Pads.covers
        {
          terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
          me := i3,
          «name» := a1,
          pairs := v,
          sets := v1,
          seeds := v2,
          crews := v3,
          covers := v4,
          tag := t,
          origin := o,
          salt := a2,
          «seal» := o1
        } (Rust.toStr "seed-engine/cover-ring") these r view len
    let i6 := Slice.len these
    let sums1 ←
      bundle.ring_cover_loop2_loop0 { start := 0#usize, «end» := i6 } v3
        bundles sums e on_slots off these pads1
    ok (cont (iter1, sums1))

/-- [seed_engine::bundle::ring_cover]: loop 2:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_cover_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : keys.Tag) (o : keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (bundles : Slice (Std.Usize × Std.Usize))
  (sums : Slice (alloc.vec.Vec Std.U64)) (e : small.Small)
  (on_slots : Array Std.U64 8#usize) (len : Std.Usize)
  (order : alloc.vec.Vec Std.Usize)
  (off : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sums1) => bundle.ring_cover_loop2.body i i1 a l i2 i3 a1 v v1
      v2 v3 v4 t o a2 o1 r view bundles e on_slots len order off iter1 sums1)
    (iter, sums)

/-- [seed_engine::bundle::ring_cover]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.ring_cover
  (keys1 : keys.Keys) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (bundles : Slice (Std.Usize × Std.Usize))
  (sums : Slice (alloc.vec.Vec Std.U64)) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  let e ← keys.Terms.small keys1.terms
  let i ← lift (UScalar.cast .U8 keys1.me)
  let x ← i + 1#u8
  let v ← bundle.other_slots keys1.terms core.num.Usize.MAX
  let s := alloc.vec.Vec.deref v
  let on_slots ← bundle.ring_zeros e x s
  let len ← bundle.ring_bytes e bundles
  let off ←
    bundle.ring_cover_loop0 { start := 0#usize, «end» := keys1.terms.n } e x
      (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let i1 := alloc.vec.Vec.len keys1.crews
  let order ←
    bundle.ring_cover_loop1 { start := 0#usize, «end» := i1 }
      (alloc.vec.Vec.new Std.Usize)
  let i2 := alloc.vec.Vec.len order
  let i3 ← core.num.Usize.div_ceil i2 lanes.LANES
  bundle.ring_cover_loop2 { start := 0#usize, «end» := i3 } keys1.terms.n
    keys1.terms.f keys1.terms.holders keys1.terms.long keys1.terms.slots
    keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds keys1.crews
    keys1.covers keys1.tag keys1.origin keys1.salt keys1.seal r view bundles
    sums e on_slots len order off

/-- [seed_engine::bundle::add_blocks]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_blocks_loop.body
  (e : small.Small) (blocks : Slice Std.U64)
  (factors : Array (Array Std.U64 8#usize) 8#usize) (n : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some d =>
    let i ← d * len
    let i1 ← d + 1#usize
    let i2 ← i1 * len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) blocks { start := i, «end» := i2 }
    let a ← Array.index_usize factors d
    let sum1 ← gr.add_scaled e sum s a n
    ok (cont (iter1, sum1))

/-- [seed_engine::bundle::add_blocks]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_blocks_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (sum : Slice Std.U64) (blocks : Slice Std.U64)
  (factors : Array (Array Std.U64 8#usize) 8#usize) (n : Std.Usize)
  (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => bundle.add_blocks_loop.body e blocks factors n len
      iter1 sum1)
    (iter, sum)

/-- [seed_engine::bundle::add_blocks]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.add_blocks
  (e : small.Small) (sum : Slice Std.U64) (blocks : Slice Std.U64)
  (factors : Array (Array Std.U64 8#usize) 8#usize) (count : Std.Usize)
  (n : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let len := Slice.len sum
  bundle.add_blocks_loop { start := 0#usize, «end» := count } e sum blocks
    factors n len

/-- [seed_engine::bundle::lay_ring]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.lay_ring_loop0_loop0.body
  (x : Slice Std.U64) (m : Std.Usize) (count : Std.Usize) (points : Std.Usize)
  (part : Array Std.Usize 4#usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some c =>
    let i ← Array.index_usize part 0#usize
    let i1 ← i * m
    let i2 ← i1 + c
    let i3 ← i2 * points
    let i4 ← Array.index_usize part 1#usize
    let i5 ← i3 + i4
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) blocks
        { start := i5 }
    let i6 ← Array.index_usize part 3#usize
    let (into, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := i6 }
    let i7 ← c * count
    let i8 ← Array.index_usize part 2#usize
    let i9 ← i7 + i8
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i9 }
    let i10 ← Array.index_usize part 3#usize
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := i10 }
    let into1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 into s2
    let s3 := index_mut_back1 into1
    let blocks1 := index_mut_back s3
    ok (cont (iter1, blocks1))

/-- [seed_engine::bundle::lay_ring]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.lay_ring_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U64)
  (x : Slice Std.U64) (m : Std.Usize) (count : Std.Usize) (points : Std.Usize)
  (part : Array Std.Usize 4#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, blocks1) => bundle.lay_ring_loop0_loop0.body x m count points
      part iter1 blocks1)
    (iter, blocks)

/-- [seed_engine::bundle::lay_ring]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.lay_ring_loop0.body
  (x : Slice Std.U64) (m : Std.Usize) (count : Std.Usize) (points : Std.Usize)
  (parts : alloc.vec.Vec (Array Std.Usize 4#usize))
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some k1 =>
    let part ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) parts k1
    let blocks1 ←
      bundle.lay_ring_loop0_loop0 { start := 0#usize, «end» := m } blocks x m
        count points part
    ok (cont (iter1, blocks1))

/-- [seed_engine::bundle::lay_ring]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.lay_ring_loop0
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U64)
  (x : Slice Std.U64) (m : Std.Usize) (count : Std.Usize) (points : Std.Usize)
  (parts : alloc.vec.Vec (Array Std.Usize 4#usize)) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, blocks1) => bundle.lay_ring_loop0.body x m count points parts
      iter1 blocks1)
    (iter, blocks)

/-- [seed_engine::bundle::lay_ring]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.lay_ring
  (blocks : Slice Std.U64) (x : Slice Std.U64) (m : Std.Usize)
  («at» : Std.Usize) (count : Std.Usize) (points : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let parts ← bundle.runs «at» count points
  let i := alloc.vec.Vec.len parts
  bundle.lay_ring_loop0 { start := 0#usize, «end» := i } blocks x m count
    points parts

/-- [seed_engine::bundle::ring_blocks]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_blocks_loop.body
  (e : small.Small) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize)
  (s : Std.Usize) (n : Std.Usize) (points : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (blocks : Slice Std.U64) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store × (Slice
    Std.U64) × Std.Usize) (Std.Usize × store.Store × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», store1, blocks))
  | some i =>
    let i1 ← r - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i2
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        core.cmp.PartialEqUsize step.packed (some s)
    if b
    then
      let b1 ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring (program.Ring.Z n)
      if b1
      then
        let (x, store2) ← terms.ring_form e store1 step n
        let s1 := alloc.vec.Vec.deref x
        let blocks1 ← bundle.lay_ring blocks s1 e.m «at» step.count points
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes) x
        let at1 ← «at» + step.count
        ok (cont (iter1, store2, blocks1, at1))
      else ok (cont (iter1, store1, blocks, «at»))
    else ok (cont (iter1, store1, blocks, «at»))

/-- [seed_engine::bundle::ring_blocks]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_blocks_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (store1 : store.Store)
  (r : Std.Usize) (s : Std.Usize) (n : Std.Usize) (points : Std.Usize)
  (blocks : Slice Std.U64) («at» : Std.Usize) :
  Result (Std.Usize × store.Store × (Slice Std.U64))
  := do
  loop
    (fun (iter1, store2, blocks1, at1) => bundle.ring_blocks_loop.body e v v1 r
      s n points iter1 store2 blocks1 at1)
    (iter, store1, blocks, «at»)

/-- [seed_engine::bundle::ring_blocks]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.ring_blocks
  (e : small.Small) (plan : program.Plan) (store1 : store.Store)
  (p : (Std.Usize × Std.Usize)) (p1 : (Std.Usize × Std.Usize))
  (blocks : Slice Std.U64) :
  Result (Std.Usize × store.Store × (Slice Std.U64))
  := do
  let (r, s) := p
  let (n, points) := p1
  let i ← r - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) plan.rounds i
  let i1 := alloc.vec.Vec.len v
  bundle.ring_blocks_loop { start := 0#usize, «end» := i1 } e plan.steps
    plan.rounds store1 r s n points blocks 0#usize

/-- [seed_engine::bundle::ring_bundle]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_bundle_loop.body
  (i : Std.Usize) (i1 : Std.U8) (plan : program.Plan) (r : Std.Usize)
  (n : Std.Usize) (points : Std.Usize)
  (factors : Slice (Array (Array Std.U64 8#usize) 8#usize))
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (sum : alloc.vec.Vec Std.U64) (blocks : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store ×
    (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64)) (store.Store ×
    (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, sum, blocks))
  | some s =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
    let s2 ← core.slice.Slice.fill core.clone.CloneU64 s1 0#u64
    let blocks1 := deref_mut_back s2
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut blocks1)
    let (lanes1, store2, s4) ←
      bundle.ring_blocks { m := i, low := i1 } plan store1 (r, s) (n, points)
        s3
    let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sum)
    let blocks2 := deref_mut_back1 s4
    let s6 := alloc.vec.Vec.deref blocks2
    let a ← Slice.index_usize factors s
    let i2 ← lift (UScalar.cast_fromBool .Usize (lanes1 > 0#usize))
    let i3 ← i * i2
    let s7 ← bundle.add_blocks { m := i, low := i1 } s5 s6 a i3 n
    let sum1 := deref_mut_back2 s7
    ok (cont (iter1, store2, sum1, blocks2))

/-- [seed_engine::bundle::ring_bundle]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_bundle_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (plan : program.Plan) (store1 : store.Store) (r : Std.Usize) (n : Std.Usize)
  (points : Std.Usize)
  (factors : Slice (Array (Array Std.U64 8#usize) 8#usize))
  (sum : alloc.vec.Vec Std.U64) (blocks : alloc.vec.Vec Std.U64) :
  Result (store.Store × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, store2, sum1, blocks1) => bundle.ring_bundle_loop.body i i1
      plan r n points factors iter1 store2 sum1 blocks1)
    (iter, store1, sum, blocks)

/-- [seed_engine::bundle::ring_bundle]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.ring_bundle
  (e : small.Small) (plan : program.Plan) (store1 : store.Store)
  (r : Std.Usize) (p : (Std.Usize × Std.Usize))
  (factors : Slice (Array (Array Std.U64 8#usize) 8#usize)) :
  Result ((alloc.vec.Vec Std.U64) × store.Store)
  := do
  let (n, points) := p
  let i ← e.m * points
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 ← e.m * e.m
  let i2 ← i1 * points
  let blocks ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 := Slice.len factors
  let (store2, sum1, blocks1) ←
    bundle.ring_bundle_loop { start := 0#usize, «end» := i3 } e.m e.low plan
      store1 r n points factors sum blocks
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) blocks1
  ok (sum1, store2)

/-- [seed_engine::bundle::ring_factors]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_factors_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (i3 : Std.Usize) (e : small.Small)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (Array Std.U64 8#usize) 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U64 8#usize) 8#usize))) (alloc.vec.Vec (Array (Array Std.U64
    8#usize) 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let others ←
      bundle.other_slots
        { n := i, f := i1, holders := a, long := l, slots := i2 } s
    let i4 ←
      keys.Terms.slot { n := i, f := i1, holders := a, long := l, slots := i2 }
        s
    let s1 := alloc.vec.Vec.deref others
    let a1 ← bundle.ring_zeros e i4 s1
    let under ← gr.inverse e a1
    let i5 ← lift (UScalar.cast .U8 i3)
    let i6 ← i5 + 1#u8
    let s2 := alloc.vec.Vec.deref others
    let a2 ← bundle.ring_zeros e i6 s2
    let a3 ← gr.mul e a2 under
    let a4 ← gr.columns e a3
    let out1 ← alloc.vec.Vec.push out a4
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::ring_factors]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_factors_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (e : small.Small)
  (out : alloc.vec.Vec (Array (Array Std.U64 8#usize) 8#usize)) :
  Result (alloc.vec.Vec (Array (Array Std.U64 8#usize) 8#usize))
  := do
  loop
    (fun (iter1, out1) => bundle.ring_factors_loop.body i i1 a l i2 i3 e iter1
      out1)
    (iter, out)

/-- [seed_engine::bundle::ring_factors]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.ring_factors
  (keys1 : keys.Keys) :
  Result (alloc.vec.Vec (Array (Array Std.U64 8#usize) 8#usize))
  := do
  let e ← keys.Terms.small keys1.terms
  bundle.ring_factors_loop { start := 0#usize, «end» := keys1.terms.slots }
    keys1.terms.n keys1.terms.f keys1.terms.holders keys1.terms.long
    keys1.terms.slots keys1.me e (alloc.vec.Vec.new (Array (Array Std.U64
    8#usize) 8#usize))

/-- [seed_engine::bundle::send_these]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.send_these_loop0.body
  (plan : program.Plan) (r : Std.Usize)
  (bundles : Slice (Std.Usize × Std.Usize)) (e : small.Small)
  (factors : alloc.vec.Vec (Array (Array Std.U64 8#usize) 8#usize))
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) (store.Store × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, sums))
  | some b =>
    let p ← Slice.index_usize bundles b
    let s := alloc.vec.Vec.deref factors
    let (v, store2) ← bundle.ring_bundle e plan store1 r p s
    let sums1 ← alloc.vec.Vec.push sums v
    ok (cont (iter1, store2, sums1))

/-- [seed_engine::bundle::send_these]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.send_these_loop0
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (r : Std.Usize)
  (bundles : Slice (Std.Usize × Std.Usize)) (e : small.Small)
  (factors : alloc.vec.Vec (Array (Array Std.U64 8#usize) 8#usize))
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (store.Store × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, store2, sums1) => bundle.send_these_loop0.body plan r bundles
      e factors iter1 store2 sums1)
    (iter, store1, sums)

/-- [seed_engine::bundle::send_these]: loop body 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.send_these_loop1.body
  (bundles : Slice (Std.Usize × Std.Usize))
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) sums b
    let s := alloc.vec.Vec.deref v
    let (i, _) ← Slice.index_usize bundles b
    let out1 ← wire.put_wide out s i
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::send_these]: loop 1:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.send_these_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (bundles : Slice (Std.Usize × Std.Usize))
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => bundle.send_these_loop1.body bundles sums iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::send_these]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.send_these
  (keys1 : keys.Keys) (plan : program.Plan) (store1 : store.Store)
  (p : (Std.Usize × (Slice (Std.Usize × Std.Usize))))
  (view : Option (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (store.Store × (alloc.vec.Vec Std.U8))
  := do
  let (r, bundles) := p
  let e ← keys.Terms.small keys1.terms
  let factors ← bundle.ring_factors keys1
  let i := Slice.len bundles
  let (store2, sums) ←
    bundle.send_these_loop0 { start := 0#usize, «end» := i } plan store1 r
      bundles e factors (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
  let sums1 ←
    match view with
    | none => ok sums
    | some view1 =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
      let s1 ← bundle.ring_cover keys1 r view1 bundles s
      ok (deref_mut_back s1)
  let i1 := Slice.len bundles
  let out1 ←
    bundle.send_these_loop1 { start := 0#usize, «end» := i1 } out bundles sums1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) sums1
  ok (store2, out1)

/-- [seed_engine::bundle::send_rings]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.send_rings
  (keys1 : keys.Keys) (plan : program.Plan) (store1 : store.Store)
  (r : Std.Usize) (view : Option (Array Std.U8 64#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (store.Store × (alloc.vec.Vec Std.U8))
  := do
  let bundles ← program.Plan.ring_bundles plan r
  let b ← alloc.vec.Vec.is_empty Global bundles
  if b
  then ok (store1, out)
  else
    let s := alloc.vec.Vec.deref bundles
    bundle.send_these keys1 plan store1 (r, s) view out

/-- [seed_engine::bundle::ring_reply]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.ring_reply
  (step : program.Step) (n : Std.Usize) (slots : Slice (alloc.vec.Vec Std.U64))
  («at» : Slice Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.Usize) × (alloc.vec.Vec Std.U8))
  := do
  let b ←
    program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring (program.Ring.Z n)
  match step.packed with
  | none => ok («at», out)
  | some s =>
    if b
    then
      let v ← Slice.index_usize slots s
      let i ← Slice.index_usize «at» s
      let i1 ← Slice.index_usize «at» s
      let i2 ← i1 + step.count
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) v { start := i, «end» := i2 }
      let out1 ← wire.put_wide out s1 n
      let i3 ← Slice.index_usize «at» s
      let i4 ← i3 + step.count
      let at1 ← Slice.update «at» s i4
      ok (at1, out1)
    else ok («at», out)

/-- [seed_engine::bundle::add_ring]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_ring_loop.body
  (i : Std.Usize) (i1 : Std.U8) (n : Std.Usize)
  (weights : Slice (Array Std.U64 8#usize)) (planes : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (slots : Slice (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64))) (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let (v, index_mut_back) ← Slice.index_mut_usize slots s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 := alloc.vec.Vec.deref planes
    let a ← Slice.index_usize weights s
    let s3 ← gr.add_scaled { m := i, low := i1 } s1 s2 a n
    let v1 := deref_mut_back s3
    let s4 := index_mut_back v1
    ok (cont (iter1, s4))

/-- [seed_engine::bundle::add_ring]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_ring_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (n : Std.Usize) (weights : Slice (Array Std.U64 8#usize))
  (slots : Slice (alloc.vec.Vec Std.U64)) (planes : alloc.vec.Vec Std.U64) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, slots1) => bundle.add_ring_loop.body i i1 n weights planes
      iter1 slots1)
    (iter, slots)

/-- [seed_engine::bundle::add_ring]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.add_ring
  (e : small.Small) (part : Slice Std.U8) (p : (Std.Usize × Std.Usize))
  (weights : Slice (Array Std.U64 8#usize))
  (slots : Slice (alloc.vec.Vec Std.U64)) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (n, points) := p
  let i ← e.m * points
  let r ← wire.take_wide part i n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len slots
    let slots1 ←
      bundle.add_ring_loop { start := 0#usize, «end» := i1 } e.m e.low n
        weights slots val
    ok (core.result.Result.Ok (), slots1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, slots)

/-- [seed_engine::bundle::add_rings]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.add_rings_loop.body
  (i : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  («from» : Std.Usize) (n : Std.Usize) (points : Std.Usize)
  (weights : Slice (Array Std.U64 8#usize)) (i1 : Std.Usize) (i2 : Std.U8)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (slots : Slice (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64))) ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec
    Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), slots))
  | some j =>
    let v ← Slice.index_usize messages j
    let i3 ← «from» + len
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «from», «end» := i3 }
    let i4 ← j * i
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.U64
        8#usize)) weights { start := i4 }
    let (r, slots1) ←
      bundle.add_ring { m := i1, low := i2 } s (n, points) s1 slots
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, slots1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, slots1))

/-- [seed_engine::bundle::add_rings]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.add_rings_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (n : Std.Usize) (points : Std.Usize)
  (weights : Slice (Array Std.U64 8#usize))
  (slots : Slice (alloc.vec.Vec Std.U64)) (i1 : Std.Usize) (i2 : Std.U8)
  (len : Std.Usize) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, slots1) => bundle.add_rings_loop.body i messages «from» n
      points weights i1 i2 len iter1 slots1)
    (iter, slots)

/-- [seed_engine::bundle::add_rings]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.add_rings
  (terms1 : keys.Terms) (messages : Slice (alloc.vec.Vec Std.U8))
  («from» : Std.Usize) (p : (Std.Usize × Std.Usize))
  (weights : Slice (Array Std.U64 8#usize))
  (slots : Slice (alloc.vec.Vec Std.U64)) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (n, points) := p
  let e ← keys.Terms.small terms1
  let i ← e.m * points
  let len ← wire.bytes i n
  bundle.add_rings_loop { start := 0#usize, «end» := terms1.n } terms1.slots
    messages «from» n points weights slots e.m e.low len

/-- [seed_engine::bundle::open_ring]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.open_ring_loop.body
  (v : alloc.vec.Vec program.Step) (n : Std.Usize)
  (places : alloc.vec.Vec Std.Usize)
  (slots : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  («at» : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8)) × (alloc.vec.Vec Std.Usize)) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i1
    let s1 := alloc.vec.Vec.deref slots
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «at»)
    let (v1, index_mut_back) ← Slice.index_mut_usize out i
    let (s3, v2) ← bundle.ring_reply s n s1 s2 v1
    let at1 := deref_mut_back s3
    let s4 := index_mut_back v2
    ok (cont (iter1, s4, at1))

/-- [seed_engine::bundle::open_ring]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.open_ring_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (n : Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (places : alloc.vec.Vec Std.Usize)
  (slots : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  («at» : alloc.vec.Vec Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, at1) => bundle.open_ring_loop.body v n places slots
      iter1 out1 at1)
    (iter, out, «at»)

/-- [seed_engine::bundle::open_ring]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.open_ring
  (plan : program.Plan) (p : (Std.Usize × Std.Usize))
  (p1 : (Std.Usize × Std.Usize)) (weights : Slice (Array Std.U64 8#usize))
  (messages : Slice (alloc.vec.Vec Std.U8))
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (r, «from») := p
  let (n, points) := p1
  let i ← r - 1#usize
  let places ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) plan.rounds i
  let s ← keys.Terms.small plan.terms
  let i1 ← s.m * points
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let slots ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v
      plan.terms.slots
  let «at» ← alloc.vec.from_elem core.clone.CloneUsize 0#usize plan.terms.slots
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut slots)
  let (r1, s2) ← bundle.add_rings plan.terms messages «from» p1 weights s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i2 := alloc.vec.Vec.len places
    let slots1 := deref_mut_back s2
    let out1 ←
      bundle.open_ring_loop { start := 0#usize, «end» := i2 } plan.steps n out
        places slots1 «at»
    ok (core.result.Result.Ok (), out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r2, out)

/-- [seed_engine::bundle::ring_weights]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.ring_weights_loop.body
  (p : program.Parties) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (e : small.Small) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i3 =>
    let i4 ← i3 / i2
    let i5 ← i3 % i2
    let i6 ←
      keys.Terms.slot { n := i, f := i1, holders := a, long := l, slots := i2 }
        i5
    let a1 ← gr.lagrange e p.preparers i4 i6
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::ring_weights]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.ring_weights_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Parties) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize)) (e : small.Small) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1) => bundle.ring_weights_loop.body p i i1 a l i2 e iter1
      out1)
    (iter, out)

/-- [seed_engine::bundle::ring_weights]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.ring_weights
  (plan : program.Plan) : Result (alloc.vec.Vec (Array Std.U64 8#usize)) := do
  let e ← keys.Terms.small plan.terms
  let i ← plan.terms.n * plan.terms.slots
  bundle.ring_weights_loop { start := 0#usize, «end» := i } plan.parties
    plan.terms.n plan.terms.f plan.terms.holders plan.terms.long
    plan.terms.slots (alloc.vec.Vec.new (Array Std.U64 8#usize)) e

/-- [seed_engine::bundle::open_these]: loop body 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.open_these_loop.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (r : Std.Usize) (bundles : Slice (Std.Usize × Std.Usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) (e : small.Small)
  (weights : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize) («from» : Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Slice
    (alloc.vec.Vec Std.U8))) ((core.result.Result Unit Abort) × (Slice
    (alloc.vec.Vec Std.U8))))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (core.result.Result.Ok (), out))
  | some b2 =>
    let p1 ← Slice.index_usize bundles b2
    let s := alloc.vec.Vec.deref weights
    let (r1, out1) ←
      bundle.open_ring
        {
          terms := t,
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i,
          own_wires := i1,
          link := o,
          weighed := i2,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } (r, «from») p1 s messages out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (_, i3) ← Slice.index_usize bundles b2
      let i4 ← e.m * i3
      let (i5, _) ← Slice.index_usize bundles b2
      let i6 ← wire.bytes i4 i5
      let from1 ← «from» + i6
      ok (cont (iter1, from1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r2, out1))

/-- [seed_engine::bundle::open_these]: loop 0:
    Source: 'seed-engine/src/bundle.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.open_these_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (r : Std.Usize) (bundles : Slice (Std.Usize × Std.Usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U8)) (e : small.Small)
  (weights : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, from1, out1) => bundle.open_these_loop.body t p v v1 v2 v3 v4
      v5 v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 r bundles messages e weights
      iter1 from1 out1)
    (iter, «from», out)

/-- [seed_engine::bundle::open_these]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.open_these
  (plan : program.Plan) (r : Std.Usize)
  (bundles : Slice (Std.Usize × Std.Usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let e ← keys.Terms.small plan.terms
  let weights ← bundle.ring_weights plan
  let i := Slice.len bundles
  bundle.open_these_loop { start := 0#usize, «end» := i } plan.terms
    plan.parties plan.nodes plan.steps plan.publics plan.lines plan.regions
    plan.ties plan.numbers plan.factors plan.factors_ready plan.own_wires
    plan.link plan.weighed plan.folds plan.run plan.checks plan.covered
    plan.rounds plan.firm plan.seals r bundles messages «from» out e weights

/-- [seed_engine::bundle::open_rings]:
    Source: 'seed-engine/src/bundle.rs' -/
def _root_.seed_engine.bundle.open_rings
  (plan : program.Plan) (r : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let bundles ← program.Plan.ring_bundles plan r
  let b ← alloc.vec.Vec.is_empty Global bundles
  if b
  then ok (core.result.Result.Ok (), out)
  else
    let s := alloc.vec.Vec.deref bundles
    bundle.open_these plan r s messages «from» out

end seed_engine
