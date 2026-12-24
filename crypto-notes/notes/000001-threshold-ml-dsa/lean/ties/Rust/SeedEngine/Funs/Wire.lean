-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.Fq
import Rust.SeedEngine.Funs.Lanes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::wire::bytes]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.bytes (count : Std.Usize) (bits : Std.Usize) : Result Std.Usize := do
  let i ← count * bits
  core.num.Usize.div_ceil i 8#usize

/-- [seed_engine::wire::put_wide]: loop body 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.put_wide_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) («have» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize)
    ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize))
  := do
  if «have» >= 8#usize
  then
    let i ← lift (UScalar.cast .U8 held)
    let out1 ← alloc.vec.Vec.push out i
    let held1 ← held >>> 8#i32
    let have1 ← «have» - 8#usize
    ok (cont (out1, held1, have1))
  else ok (done (out, held, «have»))

/-- [seed_engine::wire::put_wide]: loop 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.put_wide_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) («have» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize)
  := do
  loop
    (fun (out1, held1, have1) => wire.put_wide_loop0_loop0.body out1 held1
      have1)
    (out, held, «have»)

/-- [seed_engine::wire::put_wide]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.put_wide_loop0.body
  (values : Slice Std.U64) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (held : Std.U64) («have» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U64 × Std.Usize) ((alloc.vec.Vec Std.U8) × Std.U64 ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held, «have»))
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← 1#u64 <<< bits
    let i3 ← i2 - 1#u64
    let i4 ← lift (i1 &&& i3)
    let i5 ← i4 <<< «have»
    let held1 ← lift (held ||| i5)
    let have1 ← «have» + bits
    let (out1, held2, have2) ← wire.put_wide_loop0_loop0 out held1 have1
    ok (cont (iter1, out1, held2, have2))

/-- [seed_engine::wire::put_wide]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.put_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice Std.U64) (bits : Std.Usize) (held : Std.U64)
  («have» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize)
  := do
  loop
    (fun (iter1, out1, held1, have1) => wire.put_wide_loop0.body values bits
      iter1 out1 held1 have1)
    (iter, out, held, «have»)

/-- [seed_engine::wire::put_wide]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.put_wide
  (out : alloc.vec.Vec Std.U8) (values : Slice Std.U64) (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let i1 ← wire.bytes i bits
  let out1 ← alloc.vec.Vec.reserve Global out i1
  let i2 := Slice.len values
  let (out2, held, «have») ←
    wire.put_wide_loop0 { start := 0#usize, «end» := i2 } out1 values bits
      0#u64 0#usize
  if «have» > 0#usize
  then let i3 ← lift (UScalar.cast .U8 held)
       alloc.vec.Vec.push out2 i3
  else ok out2

/-- [seed_engine::wire::take_wide]: loop body 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.take_wide_loop0_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize × Std.Usize) (Std.U64 × Std.Usize ×
    Std.Usize))
  := do
  if «have» < bits
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< «have»
    let held1 ← lift (held ||| i2)
    let have1 ← «have» + 8#usize
    let at1 ← «at» + 1#usize
    ok (cont (held1, have1, at1))
  else ok (done (held, «have», «at»))

/-- [seed_engine::wire::take_wide]: loop 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.take_wide_loop0_loop0
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (Std.U64 × Std.Usize × Std.Usize)
  := do
  loop
    (fun (held1, have1, at1) => wire.take_wide_loop0_loop0.body b bits held1
      have1 at1)
    (held, «have», «at»)

/-- [seed_engine::wire::take_wide]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.take_wide_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.U64 × Std.Usize × Std.Usize) ((alloc.vec.Vec Std.U64) ×
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held))
  | some _ =>
    let (held1, have1, at1) ←
      wire.take_wide_loop0_loop0 b bits held «have» «at»
    let i ← 1#u64 <<< bits
    let i1 ← i - 1#u64
    let i2 ← lift (held1 &&& i1)
    let out1 ← alloc.vec.Vec.push out i2
    let held2 ← held1 >>> bits
    let have2 ← have1 - bits
    ok (cont (iter1, out1, held2, have2, at1))

/-- [seed_engine::wire::take_wide]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.take_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (bits : Std.Usize)
  (out : alloc.vec.Vec Std.U64) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × Std.U64)
  := do
  loop
    (fun (iter1, out1, held1, have1, at1) => wire.take_wide_loop0.body b bits
      iter1 out1 held1 have1 at1)
    (iter, out, held, «have», «at»)

/-- [seed_engine::wire::take_wide]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.take_wide
  (b : Slice Std.U8) (count : Std.Usize) (bits : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let i := Slice.len b
  let i1 ← wire.bytes count bits
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let out := alloc.vec.Vec.with_capacity Std.U64 count
    let (out1, held) ←
      wire.take_wide_loop0 { start := 0#usize, «end» := count } b bits out
        0#u64 0#usize 0#usize
    if held = 0#u64
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [seed_engine::wire::add_wide]: loop body 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.add_wide_loop0_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize × Std.Usize) (Std.U64 × Std.Usize ×
    Std.Usize))
  := do
  if «have» < bits
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< «have»
    let held1 ← lift (held ||| i2)
    let have1 ← «have» + 8#usize
    let at1 ← «at» + 1#usize
    ok (cont (held1, have1, at1))
  else ok (done (held, «have», «at»))

/-- [seed_engine::wire::add_wide]: loop 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.add_wide_loop0_loop0
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (Std.U64 × Std.Usize × Std.Usize)
  := do
  loop
    (fun (held1, have1, at1) => wire.add_wide_loop0_loop0.body b bits held1
      have1 at1)
    (held, «have», «at»)

/-- [seed_engine::wire::add_wide]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.add_wide_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (sign : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (held : Std.U64)
  («have» : Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.U64 × Std.Usize × Std.Usize) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (held1, have1, at1) ← wire.add_wide_loop0_loop0 b bits held «have» «at»
    let i1 ← Slice.index_usize x i
    let i2 ← 1#u64 <<< bits
    let i3 ← i2 - 1#u64
    let i4 ← lift (held1 &&& i3)
    let i5 ← lift (core.num.U64.wrapping_mul i4 sign)
    let i6 ← lift (core.num.U64.wrapping_add i1 i5)
    let s ← Slice.update x i i6
    let held2 ← held1 >>> bits
    let have2 ← have1 - bits
    ok (cont (iter1, s, held2, have2, at1))

/-- [seed_engine::wire::add_wide]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.add_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) (sign : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1, held1, have1, at1) => wire.add_wide_loop0.body b bits sign
      iter1 x1 held1 have1 at1)
    (iter, x, held, «have», «at»)

/-- [seed_engine::wire::add_wide]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.add_wide
  (x : Slice Std.U64) (b : Slice Std.U8) (bits : Std.Usize) (add : Bool) :
  Result (Slice Std.U64)
  := do
  let sign ← if add
             then ok 1#u64
             else ok core.num.U64.MAX
  let i := Slice.len x
  wire.add_wide_loop0 { start := 0#usize, «end» := i } x b bits 0#u64 0#usize
    0#usize sign

/-- [seed_engine::wire::put_bits]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.put_bits_loop0.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize words i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [seed_engine::wire::put_bits]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.put_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (words : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => wire.put_bits_loop0.body words iter1 out1)
    (iter, out)

/-- [seed_engine::wire::put_bits]: loop body 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.put_bits_loop1.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← Slice.index_usize words i1
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U8 i5)
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1))

/-- [seed_engine::wire::put_bits]: loop 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.put_bits_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (words : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => wire.put_bits_loop1.body words iter1 out1)
    (iter, out)

/-- [seed_engine::wire::put_bits]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.put_bits
  (out : alloc.vec.Vec Std.U8) (words : Slice Std.U64) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← count / 64#usize
  let out1 ← wire.put_bits_loop0 { start := 0#usize, «end» := i } out words
  let i1 ← count / 64#usize
  let i2 ← 8#usize * i1
  let i3 ← core.num.Usize.div_ceil count 8#usize
  wire.put_bits_loop1 { start := i2, «end» := i3 } out1 words

/-- [seed_engine::wire::take_bits]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.take_bits_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lanes.word b i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i1
    ok (cont (iter1, out1))

/-- [seed_engine::wire::take_bits]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.take_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => wire.take_bits_loop0.body b iter1 out1)
    (iter, out)

/-- [seed_engine::wire::take_bits]: loop body 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.take_bits_loop1.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i6
    let i8 ← lift (i7 ||| i5)
    let out1 := index_mut_back i8
    ok (cont (iter1, out1))

/-- [seed_engine::wire::take_bits]: loop 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.take_bits_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => wire.take_bits_loop1.body b iter1 out1)
    (iter, out)

/-- [seed_engine::wire::take_bits]: loop body 2:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.take_bits_loop2.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lanes.word b i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i1
    ok (cont (iter1, out1))

/-- [seed_engine::wire::take_bits]: loop 2:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.take_bits_loop2
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => wire.take_bits_loop2.body b iter1 out1)
    (iter, out)

/-- [seed_engine::wire::take_bits]: loop body 3:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.take_bits_loop3.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i6
    let i8 ← lift (i7 ||| i5)
    let out1 := index_mut_back i8
    ok (cont (iter1, out1))

/-- [seed_engine::wire::take_bits]: loop 3:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.take_bits_loop3
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => wire.take_bits_loop3.body b iter1 out1)
    (iter, out)

/-- [seed_engine::wire::take_bits]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.take_bits
  (b : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let i := Slice.len b
  let i1 ← core.num.Usize.div_ceil count 8#usize
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let b1 ← core.num.Usize.is_multiple_of count 8#usize
    if b1
    then
      let i2 ← core.num.Usize.div_ceil count 64#usize
      let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
      let i3 := Slice.len b
      let i4 ← i3 / 8#usize
      let out1 ← wire.take_bits_loop0 { start := 0#usize, «end» := i4 } b out
      let i5 := Slice.len b
      let i6 ← i5 / 8#usize
      let i7 ← 8#usize * i6
      let i8 := Slice.len b
      let out2 ← wire.take_bits_loop1 { start := i7, «end» := i8 } b out1
      ok (core.result.Result.Ok out2)
    else
      let i2 ← count / 8#usize
      let i3 ← Slice.index_usize b i2
      let i4 ← count % 8#usize
      let i5 ← i3 >>> i4
      if i5 != 0#u8
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i6 ← core.num.Usize.div_ceil count 64#usize
        let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i6
        let i7 := Slice.len b
        let i8 ← i7 / 8#usize
        let out1 ← wire.take_bits_loop2 { start := 0#usize, «end» := i8 } b out
        let i9 := Slice.len b
        let i10 ← i9 / 8#usize
        let i11 ← 8#usize * i10
        let i12 := Slice.len b
        let out2 ← wire.take_bits_loop3 { start := i11, «end» := i12 } b out1
        ok (core.result.Result.Ok out2)

/-- [seed_engine::wire::put_values]: loop body 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.put_values_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) («have» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize)
    ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize))
  := do
  if «have» >= 8#usize
  then
    let i ← lift (UScalar.cast .U8 held)
    let out1 ← alloc.vec.Vec.push out i
    let held1 ← held >>> 8#i32
    let have1 ← «have» - 8#usize
    ok (cont (out1, held1, have1))
  else ok (done (out, held, «have»))

/-- [seed_engine::wire::put_values]: loop 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.put_values_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) («have» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize)
  := do
  loop
    (fun (out1, held1, have1) => wire.put_values_loop0_loop0.body out1 held1
      have1)
    (out, held, «have»)

/-- [seed_engine::wire::put_values]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.put_values_loop0.body
  (values : Slice Std.U32) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (held : Std.U64) («have» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U64 × Std.Usize) ((alloc.vec.Vec Std.U8) × Std.U64 ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held, «have»))
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< «have»
    let held1 ← lift (held ||| i3)
    let have1 ← «have» + bits
    let (out1, held2, have2) ← wire.put_values_loop0_loop0 out held1 have1
    ok (cont (iter1, out1, held2, have2))

/-- [seed_engine::wire::put_values]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.put_values_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice Std.U32) (bits : Std.Usize) (held : Std.U64)
  («have» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.Usize)
  := do
  loop
    (fun (iter1, out1, held1, have1) => wire.put_values_loop0.body values bits
      iter1 out1 held1 have1)
    (iter, out, held, «have»)

/-- [seed_engine::wire::put_values]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.put_values
  (out : alloc.vec.Vec Std.U8) (values : Slice Std.U32) (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let (out1, held, «have») ←
    wire.put_values_loop0 { start := 0#usize, «end» := i } out values bits
      0#u64 0#usize
  if «have» > 0#usize
  then let i1 ← lift (UScalar.cast .U8 held)
       alloc.vec.Vec.push out1 i1
  else ok out1

/-- [seed_engine::wire::take_values]: loop body 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.take_values_loop0_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize × Std.Usize) (Std.U64 × Std.Usize ×
    Std.Usize))
  := do
  if «have» < bits
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< «have»
    let held1 ← lift (held ||| i2)
    let at1 ← «at» + 1#usize
    let have1 ← «have» + 8#usize
    ok (cont (held1, have1, at1))
  else ok (done (held, «have», «at»))

/-- [seed_engine::wire::take_values]: loop 1:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.take_values_loop0_loop0
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (Std.U64 × Std.Usize × Std.Usize)
  := do
  loop
    (fun (held1, have1, at1) => wire.take_values_loop0_loop0.body b bits held1
      have1 at1)
    (held, «have», «at»)

/-- [seed_engine::wire::take_values]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.take_values_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U64 × Std.Usize × Std.Usize) ((alloc.vec.Vec Std.U32) ×
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held))
  | some _ =>
    let (held1, have1, at1) ←
      wire.take_values_loop0_loop0 b bits held «have» «at»
    let i ← 1#u64 <<< bits
    let i1 ← i - 1#u64
    let i2 ← lift (held1 &&& i1)
    let i3 ← lift (UScalar.cast .U32 i2)
    let out1 ← alloc.vec.Vec.push out i3
    let held2 ← held1 >>> bits
    let have2 ← have1 - bits
    ok (cont (iter1, out1, held2, have2, at1))

/-- [seed_engine::wire::take_values]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.take_values_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (bits : Std.Usize)
  (out : alloc.vec.Vec Std.U32) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × Std.U64)
  := do
  loop
    (fun (iter1, out1, held1, have1, at1) => wire.take_values_loop0.body b bits
      iter1 out1 held1 have1 at1)
    (iter, out, held, «have», «at»)

/-- [seed_engine::wire::take_values]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.take_values
  (b : Slice Std.U8) (count : Std.Usize) (bits : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let i := Slice.len b
  let i1 ← wire.bytes count bits
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let out := alloc.vec.Vec.with_capacity Std.U32 count
    let (out1, held) ←
      wire.take_values_loop0 { start := 0#usize, «end» := count } b bits out
        0#u64 0#usize 0#usize
    if held != 0#u64
    then ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Ok out1)

/-- [seed_engine::wire::take_residues]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.take_residues_loop.body
  (out : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  («over» : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    ok (cont (iter1, «over» || (i1 >= mldsa.ring.Q)))

/-- [seed_engine::wire::take_residues]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.take_residues_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  («over» : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, over1) => wire.take_residues_loop.body out iter1 over1)
    (iter, «over»)

/-- [seed_engine::wire::take_residues]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.take_residues
  (b : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let r ← wire.take_values b count 23#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let «over» ←
      wire.take_residues_loop { start := 0#usize, «end» := count } val false
    if «over»
    then ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual

/-- [seed_engine::wire::put_f]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.put_f
  (out : alloc.vec.Vec Std.U8) (x : fq.F) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice x)
  wire.put_values out s 23#usize

/-- [seed_engine::wire::take_f]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.take_f
  (b : Slice Std.U8) : Result (core.result.Result fq.F Abort) := do
  let r ← wire.take_residues b fq.DEGREE
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := fq.F.ZERO
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let s1 := alloc.vec.Vec.deref val
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    ok (core.result.Result.Ok a1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      fq.F (core.convert.FromSame Abort) residual

/-- [seed_engine::wire::put_ring]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.put_ring_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← fq.DEGREE * i
    let i2 ← i + 1#usize
    let i3 ← fq.DEGREE * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := i1, «end» := i3 }
    let out1 ← wire.put_values out s 23#usize
    ok (cont (iter1, out1))

/-- [seed_engine::wire::put_ring]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.put_ring_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => wire.put_ring_loop.body values iter1 out1)
    (iter, out)

/-- [seed_engine::wire::put_ring]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.put_ring
  (out : alloc.vec.Vec Std.U8) (values : Slice Std.U32) (whole : Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if whole
  then
    let i := Slice.len values
    let i1 ← i / fq.DEGREE
    wire.put_ring_loop { start := 0#usize, «end» := i1 } out values
  else wire.put_values out values 23#usize

/-- [seed_engine::wire::take_ring]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.take_ring_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (core.result.Result (alloc.vec.Vec Std.U32) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← i + 1#usize
    let i3 ← 32#usize * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let r ← wire.take_residues s fq.DEGREE
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s1
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual
      ok (done r1)

/-- [seed_engine::wire::take_ring]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.take_ring_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U32) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  loop
    (fun (iter1, out1) => wire.take_ring_loop.body b iter1 out1)
    (iter, out)

/-- [seed_engine::wire::take_ring]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.take_ring
  (b : Slice Std.U8) (whole : Bool) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  if whole
  then
    let i := Slice.len b
    let i1 ← 32#usize * count
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 ← fq.DEGREE * count
      let out := alloc.vec.Vec.with_capacity Std.U32 i2
      wire.take_ring_loop { start := 0#usize, «end» := count } b out
  else wire.take_residues b count

/-- [seed_engine::wire::copy_bits]: loop body 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop_body]
def _root_.seed_engine.wire.copy_bits_loop.body
  («to» : Std.Usize) (source : Slice Std.U64) («from» : Std.Usize)
  (len : Std.Usize) (target : Slice Std.U64) (done1 : Std.Usize) :
  Result (ControlFlow ((Slice Std.U64) × Std.Usize) (Slice Std.U64))
  := do
  if done1 < len
  then
    let a ← «from» + done1
    let b ← «to» + done1
    let i ← b % 64#usize
    let room ← 64#usize - i
    let i1 ← len - done1
    let take ← if i1 < room
               then len - done1
               else ok room
    let i2 ← a / 64#usize
    let i3 ← Slice.index_usize source i2
    let i4 ← a % 64#usize
    let x ← i3 >>> i4
    let i5 ← a % 64#usize
    let i6 ← i5 + take
    let x1 ←
      if i6 > 64#usize
      then
        do
        let i7 ← a / 64#usize
        let i8 ← i7 + 1#usize
        let i9 ← Slice.index_usize source i8
        let i10 ← a % 64#usize
        let i11 ← 64#usize - i10
        let i12 ← i9 <<< i11
        ok (x ||| i12)
      else ok x
    let x2 ←
      if take < 64#usize
      then do
           let i7 ← 1#u64 <<< take
           let i8 ← i7 - 1#u64
           ok (x1 &&& i8)
      else ok x1
    let i7 ← b % 64#usize
    let i8 ← x2 <<< i7
    let i9 ← b / 64#usize
    let i10 ← Slice.index_usize target i9
    let i11 ← lift (i10 ||| i8)
    let s ← Slice.update target i9 i11
    let done2 ← done1 + take
    ok (cont (s, done2))
  else ok (done target)

/-- [seed_engine::wire::copy_bits]: loop 0:
    Source: 'seed-engine/src/wire.rs' -/
@[rust_loop]
def _root_.seed_engine.wire.copy_bits_loop
  (target : Slice Std.U64) («to» : Std.Usize) (source : Slice Std.U64)
  («from» : Std.Usize) (len : Std.Usize) (done1 : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (target1, done2) => wire.copy_bits_loop.body «to» source «from» len
      target1 done2)
    (target, done1)

/-- [seed_engine::wire::copy_bits]:
    Source: 'seed-engine/src/wire.rs' -/
def _root_.seed_engine.wire.copy_bits
  (target : Slice Std.U64) («to» : Std.Usize) (source : Slice Std.U64)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let b ← core.num.Usize.is_multiple_of «from» 64#usize
  let (target1, done1) ←
    if b
    then
      do
      let b1 ← core.num.Usize.is_multiple_of «to» 64#usize
      if b1
      then
        let i ← len % 64#usize
        let done2 ← len - i
        let i1 ← «to» / 64#usize
        let i2 ← «to» + done2
        let i3 ← i2 / 64#usize
        let (s, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) target
            { start := i1, «end» := i3 }
        let i4 ← «from» / 64#usize
        let i5 ← «from» + done2
        let i6 ← i5 / 64#usize
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) source
            { start := i4, «end» := i6 }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
        let target2 := index_mut_back s2
        ok (target2, done2)
      else ok (target, 0#usize)
    else ok (target, 0#usize)
  wire.copy_bits_loop target1 «to» source «from» len done1

end seed_engine
