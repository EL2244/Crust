-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.CappedWipe
import Rust.RimeEarned.Funs.Params
import Rust.RimeEarned.Funs.ZeroizeSrcLib
import Rust.Std.Extra.IsqrtWords
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pack::digits]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.digits_loop.body
  (b : Slice Std.U8) (modulus : Std.U32) (n : Std.Usize) (top : Std.U32)
  (inverse : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × Std.Usize) ((capped.wipe.Wiped (alloc.vec.Vec
    Std.U8)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some x =>
    let i ← Slice.index_usize b x
    let byte ← lift (core.convert.num.FromU32U8.from i)
    let i1 ← lift (core.num.U32.wrapping_mul byte inverse)
    let i2 ← i1 >>> 16#i32
    let i3 ← lift (core.num.U32.wrapping_mul i2 modulus)
    let i4 ← lift (core.num.U32.wrapping_sub byte i3)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out «at»
    let i5 ← lift (UScalar.cast .U8 i4)
    let i6 ← lift (core.num.U32.wrapping_sub byte top)
    let i7 ← i6 >>> 31#i32
    let i8 ← ct.open core.marker.CopyU32 i7
    let kept ← lift (UScalar.cast .Usize i8)
    let i9 ← lift (core.convert.num.FromUsizeBool.from («at» < n))
    let i10 ← lift (kept &&& i9)
    let at1 ← «at» + i10
    let v := index_mut_back i5
    ok (cont (iter1, v, at1))

/-- [rime_earned::pack::digits]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.digits_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (modulus : Std.U32) (n : Std.Usize) (top : Std.U32) (inverse : Std.U32)
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec Std.U8)) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => pack.digits_loop.body b modulus n top inverse
      iter1 out1 at1)
    (iter, out, «at»)

/-- [rime_earned::pack::digits]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.digits
  (b : Slice Std.U8) (modulus : Std.U32) (n : Std.Usize) :
  Result (Option (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let i ← 256#u32 / modulus
  let top ← i * modulus
  let i1 ← 65536#u32 / modulus
  let inverse ← i1 + 1#u32
  let i2 ← n + 1#usize
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 := Slice.len b
  let (out1, «at») ←
    pack.digits_loop { start := 0#usize, «end» := i3 } b modulus n top inverse
      out 0#usize
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) out1
      n
  let v1 := index_mut_back 0#u8
  let v2 ← alloc.vec.Vec.truncate Global v1 n
  if «at» = n
  then ok (some v2)
  else ok none

/-- [rime_earned::pack::room]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.room (modulus : Std.U32) (n : Std.Usize) : Result Std.Usize := do
  let i ← 256#usize * n
  let i1 ← 256#u32 / modulus
  let i2 ← i1 * modulus
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← i / i3
  let i5 ← core.num.Usize.isqrt n
  let i6 ← 8#usize * i5
  let i7 ← i4 + i6
  i7 + 64#usize

/-- [rime_earned::pack::join]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.join
  (a : Slice Std.U8) (b : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b

/-- [rime_earned::pack::bits_len]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.bits_len (k : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil k 8#usize

/-- [rime_earned::pack::put_bits]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.put_bits_loop.body
  (bits : Slice Bool) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let b ← Slice.index_usize bits j
    let i ← lift (core.convert.num.FromU8Bool.from b)
    let i1 ← j % 8#usize
    let i2 ← i <<< i1
    let i3 ← j / 8#usize
    let i4 ← «at» + i3
    let (i5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i4
    let i6 ← lift (i5 ||| i2)
    let out1 := index_mut_back i6
    ok (cont (iter1, out1))

/-- [rime_earned::pack::put_bits]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.put_bits_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (bits : Slice Bool) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pack.put_bits_loop.body bits «at» iter1 out1)
    (iter, out)

/-- [rime_earned::pack::put_bits]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.put_bits
  (out : alloc.vec.Vec Std.U8) (bits : Slice Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let «at» := alloc.vec.Vec.len out
  let i := Slice.len bits
  let i1 ← pack.bits_len i
  let i2 ← «at» + i1
  let out1 ← alloc.vec.Vec.resize core.clone.CloneU8 out i2 0#u8
  let i3 := Slice.len bits
  pack.put_bits_loop { start := 0#usize, «end» := i3 } out1 bits «at»

/-- [rime_earned::pack::take_bits]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.take_bits_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j / 8#usize
    let i1 ← Slice.index_usize b i
    let i2 ← j % 8#usize
    let i3 ← i1 >>> i2
    let i4 ← lift (i3 &&& 1#u8)
    let out1 ← alloc.vec.Vec.push out (i4 = 1#u8)
    ok (cont (iter1, out1))

/-- [rime_earned::pack::take_bits]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.take_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, out1) => pack.take_bits_loop0.body b iter1 out1)
    (iter, out)

/-- [rime_earned::pack::take_bits]: loop body 1:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.take_bits_loop1.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j / 8#usize
    let i1 ← Slice.index_usize b i
    let i2 ← j % 8#usize
    let i3 ← i1 >>> i2
    let i4 ← lift (i3 &&& 1#u8)
    let out1 ← alloc.vec.Vec.push out (i4 = 1#u8)
    ok (cont (iter1, out1))

/-- [rime_earned::pack::take_bits]: loop 1:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.take_bits_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, out1) => pack.take_bits_loop1.body b iter1 out1)
    (iter, out)

/-- [rime_earned::pack::take_bits]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.take_bits
  (b : Slice Std.U8) (k : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Bool) Abort)
  := do
  let i := Slice.len b
  let i1 ← pack.bits_len k
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← k % 8#usize
    if i2 != 0#usize
    then
      let i3 ← k / 8#usize
      let i4 ← Slice.index_usize b i3
      let i5 ← k % 8#usize
      let i6 ← i4 >>> i5
      if i6 != 0#u8
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let out := alloc.vec.Vec.with_capacity Bool k
        let out1 ← pack.take_bits_loop0 { start := 0#usize, «end» := k } b out
        ok (core.result.Result.Ok out1)
    else
      let out := alloc.vec.Vec.with_capacity Bool k
      let out1 ← pack.take_bits_loop1 { start := 0#usize, «end» := k } b out
      ok (core.result.Result.Ok out1)

/-- [rime_earned::pack::ones]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.ones_loop.body
  (bits : Slice Bool) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    let b ← Slice.index_usize bits j
    let i ← lift (core.convert.num.FromUsizeBool.from b)
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [rime_earned::pack::ones]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.ones_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Bool)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => pack.ones_loop.body bits iter1 count1)
    (iter, count)

/-- [rime_earned::pack::ones]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.ones (bits : Slice Bool) : Result Std.Usize := do
  let i := Slice.len bits
  pack.ones_loop { start := 0#usize, «end» := i } bits 0#usize

/-- [rime_earned::pack::power]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.power_loop.body
  (modulus : Std.U32) (iter : core.ops.range.Range Std.Usize) (p : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some _ =>
    let i ← lift (core.convert.num.FromU128U32.from modulus)
    let p1 ← p * i
    ok (cont (iter1, p1))

/-- [rime_earned::pack::power]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.power_loop
  (iter : core.ops.range.Range Std.Usize) (modulus : Std.U32) (p : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, p1) => pack.power_loop.body modulus iter1 p1)
    (iter, p)

/-- [rime_earned::pack::power]:
    Source: 'rime-earned/src/pack.rs' -/
@[reducible]
def _root_.rime_earned.pack.power (modulus : Std.U32) (g : Std.Usize) : Result Std.U128 := do
  pack.power_loop { start := 0#usize, «end» := g } modulus 1#u128

/-- [rime_earned::pack::width]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.width (modulus : Std.U32) (g : Std.Usize) : Result Std.Usize := do
  let i ← pack.power modulus g
  let i1 ← i - 1#u128
  let i2 ← lift (core.num.U128.leading_zeros i1)
  let i3 ← lift (UScalar.cast .Usize i2)
  128#usize - i3

/-- [rime_earned::pack::group]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.group_loop.body
  (modulus : Std.U32) (best : Std.Usize) (g : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i ← g - 1#usize
  let i1 ← pack.power modulus i
  let i2 ← lift (core.convert.num.FromU128U32.from modulus)
  let i3 ← i1 * i2
  let i4 ← 1#u128 <<< 64#i32
  if i3 <= i4
  then
    let i5 ← pack.width modulus g
    let i6 ← i5 * best
    let i7 ← pack.width modulus best
    let i8 ← i7 * g
    let best1 ← if i6 < i8
                then ok g
                else ok best
    let g1 ← g + 1#usize
    ok (cont (best1, g1))
  else ok (done best)

/-- [rime_earned::pack::group]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.group_loop
  (modulus : Std.U32) (best : Std.Usize) (g : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (best1, g1) => pack.group_loop.body modulus best1 g1)
    (best, g)

/-- [rime_earned::pack::group]:
    Source: 'rime-earned/src/pack.rs' -/
@[reducible]
def _root_.rime_earned.pack.group (modulus : Std.U32) : Result Std.Usize := do
  pack.group_loop modulus 1#usize 2#usize

/-- [rime_earned::pack::grouped_len]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.grouped_len
  (modulus : Std.U32) (n : Std.Usize) : Result Std.Usize := do
  let g ← pack.group modulus
  let i ← n / g
  let i1 ← pack.width modulus g
  let i2 ← i * i1
  let i3 ← n % g
  let i4 ← pack.width modulus i3
  let i5 ← i2 + i4
  core.num.Usize.div_ceil i5 8#usize

/-- [rime_earned::pack::group_value]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.group_value_loop.body
  (v : Slice Std.U16) (modulus : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (x : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← lift (core.convert.num.FromU128U32.from modulus)
    let i2 ← x * i1
    let i3 := Slice.len v
    let i4 ← i3 - 1#usize
    let i5 ← i4 - i
    let i6 ← Slice.index_usize v i5
    let i7 ← lift (core.convert.num.FromU128U16.from i6)
    let x1 ← i2 + i7
    ok (cont (iter1, x1))

/-- [rime_earned::pack::group_value]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.group_value_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U16)
  (modulus : Std.U32) (x : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, x1) => pack.group_value_loop.body v modulus iter1 x1)
    (iter, x)

/-- [rime_earned::pack::group_value]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.group_value
  (v : Slice Std.U16) (modulus : Std.U32) : Result Std.U128 := do
  let i := Slice.len v
  pack.group_value_loop { start := 0#usize, «end» := i } v modulus 0#u128

/-- [rime_earned::pack::put_groups]: loop body 1:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.put_groups_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) (count : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
    ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize))
  := do
  if count >= 8#usize
  then
    let i ← lift (UScalar.cast .U8 held)
    let out1 ← alloc.vec.Vec.push out i
    let held1 ← held >>> 8#i32
    let count1 ← count - 8#usize
    ok (cont (out1, held1, count1))
  else ok (done (out, held, count))

/-- [rime_earned::pack::put_groups]: loop 1:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.put_groups_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
  := do
  loop
    (fun (out1, held1, count1) => pack.put_groups_loop0_loop0.body out1 held1
      count1)
    (out, held, count)

/-- [rime_earned::pack::put_groups]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.put_groups_loop0.body
  (v : Slice Std.U16) (modulus : Std.U32) (g : Std.Usize) (full : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) (count : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize ×
    Std.Usize) ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize))
  := do
  let i := Slice.len v
  if «at» < i
  then
    let i1 := Slice.len v
    let i2 ← i1 - «at»
    let «end» ← if i2 > g
                then «at» + g
                else ok (Slice.len v)
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) v { start := «at», «end» }
    let i3 ← pack.group_value s modulus
    let i4 ← i3 <<< count
    let held1 ← lift (held ||| i4)
    let i5 ← «end» - «at»
    let full1 ←
      if i5 = g
      then ok full
      else do
           let i6 ← «end» - «at»
           pack.width modulus i6
    let count1 ← count + full1
    let (out1, held2, count2) ← pack.put_groups_loop0_loop0 out held1 count1
    ok (cont (out1, held2, count2, «end»))
  else ok (done (out, held, count))

/-- [rime_earned::pack::put_groups]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.put_groups_loop0
  (out : alloc.vec.Vec Std.U8) (v : Slice Std.U16) (modulus : Std.U32)
  (g : Std.Usize) (held : Std.U128) (count : Std.Usize) («at» : Std.Usize)
  (full : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
  := do
  loop
    (fun (out1, held1, count1, at1) => pack.put_groups_loop0.body v modulus g
      full out1 held1 count1 at1)
    (out, held, count, «at»)

/-- [rime_earned::pack::put_groups]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.put_groups
  (out : alloc.vec.Vec Std.U8) (v : Slice Std.U16) (modulus : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let g ← pack.group modulus
  let full ← pack.width modulus g
  let (out1, held, count) ←
    pack.put_groups_loop0 out v modulus g 0#u128 0#usize 0#usize full
  if count > 0#usize
  then let i ← lift (UScalar.cast .U8 held)
       alloc.vec.Vec.push out1 i
  else ok out1

/-- [rime_earned::pack::split_group]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.split_group_loop.body
  (modulus : Std.U32) (iter : core.ops.range.Range Std.Usize) (x : Std.U64)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    (alloc.vec.Vec Std.U16)) (Std.U64 × (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, out))
  | some _ =>
    let i ← lift (core.convert.num.FromU64U32.from modulus)
    let i1 ← x % i
    let i2 ← lift (UScalar.cast .U16 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let i3 ← lift (core.convert.num.FromU64U32.from modulus)
    let x1 ← x / i3
    ok (cont (iter1, x1, out1))

/-- [rime_earned::pack::split_group]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.split_group_loop
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64) (modulus : Std.U32)
  (out : alloc.vec.Vec Std.U16) :
  Result (Std.U64 × (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, x1, out1) => pack.split_group_loop.body modulus iter1 x1 out1)
    (iter, x, out)

/-- [rime_earned::pack::split_group]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.split_group
  (x : Std.U64) (modulus : Std.U32) (count : Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (Bool × (alloc.vec.Vec Std.U16))
  := do
  let (x1, out1) ←
    pack.split_group_loop { start := 0#usize, «end» := count } x modulus out
  ok (decide (x1 = 0#u64), out1)

/-- [rime_earned::pack::take_groups]: loop body 1:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.take_groups_loop0_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U128) (count : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.Usize × Std.Usize) (Std.U128 × Std.Usize
    × Std.Usize))
  := do
  if count < bits
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (core.convert.num.FromU128U8.from i)
    let i2 ← i1 <<< count
    let held1 ← lift (held ||| i2)
    let at1 ← «at» + 1#usize
    let count1 ← count + 8#usize
    ok (cont (held1, count1, at1))
  else ok (done (held, count, «at»))

/-- [rime_earned::pack::take_groups]: loop 1:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.take_groups_loop0_loop0
  (b : Slice Std.U8) (held : Std.U128) (count : Std.Usize) («at» : Std.Usize)
  (bits : Std.Usize) :
  Result (Std.U128 × Std.Usize × Std.Usize)
  := do
  loop
    (fun (held1, count1, at1) => pack.take_groups_loop0_loop0.body b bits held1
      count1 at1)
    (held, count, «at»)

/-- [rime_earned::pack::take_groups]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.take_groups_loop0.body
  (b : Slice Std.U8) (modulus : Std.U32) (n : Std.Usize) (g : Std.Usize)
  (full : Std.Usize) (held : Std.U128) (count : Std.Usize) («at» : Std.Usize)
  (fine : Bool) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow (Std.U128 × Std.Usize × Std.Usize × Bool × (alloc.vec.Vec
    Std.U16)) (Std.U128 × Bool × (alloc.vec.Vec Std.U16)))
  := do
  let i := alloc.vec.Vec.len out
  if i < n
  then
    let i1 := alloc.vec.Vec.len out
    let i2 ← n - i1
    let size ← if i2 > g
               then ok g
               else let i3 := alloc.vec.Vec.len out
                    n - i3
    let bits ← if size = g
               then ok full
               else pack.width modulus size
    let (held1, count1, at1) ←
      pack.take_groups_loop0_loop0 b held count «at» bits
    let i3 ← 1#u128 <<< bits
    let i4 ← i3 - 1#u128
    let i5 ← lift (held1 &&& i4)
    let i6 ← lift (UScalar.cast .U64 i5)
    let (b1, out1) ← pack.split_group i6 modulus size out
    let held2 ← held1 >>> bits
    let count2 ← count1 - bits
    ok (cont (held2, count2, at1, fine && b1, out1))
  else ok (done (held, fine, out))

/-- [rime_earned::pack::take_groups]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.take_groups_loop0
  (b : Slice Std.U8) (modulus : Std.U32) (n : Std.Usize) (g : Std.Usize)
  (held : Std.U128) (count : Std.Usize) («at» : Std.Usize) (fine : Bool)
  (full : Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (Std.U128 × Bool × (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (held1, count1, at1, fine1, out1) => pack.take_groups_loop0.body b
      modulus n g full held1 count1 at1 fine1 out1)
    (held, count, «at», fine, out)

/-- [rime_earned::pack::take_groups]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.take_groups
  (b : Slice Std.U8) (modulus : Std.U32) (n : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let g ← pack.group modulus
  let full ← pack.width modulus g
  let out := alloc.vec.Vec.with_capacity Std.U16 n
  let (held, fine, out1) ←
    pack.take_groups_loop0 b modulus n g 0#u128 0#usize 0#usize true full out
  if fine
  then
    if held = 0#u128
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err Abort.Malformed)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [rime_earned::pack::coarse_len]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.coarse_len (row : params.Row) : Result Std.Usize := do
  let i ← params.Row.places row
  let i1 ← i / 2#usize
  let i2 ← pack.grouped_len row.l0 256#usize
  let i3 ← i1 + i2
  let i4 ← params.Row.places row
  let i5 ← i4 - 256#usize
  let i6 ← pack.grouped_len row.l i5
  i3 + i6

/-- [rime_earned::pack::fine_len]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.fine_len (row : params.Row) : Result Std.Usize := do
  let i ← params.Row.refined row
  pack.grouped_len row.fine i

/-- [rime_earned::pack::put_coarse]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.put_coarse_loop0.body
  (row : params.Row) (v : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← 2#usize * p
    let i1 ← params.Row.steps row i
    let l ← lift (UScalar.cast .U16 i1)
    let i2 ← 2#usize * p
    let i3 ← Slice.index_usize v i2
    let i4 ← i3 / l
    let i5 ← 2#usize * p
    let i6 ← i5 + 1#usize
    let i7 ← Slice.index_usize v i6
    let i8 ← i7 / l
    let i9 ← 16#u16 * i8
    let i10 ← i4 + i9
    let i11 ← lift (UScalar.cast .U8 i10)
    let out1 ← alloc.vec.Vec.push out i11
    ok (cont (iter1, out1))

/-- [rime_earned::pack::put_coarse]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.put_coarse_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (row : params.Row) (v : Slice Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pack.put_coarse_loop0.body row v iter1 out1)
    (iter, out)

/-- [rime_earned::pack::put_coarse]: loop body 1:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.put_coarse_loop1.body
  (row : params.Row) (v : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (low : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some p =>
    let i ← Slice.index_usize v p
    let i1 ← params.Row.steps row p
    let i2 ← lift (UScalar.cast .U16 i1)
    let i3 ← i % i2
    let low1 ← alloc.vec.Vec.push low i3
    ok (cont (iter1, low1))

/-- [rime_earned::pack::put_coarse]: loop 1:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.put_coarse_loop1
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (v : Slice Std.U16) (low : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, low1) => pack.put_coarse_loop1.body row v iter1 low1)
    (iter, low)

/-- [rime_earned::pack::put_coarse]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.put_coarse
  (out : alloc.vec.Vec Std.U8) (row : params.Row) (v : Slice Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let places ← params.Row.places row
  let low := alloc.vec.Vec.with_capacity Std.U16 places
  let i ← places / 2#usize
  let out1 ← pack.put_coarse_loop0 { start := 0#usize, «end» := i } out row v
  let low1 ←
    pack.put_coarse_loop1 { start := 0#usize, «end» := places } row v low
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U16)
      low1 { «end» := 256#usize }
  let out2 ← pack.put_groups out1 s row.l0
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U16) low1 { start := 256#usize }
  pack.put_groups out2 s1 row.l

/-- [rime_earned::pack::take_coarse]: loop body 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pack.take_coarse_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some p =>
    let i47 ←
      params.Row.steps
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } p
    let i48 ← lift (UScalar.cast .U16 i47)
    let i49 ← p / 2#usize
    let i50 ← Slice.index_usize b i49
    let i51 ← p % 2#usize
    let i52 ← 4#usize * i51
    let i53 ← i50 >>> i52
    let i54 ← lift (i53 &&& 15#u8)
    let i55 ← lift (core.convert.num.FromU16U8.from i54)
    let i56 ← i48 * i55
    let (i57, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        v2 p
    let i58 ← i57 + i56
    let v3 := index_mut_back i58
    ok (cont (iter1, v3))

/-- [rime_earned::pack::take_coarse]: loop 0:
    Source: 'rime-earned/src/pack.rs' -/
@[rust_loop]
def _root_.rime_earned.pack.take_coarse_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (b : Slice Std.U8)
  (v2 : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, v3) => pack.take_coarse_loop.body i k s i1 i2 i3 i4 i5 i6 i7
      i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26
      i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44
      i45 i46 v v1 b iter1 v3)
    (iter, v2)

/-- [rime_earned::pack::take_coarse]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.take_coarse
  (row : params.Row) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let places ← params.Row.places row
  let i ← places / 2#usize
  let i1 ← pack.grouped_len row.l0 256#usize
  let «at» ← i + i1
  let i2 ← places / 2#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := i2, «end» := «at» }
  let r ← pack.take_groups s row.l0 256#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := «at» }
    let i3 ← places - 256#usize
    let r1 ← pack.take_groups s1 row.l i3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s2 := alloc.vec.Vec.deref val1
      let val2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 val s2
      let v ←
        pack.take_coarse_loop { start := 0#usize, «end» := places } row.number
          row.kind row.set row.t row.n row.h row.b1 row.bw row.ba row.bb 
          row.l0 row.l row.ratio row.fine row.m row.hw row.ha row.hb 
          row.cw row.ca row.cb row.d0 row.cap row.s0 row.ng row.nk row.listed
          row.peak row.squares row.k row.price row.ceiling row.lm row.x1 
          row.x2 row.p1 row.p2 row.gam row.nb1 row.nb2 row.chi row.a1 
          row.a2 row.nr row.fm row.fe row.nc row.lv row.dl row.counts 
          row.sizes b val2
      ok (core.result.Result.Ok v)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U16) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U16) (core.convert.FromSame Abort) residual

/-- [rime_earned::pack::put_fine]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.put_fine
  (out : alloc.vec.Vec Std.U8) (row : params.Row) (v : Slice Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  pack.put_groups out v row.fine

/-- [rime_earned::pack::take_fine]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.take_fine
  (row : params.Row) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let i ← params.Row.refined row
  pack.take_groups b row.fine i

/-- [rime_earned::pack::number]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.number (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let i ← Slice.index_usize b «at»
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize b i1
  let i3 ← «at» + 2#usize
  let i4 ← Slice.index_usize b i3
  let i5 ← «at» + 3#usize
  let i6 ← Slice.index_usize b i5
  let i7 ← «at» + 4#usize
  let i8 ← Slice.index_usize b i7
  let i9 ← «at» + 5#usize
  let i10 ← Slice.index_usize b i9
  let i11 ← «at» + 6#usize
  let i12 ← Slice.index_usize b i11
  let i13 ← «at» + 7#usize
  let i14 ← Slice.index_usize b i13
  ok (core.num.U64.from_le_bytes
    (Array.make 8#usize [ i, i2, i4, i6, i8, i10, i12, i14 ]))

/-- [rime_earned::pack::digest_at]:
    Source: 'rime-earned/src/pack.rs' -/
def _root_.rime_earned.pack.digest_at
  (b : Slice Std.U8) («at» : Std.Usize) : Result (Array Std.U8 64#usize) := do
  let out := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + 64#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

end rime_earned
