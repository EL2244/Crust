-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::pack::put_bits]: loop body 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_wider.pack.put_bits_loop.body
  (bits : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize bits k
    let i1 ← k % 8#usize
    let i2 ← i <<< i1
    let i3 ← k / 8#usize
    let (i4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i3
    let i5 ← lift (i4 ||| i2)
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [rime_wider::pack::put_bits]: loop 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop]
def _root_.rime_wider.pack.put_bits_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pack.put_bits_loop.body bits iter1 out1)
    (iter, out)

/-- [rime_wider::pack::put_bits]:
    Source: 'rime-wider/src/pack.rs' -/
def _root_.rime_wider.pack.put_bits (bits : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len bits
  let i1 ← core.num.Usize.div_ceil i 8#usize
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 := Slice.len bits
  pack.put_bits_loop { start := 0#usize, «end» := i2 } bits out

/-- [rime_wider::pack::take_bits]: loop body 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_wider.pack.take_bits_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k / 8#usize
    let i1 ← Slice.index_usize b i
    let i2 ← k % 8#usize
    let i3 ← i1 >>> i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out k
    let i4 ← lift (i3 &&& 1#u8)
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [rime_wider::pack::take_bits]: loop 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop]
def _root_.rime_wider.pack.take_bits_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pack.take_bits_loop.body b iter1 out1)
    (iter, out)

/-- [rime_wider::pack::take_bits]:
    Source: 'rime-wider/src/pack.rs' -/
def _root_.rime_wider.pack.take_bits
  (b : Slice Std.U8) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len b
  let i1 ← core.num.Usize.div_ceil count 8#usize
  if i != i1
  then ok none
  else
    let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 count
    let out1 ← pack.take_bits_loop { start := 0#usize, «end» := count } b out
    let s := alloc.vec.Vec.deref out1
    let v ← pack.put_bits s
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 b
    if b1
    then ok (some out1)
    else ok none

/-- [rime_wider::pack::below_poly]: loop body 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_wider.pack.below_poly_loop.body
  (p : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← Array.index_usize p i
    ok (cont (iter1, all && (i1 < mldsa.ring.Q)))

/-- [rime_wider::pack::below_poly]: loop 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop]
def _root_.rime_wider.pack.below_poly_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => pack.below_poly_loop.body p iter1 all1)
    (iter, all)

/-- [rime_wider::pack::below_poly]:
    Source: 'rime-wider/src/pack.rs' -/
@[reducible]
def _root_.rime_wider.pack.below_poly (p : Array Std.U32 256#usize) : Result Bool := do
  pack.below_poly_loop { start := 0#usize, «end» := 256#usize } p true

/-- [rime_wider::pack::below_q]: loop body 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_wider.pack.below_q_loop.body
  (v : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some l =>
    let a ← Slice.index_usize v l
    let b ← pack.below_poly a
    ok (cont (iter1, all && b))

/-- [rime_wider::pack::below_q]: loop 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop]
def _root_.rime_wider.pack.below_q_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => pack.below_q_loop.body v iter1 all1)
    (iter, all)

/-- [rime_wider::pack::below_q]:
    Source: 'rime-wider/src/pack.rs' -/
def _root_.rime_wider.pack.below_q (v : Slice (Array Std.U32 256#usize)) : Result Bool := do
  let i := Slice.len v
  pack.below_q_loop { start := 0#usize, «end» := i } v true

/-- [rime_wider::pack::take]: loop body 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_wider.pack.take_loop.body
  (b : Slice Std.U8) (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← lift (UScalar.cast .Usize bits)
    let i1 ← 32#usize * i
    let i2 ← i1 * l
    let a ← mldsa.encode.unpack b i2 bits
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out l
    let out1 := index_mut_back a
    ok (cont (iter1, out1))

/-- [rime_wider::pack::take]: loop 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop]
def _root_.rime_wider.pack.take_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (bits : Std.U32)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => pack.take_loop.body b bits iter1 out1)
    (iter, out)

/-- [rime_wider::pack::take]:
    Source: 'rime-wider/src/pack.rs' -/
def _root_.rime_wider.pack.take
  (b : Slice Std.U8) (bits : Std.U32) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      count
  pack.take_loop { start := 0#usize, «end» := count } b bits out

/-- [rime_wider::pack::put]: loop body 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime_wider.pack.put_loop.body
  (v : Slice (Array Std.U32 256#usize)) (bits : Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize v l
    let i ← lift (UScalar.cast .Usize bits)
    let i1 ← 32#usize * i
    let i2 ← i1 * l
    let i3 ← «at» + i2
    let out1 ← mldsa.encode.pack a bits out i3
    ok (cont (iter1, out1))

/-- [rime_wider::pack::put]: loop 0:
    Source: 'rime-wider/src/pack.rs' -/
@[rust_loop]
def _root_.rime_wider.pack.put_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  (bits : Std.U32) (out : Slice Std.U8) («at» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => pack.put_loop.body v bits «at» iter1 out1)
    (iter, out)

/-- [rime_wider::pack::put]:
    Source: 'rime-wider/src/pack.rs' -/
def _root_.rime_wider.pack.put
  (v : Slice (Array Std.U32 256#usize)) (bits : Std.U32) (out : Slice Std.U8)
  («at» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len v
  pack.put_loop { start := 0#usize, «end» := i } v bits out «at»

/-- [rime_wider::pack::{rime_wider::pack::Reader}::done]:
    Source: 'rime-wider/src/pack.rs' -/
def _root_.rime_wider.pack.Reader.done
  (self : pack.Reader) (b : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len b
  if self.at = i
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err self.refusal)

/-- [rime_wider::pack::{rime_wider::pack::Reader}::take]:
    Source: 'rime-wider/src/pack.rs' -/
def _root_.rime_wider.pack.Reader.take
  (self : pack.Reader) (b : Slice Std.U8) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) Abort) × pack.Reader)
  := do
  let i := Slice.len b
  let i1 ← i - self.at
  if n > i1
  then ok (core.result.Result.Err self.refusal, self)
  else
    let i2 ← self.at + n
    let i3 ← i2 - n
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i3, «end» := i2 }
    ok (core.result.Result.Ok s, { self with «at» := i2 })

/-- [rime_wider::pack::{rime_wider::pack::Reader}::new]:
    Source: 'rime-wider/src/pack.rs' -/
def _root_.rime_wider.pack.Reader.new (refusal : Abort) : Result pack.Reader := do
  ok { «at» := 0#usize, refusal }

end rime_wider
