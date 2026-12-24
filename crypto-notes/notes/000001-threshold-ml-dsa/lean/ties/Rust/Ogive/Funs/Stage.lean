-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Halves
import Rust.Ogive.Funs.Keeper
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.List
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Pool
import Rust.Ogive.Funs.Response
import Rust.Ogive.Funs.Score
import Rust.Ogive.Funs.Signer
import Rust.Ogive.Funs.Switch
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
import Rust.Std.Extra.Keep
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::stage::asked]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.asked
  (pb : Array Std.U8 64#usize) (request : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 97#u8, 115#u8, 107#u8, 101#u8, 100#u8 ]))
  let f ← frame.h params.Form.Three s
  let s1 ← lift (Array.to_slice pb)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.part f1 request
  frame.Framed.public 64#usize f2

/-- [ogive::stage::reply_bits]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.reply_bits
  (row : params.Row) (s : Std.Usize) : Result Std.Usize := do
  let i ← params.Row.circle row
  let i1 ← i + 1#usize
  let i2 ← i1 * s
  let i3 ← s + 1#usize
  let i4 ← i2 * i3
  let i5 ← i4 / 2#usize
  let i6 ← 2#usize * s
  let i7 ← lift (UScalar.cast .Usize row.bits)
  let i8 ← i6 * i7
  i5 + i8

/-- [ogive::stage::sealing]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.sealing
  (pb : Array Std.U8 64#usize) (i : Std.U16) («seal» : Slice Std.U8) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U32))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 109#u8, 97#u8, 115#u8, 107#u8 ]))
  let f ← frame.h params.Form.Three s
  let s1 ← lift (Array.to_slice pb)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 i
  let f3 ← frame.Framed.part f2 «seal»
  response.mask f3

/-- [ogive::stage::spread]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.spread (x : Std.U64) : Result Std.U64 := do
  let i ← lift (x &&& 1#u64)
  let i1 ← core.num.U64.wrapping_neg i
  core.hint.black_box i1

/-- [ogive::stage::under]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.under (rule : switch.Rule) : Result Std.U64 := do
  let b ← switch.kept rule
  let i ← lift (core.convert.num.FromU64Bool.from b)
  core.num.U64.wrapping_neg i

/-- [ogive::stage::words]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.words_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (b : wipe.Wiped (alloc.vec.Vec Std.U8))
  (out : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (wipe.Wiped (alloc.vec.Vec Std.U64))) (wipe.Wiped
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let s := alloc.vec.Vec.deref b
    let i ← 64#usize * m
    let i1 ← pack.bits_at s i 64#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out m
    let v := index_mut_back i1
    ok (cont (iter1, b, v))

/-- [ogive::stage::words]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.words_loop
  (iter : core.ops.range.Range Std.Usize)
  (b : wipe.Wiped (alloc.vec.Vec Std.U8))
  (out : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, b1, out1) => stage.words_loop.body iter1 b1 out1)
    (iter, b, out)

/-- [ogive::stage::words]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.words
  (x : frame.Framed) (count : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U64))
  := do
  let i ← 8#usize * count
  let b ← frame.Framed.stream x i
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) v
  stage.words_loop { start := 0#usize, «end» := count } b out

/-- [ogive::stage::turn]: loop body 1:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.turn_loop0_loop0.body
  (len : Std.Usize) (step : Std.I32) (v : alloc.vec.Vec Std.U64)
  (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (table : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v x
    let i1 ← 1#usize <<< step
    let i2 ← x + i1
    let i3 ← i2 % len
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i3
    let i5 ← lift (i ^^^ i4)
    let i6 ← lift (mask &&& i5)
    let i7 ← Slice.index_usize table x
    let i8 ← lift (i7 ^^^ i6)
    let s ← Slice.update table x i8
    ok (cont (iter1, s))

/-- [ogive::stage::turn]: loop 1:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.turn_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U64)
  (len : Std.Usize) (step : Std.I32) (v : alloc.vec.Vec Std.U64)
  (mask : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, table1) => stage.turn_loop0_loop0.body len step v mask iter1
      table1)
    (iter, table)

/-- [ogive::stage::turn]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.turn_loop0.body
  («by» : Std.U32) (len : Std.Usize) (table : Slice Std.U64) (step : Std.I32)
  (old : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((Slice Std.U64) × Std.I32 × (wipe.Wiped (alloc.vec.Vec
    Std.U64))) (Slice Std.U64))
  := do
  let i ← 1#usize <<< step
  if i < len
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut old)
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s table
    let i1 ← «by» >>> step
    let i2 ← lift (core.convert.num.FromU64U32.from i1)
    let mask ← stage.spread i2
    let v := deref_mut_back s1
    let table1 ←
      stage.turn_loop0_loop0 { start := 0#usize, «end» := len } table len step
        v mask
    let step1 ← step + 1#i32
    ok (cont (table1, step1, v))
  else ok (done table)

/-- [ogive::stage::turn]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.turn_loop0
  (table : Slice Std.U64) («by» : Std.U32) (len : Std.Usize) (step : Std.I32)
  (old : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (table1, step1, old1) => stage.turn_loop0.body «by» len table1 step1
      old1)
    (table, step, old)

/-- [ogive::stage::turn]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.turn
  (table : Slice Std.U64) («by» : Std.U32) : Result (Slice Std.U64) := do
  let len := Slice.len table
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 len
  let old ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) v
  stage.turn_loop0 table «by» len 0#i32 old

/-- [ogive::stage::entry]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.entry_loop.body
  (table : Slice Std.U64) («at» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← Slice.index_usize table x
    let i1 ← lift (UScalar.cast .U32 x)
    let i2 ← lift (i1 ^^^ «at»)
    let i3 ← lift (core.num.U32.wrapping_sub i2 1#u32)
    let i4 ← i3 >>> 31#i32
    let i5 ← lift (core.convert.num.FromU64U32.from i4)
    let i6 ← stage.spread i5
    let i7 ← lift (i &&& i6)
    let out1 ← lift (out ||| i7)
    ok (cont (iter1, out1))

/-- [ogive::stage::entry]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.entry_loop
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U64)
  («at» : Std.U32) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => stage.entry_loop.body table «at» iter1 out1)
    (iter, out)

/-- [ogive::stage::entry]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.entry (table : Slice Std.U64) («at» : Std.U32) : Result Std.U64 := do
  let i := Slice.len table
  stage.entry_loop { start := 0#usize, «end» := i } table «at» 0#u64

/-- [ogive::stage::bit]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.bit_loop.body
  (word : Std.U128) (v : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← word >>> x
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← lift (UScalar.cast .U32 x)
    let i4 ← lift (i3 ^^^ v)
    let i5 ← lift (core.num.U32.wrapping_sub i4 1#u32)
    let i6 ← i5 >>> 31#i32
    let i7 ← lift (core.convert.num.FromU64U32.from i6)
    let i8 ← lift (i2 &&& i7)
    let out1 ← lift (out ||| i8)
    ok (cont (iter1, out1))

/-- [ogive::stage::bit]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.bit_loop
  (iter : core.ops.range.Range Std.Usize) (word : Std.U128) (v : Std.U32)
  (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => stage.bit_loop.body word v iter1 out1)
    (iter, out)

/-- [ogive::stage::bit]:
    Source: 'ogive/src/stage.rs' -/
@[reducible]
def _root_.ogive.stage.bit
  (word : Std.U128) (v : Std.U32) (size : Std.Usize) : Result Std.U64 := do
  stage.bit_loop { start := 0#usize, «end» := size } word v 0#u64

/-- [ogive::stage::cancelling]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.cancelling_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (m : wipe.Wiped (alloc.vec.Vec Std.U64)) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U64)) × Std.U64) (wipe.Wiped (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) m k
    let i1 ← lift (~~~ 1#u64)
    let i2 ← i1 <<< k
    let i3 ← lift (i &&& i2)
    let i4 ← stage.under switch.Rule.Cancel
    let above ← lift (i3 &&& i4)
    let i5 ← 1#u64 <<< k
    let i6 ← lift (sum &&& i5)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) m
        k
    let i7 ← lift (above ||| i6)
    let sum1 ← lift (sum ^^^ above)
    let v := index_mut_back i7
    ok (cont (iter1, v, sum1))

/-- [ogive::stage::cancelling]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.cancelling_loop
  (iter : core.ops.range.Range Std.Usize)
  (m : wipe.Wiped (alloc.vec.Vec Std.U64)) (sum : Std.U64) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, m1, sum1) => stage.cancelling_loop.body iter1 m1 sum1)
    (iter, m, sum)

/-- [ogive::stage::cancelling]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.cancelling
  (link1 : link.Link) (d : Array Std.U8 64#usize) (s : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U64))
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 97#u8, 110#u8, 99#u8, 101#u8, 108#u8 ]))
  let f ← link.Link.stream link1 s1
  let s2 ← lift (Array.to_slice d)
  let f1 ← frame.Framed.part f s2
  let m ← stage.words f1 s
  stage.cancelling_loop { start := 0#usize, «end» := s } m 0#u64

/-- [ogive::stage::vectors]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.vectors_loop.body
  (group1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (e : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U64))) (wipe.Wiped (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) e k
    let i1 ← lift (~~~ 1#u64)
    let i2 ← i1 <<< k
    let i3 ← lift (i &&& i2)
    let i4 ← stage.under switch.Rule.Hide
    let i5 ← lift (i3 &&& i4)
    let i6 ← lift (core.convert.num.FromU64Bool.from (group1 = 0#usize))
    let i7 ← i6 <<< k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) e
        k
    let i8 ← lift (i5 ||| i7)
    let v := index_mut_back i8
    ok (cont (iter1, v))

/-- [ogive::stage::vectors]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.vectors_loop
  (iter : core.ops.range.Range Std.Usize) (group1 : Std.Usize)
  (e : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, e1) => stage.vectors_loop.body group1 iter1 e1)
    (iter, e)

/-- [ogive::stage::vectors]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.vectors
  (link1 : link.Link) (group1 : Std.Usize) (d : Array Std.U8 64#usize)
  (s : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U64))
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 104#u8, 105#u8, 100#u8, 101#u8 ]))
  let f ← link.Link.stream link1 s1
  let s2 ← lift (Array.to_slice d)
  let f1 ← frame.Framed.part f s2
  let e ← stage.words f1 s
  stage.vectors_loop { start := 0#usize, «end» := s } group1 e

/-- [ogive::stage::veil]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.veil
  (link1 : link.Link) (opened : Array Std.U8 64#usize) (place : Std.Usize)
  (kit : Std.Usize) :
  Result Std.U64
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 118#u8, 101#u8, 105#u8, 108#u8 ]))
  let f ← link.Link.stream link1 s
  let s1 ← lift (Array.to_slice opened)
  let f1 ← frame.Framed.part f s1
  let i ← lift (UScalar.cast .U16 place)
  let f2 ← frame.Framed.word f1 i
  let i1 ← lift (UScalar.cast .U16 kit)
  let f3 ← frame.Framed.word f2 i1
  let x ← frame.Framed.secret 1#usize f3
  let i2 ← Array.index_usize x 0#usize
  let i3 ← lift (core.convert.num.FromU64U8.from i2)
  let i4 ← stage.under switch.Rule.Veil
  ok (i3 &&& i4)

/-- [ogive::stage::tables]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.tables_loop0.body
  (a : Array Std.U8 64#usize) (kit : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (width : Std.Usize) (led : link.Link) (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) (out : pack.Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 2#usize))) × pack.Bits) ((wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 2#usize))) × pack.Bits))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, out))
  | some k =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        2#usize)) w k
    let i ← Array.index_usize a1 0#usize
    let i1 ← lift (core.convert.num.FromU64U8.from i)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let i3 ← kit + k
    let i4 ← stage.veil led a i2 i3
    let i5 ← lift (core.num.U64.wrapping_add i1 i4)
    let out1 ← pack.Bits.put out i5 width
    ok (cont (iter1, w, out1))

/-- [ogive::stage::tables]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.tables_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (kit : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) (width : Std.Usize)
  (led : link.Link) (out : pack.Bits) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) × pack.Bits)
  := do
  loop
    (fun (iter1, w1, out1) => stage.tables_loop0.body a kit v width led iter1
      w1 out1)
    (iter, w, out)

/-- [ogive::stage::tables]: loop body 1:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.tables_loop1.body
  (a : Array Std.U8 64#usize) (kit : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (width : Std.Usize) (held : link.Link)
  (iter : core.ops.range.Range Std.Usize) (out : pack.Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Bits) pack.Bits)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let i1 ← kit + k
    let i2 ← stage.veil held a i i1
    let out1 ← pack.Bits.put out i2 width
    ok (cont (iter1, out1))

/-- [ogive::stage::tables]: loop 1:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.tables_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (kit : Std.Usize) (v : alloc.vec.Vec Std.Usize) (width : Std.Usize)
  (held : link.Link) (out : pack.Bits) :
  Result pack.Bits
  := do
  loop
    (fun (iter1, out1) => stage.tables_loop1.body a kit v width held iter1
      out1)
    (iter, out)

/-- [ogive::stage::tables]: loop body 2:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.tables_loop2.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (other : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (wipe.Wiped (alloc.vec.Vec Std.U64))) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) other
        m
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        m
    let i2 ← lift (i1 ^^^ i)
    let v1 := index_mut_back i2
    ok (cont (iter1, v1, other))

/-- [ogive::stage::tables]: loop 2:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.tables_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (other : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1, other1) => stage.tables_loop2.body iter1 v1 other1)
    (iter, v, other)

/-- [ogive::stage::tables]: loop body 4:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.tables_loop3_loop0.body
  (size : Std.Usize) (v : alloc.vec.Vec Std.U64) (k : Std.Usize)
  (bits : Array Std.U128 2#usize) (iter : core.ops.range.Range Std.Usize)
  (e0 : wipe.Wiped (alloc.vec.Vec Std.U64))
  (e1 : wipe.Wiped (alloc.vec.Vec Std.U64))
  (terms : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U64)) × (wipe.Wiped (alloc.vec.Vec Std.U64)) ×
    (wipe.Wiped (alloc.vec.Vec Std.U64))) ((wipe.Wiped (alloc.vec.Vec Std.U64))
    × (wipe.Wiped (alloc.vec.Vec Std.U64)) × (wipe.Wiped (alloc.vec.Vec
    Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e0, e1, terms))
  | some v1 =>
    let i ← Array.index_usize bits 0#usize
    let i1 ← i >>> v1
    let i2 ← lift (UScalar.cast .U64 i1)
    let b0 ← stage.spread i2
    let i3 ← Array.index_usize bits 1#usize
    let i4 ← i3 >>> v1
    let i5 ← lift (UScalar.cast .U64 i4)
    let b1 ← stage.spread i5
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) e0 k
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) e1 k
    let i8 ← lift (i6 ^^^ i7)
    let i9 ← lift (b0 &&& i8)
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) e0 k
    let i11 ← lift (b1 &&& i10)
    let i12 ← lift (i9 ^^^ i11)
    let i13 ← size + 1#usize
    let i14 ← i13 * k
    let i15 ← i14 + v1
    let i16 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i15
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        terms v1
    let i17 ← lift (i12 ^^^ i16)
    let v2 := index_mut_back i17
    ok (cont (iter1, e0, e1, v2))

/-- [ogive::stage::tables]: loop 4:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.tables_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (e0 : wipe.Wiped (alloc.vec.Vec Std.U64))
  (e1 : wipe.Wiped (alloc.vec.Vec Std.U64)) (v : alloc.vec.Vec Std.U64)
  (terms : wipe.Wiped (alloc.vec.Vec Std.U64)) (k : Std.Usize)
  (bits : Array Std.U128 2#usize) :
  Result ((wipe.Wiped (alloc.vec.Vec Std.U64)) × (wipe.Wiped (alloc.vec.Vec
    Std.U64)) × (wipe.Wiped (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, e01, e11, terms1) => stage.tables_loop3_loop0.body size v k
      bits iter1 e01 e11 terms1)
    (iter, e0, e1, terms)

/-- [ogive::stage::tables]: loop body 5:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.tables_loop3_loop1.body
  (size : Std.Usize) (s : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : pack.Bits)
  (own : wipe.Wiped (alloc.vec.Vec Std.U64))
  (cancel : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Bits ×
    (wipe.Wiped (alloc.vec.Vec Std.U64)) × (wipe.Wiped (alloc.vec.Vec
    Std.U64))) (pack.Bits × (wipe.Wiped (alloc.vec.Vec Std.U64)) × (wipe.Wiped
    (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, own, cancel))
  | some v1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v v1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        cancel k
    let i2 ← lift (i ^^^ i1)
    let i3 ← size * k
    let i4 ← i3 + v1
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) own
        i4
    let i6 ← stage.under switch.Rule.Rows
    let i7 ← lift (i5 &&& i6)
    let i8 ← lift (i2 ^^^ i7)
    let i9 ← i8 >>> k
    let i10 ← s - k
    let out1 ← pack.Bits.put out i9 i10
    ok (cont (iter1, out1, own, cancel))

/-- [ogive::stage::tables]: loop 5:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.tables_loop3_loop1
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize) (s : Std.Usize)
  (out : pack.Bits) (own : wipe.Wiped (alloc.vec.Vec Std.U64))
  (cancel : wipe.Wiped (alloc.vec.Vec Std.U64)) (v : alloc.vec.Vec Std.U64)
  (k : Std.Usize) :
  Result (pack.Bits × (wipe.Wiped (alloc.vec.Vec Std.U64)) × (wipe.Wiped
    (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, out1, own1, cancel1) => stage.tables_loop3_loop1.body size s v
      k iter1 out1 own1 cancel1)
    (iter, out, own, cancel)

/-- [ogive::stage::tables]: loop body 3:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.tables_loop3.body
  (i : Std.U8) (i1 : Std.U16) (p : params.Pieces) (a : Array Std.U64 2#usize)
  (i2 : Std.U64) (i3 : Std.U64) (i4 : Std.U32) (i5 : Std.U32) (i6 : Std.U32)
  (i7 : Std.U32) (i8 : Std.U64) (i9 : Std.U64) (i10 : Std.U64) (i11 : Std.U64)
  (i12 : Std.I64) (i13 : Std.I64) (i14 : Std.U32) (size : Std.Usize)
  (s : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (w1 : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) (out : pack.Bits)
  (e0 : wipe.Wiped (alloc.vec.Vec Std.U64))
  (e1 : wipe.Wiped (alloc.vec.Vec Std.U64))
  (own : wipe.Wiped (alloc.vec.Vec Std.U64))
  (far : wipe.Wiped (alloc.vec.Vec Std.U64))
  (cancel : wipe.Wiped (alloc.vec.Vec Std.U64))
  (terms : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec pool.Kit)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U8
    2#usize))) × pack.Bits × (wipe.Wiped (alloc.vec.Vec Std.U64)) × (wipe.Wiped
    (alloc.vec.Vec Std.U64)) × (wipe.Wiped (alloc.vec.Vec Std.U64)) ×
    (wipe.Wiped (alloc.vec.Vec Std.U64)) × (wipe.Wiped (alloc.vec.Vec Std.U64))
    × (wipe.Wiped (alloc.vec.Vec Std.U64))) pack.Bits)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Kit) w k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        2#usize)) w1 k
    let (e01, e11, terms1) ←
      stage.tables_loop3_loop0 { start := 0#usize, «end» := size } size e0 e1 v
        terms k k1.bits
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut terms1)
    let i15 ← Array.index_usize o1 0#usize
    let i16 ← lift (core.convert.num.FromU32U8.from i15)
    let i17 ← Array.index_usize o1 1#usize
    let i18 ← lift (core.convert.num.FromU32U8.from i17)
    let i19 ← lift (core.num.U32.wrapping_add i16 i18)
    let i20 ←
      params.Row.lo
        {
          number := i,
          n := i1,
          pieces := p,
          piece := a,
          v := i2,
          hid := i3,
          grid := i4,
          g := i5,
          bits := i6,
          a := i7,
          bnd := i8,
          level := i9,
          ln_mz := i10,
          nom := i11,
          tilt := i12,
          off := i13,
          nb := i14
        }
    let i21 ← lift (core.num.U32.wrapping_add i19 i20)
    let s2 ← stage.turn s1 i21
    let v1 := deref_mut_back s2
    let (out1, own1, cancel1) ←
      stage.tables_loop3_loop1 { start := 0#usize, «end» := size } size s out
        own cancel v1 k
    let i22 ← size * k
    let i23 ← k + 1#usize
    let i24 ← size * i23
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        far { start := i22, «end» := i24 }
    let i25 ← Array.index_usize o1 0#usize
    let i26 ← lift (core.convert.num.FromU32U8.from i25)
    let i27 ← stage.entry s3 i26
    let i28 ← stage.under switch.Rule.Rows
    let pad ← lift (i27 &&& i28)
    let i29 ← size + 1#usize
    let i30 ← i29 * k
    let i31 ← i30 + size
    let i32 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i31
    let i33 ← stage.under switch.Rule.Spare
    let i34 ← lift (i32 &&& i33)
    let i35 ← lift (pad ^^^ i34)
    let i36 ← i35 >>> k
    let i37 ← s - k
    let out2 ← pack.Bits.put out1 i36 i37
    ok (cont (iter1, w, w1, out2, e01, e11, own1, far, cancel1, v1))

/-- [ogive::stage::tables]: loop 3:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.tables_loop3
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (i1 : Std.U16)
  (p : params.Pieces) (a : Array Std.U64 2#usize) (i2 : Std.U64) (i3 : Std.U64)
  (i4 : Std.U32) (i5 : Std.U32) (i6 : Std.U32) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.U64) (i10 : Std.U64) (i11 : Std.U64) (i12 : Std.I64)
  (i13 : Std.I64) (i14 : Std.U32) (w : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (w1 : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) (size : Std.Usize)
  (s : Std.Usize) (out : pack.Bits) (e0 : wipe.Wiped (alloc.vec.Vec Std.U64))
  (e1 : wipe.Wiped (alloc.vec.Vec Std.U64)) (v : alloc.vec.Vec Std.U64)
  (own : wipe.Wiped (alloc.vec.Vec Std.U64))
  (far : wipe.Wiped (alloc.vec.Vec Std.U64))
  (cancel : wipe.Wiped (alloc.vec.Vec Std.U64))
  (terms : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result pack.Bits
  := do
  loop
    (fun (iter1, w2, w3, out1, e01, e11, own1, far1, cancel1, terms1) =>
      stage.tables_loop3.body i i1 p a i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13
      i14 size s v iter1 w2 w3 out1 e01 e11 own1 far1 cancel1 terms1)
    (iter, w, w1, out, e0, e1, own, far, cancel, terms)

/-- [ogive::stage::tables]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.tables
  (row : params.Row) (pool1 : pool.Pool) (list1 : list.List) (kit : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let size ← params.Row.circle row
  let width ← lift (UScalar.cast .Usize row.bits)
  let s := alloc.vec.Vec.len list1.stage.places
  let d := list1.stage.d
  let led ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link)
      pool1.links 0#usize
  let held ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link)
      pool1.links 1#usize
  let i ← stage.reply_bits row s
  let out ← pack.Bits.new i
  let (w, out1) ←
    stage.tables_loop0 { start := 0#usize, «end» := s } list1.opened kit
      list1.stage.places list1.stage.o width led out
  let out2 ←
    stage.tables_loop1 { start := 0#usize, «end» := s } list1.opened kit
      list1.stage.places width held out1
  let e0 ← stage.vectors led pool1.at d s
  let i1 ← pool1.at + 2#usize
  let i2 ← i1 % 3#usize
  let e1 ← stage.vectors held i2 d s
  let s1 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 122#u8, 101#u8, 114#u8, 111#u8 ]))
  let f ← link.Link.stream led s1
  let s2 ← lift (Array.to_slice d)
  let f1 ← frame.Framed.part f s2
  let i3 ← size + 1#usize
  let i4 ← s * i3
  let zero ← stage.words f1 i4
  let s3 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 122#u8, 101#u8, 114#u8, 111#u8 ]))
  let f2 ← link.Link.stream held s3
  let s4 ← lift (Array.to_slice d)
  let f3 ← frame.Framed.part f2 s4
  let i5 ← size + 1#usize
  let i6 ← s * i5
  let other ← stage.words f3 i6
  let s5 ←
    lift (Array.to_slice (Array.make 3#usize [ 114#u8, 111#u8, 119#u8 ]))
  let f4 ← link.Link.stream led s5
  let s6 ← lift (Array.to_slice d)
  let f5 ← frame.Framed.part f4 s6
  let i7 ← s * size
  let own ← stage.words f5 i7
  let s7 ←
    lift (Array.to_slice (Array.make 3#usize [ 114#u8, 111#u8, 119#u8 ]))
  let f6 ← link.Link.stream held s7
  let s8 ← lift (Array.to_slice d)
  let f7 ← frame.Framed.part f6 s8
  let i8 ← s * size
  let far ← stage.words f7 i8
  let cancel ← stage.cancelling led d s
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 size
  let terms ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i9 := alloc.vec.Vec.len zero
  let v1 ← stage.tables_loop2 { start := 0#usize, «end» := i9 } zero other
  let out3 ←
    stage.tables_loop3 { start := 0#usize, «end» := s } row.number row.n
      row.pieces row.piece row.v row.hid row.grid row.g row.bits row.a 
      row.bnd row.level row.ln_mz row.nom row.tilt row.off row.nb
      list1.stage.kits w size s out2 e0 e1 v1 own far cancel terms
  let v2 := out3.bytes
  let s9 := alloc.vec.Vec.deref v2
  alloc.slice.Slice.to_vec core.clone.CloneU8 s9

/-- [ogive::stage::long]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.long (d : frame.Framed) (x : Std.U64) : Result frame.Framed := do
  let a ← lift (core.num.U64.to_le_bytes x)
  let s ← lift (Array.to_slice a)
  frame.Framed.part d s

/-- [ogive::stage::claim]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.claim_loop0.body
  («at» : Std.Usize) (told : Slice Std.U8) (s : Std.Usize) (width : Std.Usize)
  (held : Std.Usize) (lacked : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize)))
  (o : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 2#usize))) × (wipe.Wiped (alloc.vec.Vec
    Std.U8))) ((wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) ×
    (wipe.Wiped (alloc.vec.Vec Std.U8))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (w, o))
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        2#usize)) w k
    let i ← Array.index_usize a 0#usize
    let i1 ← s * «at»
    let i2 ← i1 + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) o
        i2
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        2#usize)) w k
    let i3 ← Array.index_usize a1 1#usize
    let v := index_mut_back i
    let i4 ← s * held
    let i5 ← i4 + k
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        i5
    let i6 ← width * k
    let i7 ← pack.bits_at told i6 width
    let v1 := index_mut_back1 i3
    let i8 ← s * lacked
    let i9 ← i8 + k
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
        i9
    let i10 ← lift (UScalar.cast .U8 i7)
    let v2 := index_mut_back2 i10
    ok (cont (iter1, w, v2))

/-- [ogive::stage::claim]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.claim_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) (told : Slice Std.U8)
  (s : Std.Usize) (width : Std.Usize) (held : Std.Usize) (lacked : Std.Usize)
  (o : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, w1, o1) => stage.claim_loop0.body «at» told s width held
      lacked iter1 w1 o1)
    (iter, w, o)

/-- [ogive::stage::claim]: loop body 1:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.claim_loop1.body
  (i : Std.U8) (i1 : Std.U16) (p : params.Pieces) (a : Array Std.U64 2#usize)
  (i2 : Std.U64) (i3 : Std.U64) (i4 : Std.U32) (i5 : Std.U32) (i6 : Std.U32)
  (i7 : Std.U32) (i8 : Std.U64) (i9 : Std.U64) (i10 : Std.U64) (i11 : Std.U64)
  (i12 : Std.I64) (i13 : Std.I64) (i14 : Std.U32) («at» : Std.Usize)
  (s : Std.Usize) (size : Std.Usize) (held : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (o : wipe.Wiped (alloc.vec.Vec Std.U8))
  (pc : wipe.Wiped (Array Std.U64 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec pool.Kit)) × (wipe.Wiped (alloc.vec.Vec Std.U8)) ×
    (wipe.Wiped (Array Std.U64 3#usize))) ((wipe.Wiped (alloc.vec.Vec
    pool.Kit)) × (wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped (Array
    Std.U64 3#usize))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (w, o, pc))
  | some k =>
    let i15 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) o k
    let i16 ← lift (core.convert.num.FromU32U8.from i15)
    let i17 ← s + k
    let i18 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) o i17
    let i19 ← lift (core.convert.num.FromU32U8.from i18)
    let i20 ← lift (core.num.U32.wrapping_add i16 i19)
    let i21 ← 2#usize * s
    let i22 ← i21 + k
    let i23 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) o i22
    let i24 ← lift (core.convert.num.FromU32U8.from i23)
    let sum ← lift (core.num.U32.wrapping_add i20 i24)
    let i25 ←
      params.Row.lo
        {
          number := i,
          n := i1,
          pieces := p,
          piece := a,
          v := i2,
          hid := i3,
          grid := i4,
          g := i5,
          bits := i6,
          a := i7,
          bnd := i8,
          level := i9,
          ln_mz := i10,
          nom := i11,
          tilt := i12,
          off := i13,
          nb := i14
        }
    let i26 ← lift (core.num.U32.wrapping_add sum i25)
    let i27 ← lift (UScalar.cast .U32 size)
    let i28 ← i27 - 1#u32
    let v ← lift (i26 &&& i28)
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Kit) w k
    let i29 ← Array.index_usize k1.bits 0#usize
    let i30 ← stage.bit i29 v size
    let i31 ← i30 <<< k
    let i32 ← Array.index_usize pc «at»
    let i33 ← lift (i32 ||| i31)
    let a1 ← Array.update pc «at» i33
    let k2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Kit) w k
    let i34 ← Array.index_usize k2.bits 1#usize
    let i35 ← stage.bit i34 v size
    let i36 ← i35 <<< k
    let i37 ← Array.index_usize a1 held
    let i38 ← lift (i37 ||| i36)
    let a2 ← Array.update a1 held i38
    ok (cont (iter1, w, o, a2))

/-- [ogive::stage::claim]: loop 1:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.claim_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (i1 : Std.U16)
  (p : params.Pieces) (a : Array Std.U64 2#usize) (i2 : Std.U64) (i3 : Std.U64)
  (i4 : Std.U32) (i5 : Std.U32) (i6 : Std.U32) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.U64) (i10 : Std.U64) (i11 : Std.U64) (i12 : Std.I64)
  (i13 : Std.I64) (i14 : Std.U32) («at» : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec pool.Kit)) (s : Std.Usize) (size : Std.Usize)
  (held : Std.Usize) (o : wipe.Wiped (alloc.vec.Vec Std.U8))
  (pc : wipe.Wiped (Array Std.U64 3#usize)) :
  Result ((wipe.Wiped (alloc.vec.Vec pool.Kit)) × (wipe.Wiped (alloc.vec.Vec
    Std.U8)) × (wipe.Wiped (Array Std.U64 3#usize)))
  := do
  loop
    (fun (iter1, w1, o1, pc1) => stage.claim_loop1.body i i1 p a i2 i3 i4 i5 i6
      i7 i8 i9 i10 i11 i12 i13 i14 «at» s size held iter1 w1 o1 pc1)
    (iter, w, o, pc)

/-- [ogive::stage::claim]: loop body 2:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.claim_loop2.body
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (o : wipe.Wiped (alloc.vec.Vec Std.U8)) (d : frame.Framed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × frame.Framed) frame.Framed)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done d)
  | some m =>
    let i ← s * m
    let b ← switch.kept switch.Rule.Told
    let i1 ← lift (core.convert.num.FromUsizeBool.from b)
    let i2 ← m + i1
    let i3 ← s * i2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) o
        { start := i, «end» := i3 }
    let d1 ← frame.Framed.part d s1
    ok (cont (iter1, o, d1))

/-- [ogive::stage::claim]: loop 2:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.claim_loop2
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize)
  (o : wipe.Wiped (alloc.vec.Vec Std.U8)) (d : frame.Framed) :
  Result frame.Framed
  := do
  loop
    (fun (iter1, o1, d1) => stage.claim_loop2.body s iter1 o1 d1)
    (iter, o, d)

/-- [ogive::stage::claim]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.claim
  (row : params.Row) («at» : Std.Usize) (x : stage.Stage) (told : Slice Std.U8)
  (claimed : Std.U64) (count : Std.Usize) :
  Result ((core.result.Result Unit Abort) × stage.Stage)
  := do
  let s := alloc.vec.Vec.len x.places
  let width ← lift (UScalar.cast .Usize row.bits)
  let size ← params.Row.circle row
  let i ← s * width
  let b ← pack.holds_bits told i
  if b
  then
    let i1 ← «at» + 2#usize
    let held ← i1 % 3#usize
    let i2 ← «at» + 1#usize
    let lacked ← i2 % 3#usize
    let i3 ← 3#usize * s
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
    let o ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let a := Array.repeat 3#usize 0#u64
    let pc ←
      wipe.Wiped.new (Array.Insts.ZeroizeZeroize 3#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
    let (w, o1) ←
      stage.claim_loop0 { start := 0#usize, «end» := s } «at» x.o told s width
        held lacked o
    let (w1, o2, pc1) ←
      stage.claim_loop1 { start := 0#usize, «end» := count } row.number 
        row.n row.pieces row.piece row.v row.hid row.grid row.g row.bits 
        row.a row.bnd row.level row.ln_mz row.nom row.tilt row.off row.nb «at»
        x.kits s size held o1 pc
    let i4 ← Array.index_usize pc1 «at»
    let i5 ← Array.index_usize pc1 held
    let i6 ← lift (i4 ^^^ i5)
    let i7 ← lift (i6 ^^^ claimed)
    let a1 ← Array.update pc1 lacked i7
    let i8 ← stage.under switch.Rule.Pieces
    let i9 ← stage.under switch.Rule.Earlier
    let i10 ← lift (i9 ||| claimed)
    let read ← lift (i8 &&& i10)
    let s1 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 99#u8, 108#u8, 97#u8, 105#u8, 109#u8 ]))
    let f ← frame.h params.Form.Three s1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) x.d ()
    let d ← frame.Framed.part f s2
    let d1 ← stage.claim_loop2 { start := 0#usize, «end» := 3#usize } s o2 d
    let i11 ← lift (UScalar.cast .U16 count)
    let f1 ← frame.Framed.word d1 i11
    let d2 ← stage.long f1 claimed
    let i12 ← Array.index_usize a1 0#usize
    let i13 ← lift (i12 &&& read)
    let f2 ← stage.long d2 i13
    let i14 ← Array.index_usize a1 1#usize
    let i15 ← lift (i14 &&& read)
    let f3 ← stage.long f2 i15
    let i16 ← Array.index_usize a1 2#usize
    let i17 ← lift (i16 &&& read)
    let f4 ← stage.long f3 i17
    let w2 ← frame.Framed.secret 64#usize f4
    ok (core.result.Result.Ok (), { x with d := w2, kits := w1, o := w })
  else ok (core.result.Result.Err Abort.Malformed, x)

/-- [ogive::stage::true_coin]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.true_coin_loop.body
  (pool1 : pool.Pool) (d1 : Array Std.U8 64#usize) (coin : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some m =>
    let i ← 2#usize * m
    let i1 ← pool1.at + i
    let group1 ← i1 % 3#usize
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link)
        pool1.links m
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        pool1.places group1
    let piece1 ← list.half l d1 i2
    let b ← switch.kept switch.Rule.Halves
    let piece2 ←
      if b
      then
        do
        let (s, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) piece1 ()
        let l1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link)
            pool1.links m
        let i3 ← group1 + 1#usize
        let i4 ← i3 % 3#usize
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
            pool1.places i4
        let w ← list.half l1 d1 i5
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
        let s2 ← wipe.xor s s1
        let a := index_mut_back s2
        ok a
      else ok piece1
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) piece2 ()
    let i3 ← 32#usize * group1
    let i4 ← group1 + 1#usize
    let i5 ← 32#usize * i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) coin { start := i3, «end» := i5 }
    let b1 ← wipe.same s s1
    ok (cont (iter1, fine && b1))

/-- [ogive::stage::true_coin]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.true_coin_loop
  (iter : core.ops.range.Range Std.Usize) (pool1 : pool.Pool)
  (d1 : Array Std.U8 64#usize) (coin : Slice Std.U8) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => stage.true_coin_loop.body pool1 d1 coin iter1 fine1)
    (iter, fine)

/-- [ogive::stage::true_coin]:
    Source: 'ogive/src/stage.rs' -/
@[reducible]
def _root_.ogive.stage.true_coin
  (pool1 : pool.Pool) (d1 : Array Std.U8 64#usize) (coin : Slice Std.U8) :
  Result Bool
  := do
  stage.true_coin_loop { start := 0#usize, «end» := 2#usize } pool1 d1 coin
    true

/-- [ogive::stage::enter]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.enter_loop0.body
  (g : group.Group) (a : Array Std.U8 16#usize) (a1 : Array Std.U8 16#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i : Std.Usize)
  (v : alloc.vec.Vec keeper.Attempt) (s : list.Step)
  (v1 : alloc.vec.Vec Std.U8) (a4 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s1 : stage.Stage) (c : chain.Chain) (iter : core.ops.range.Range Std.Usize)
  (places : alloc.vec.Vec Std.Usize) (picks : alloc.vec.Vec group.Pick)
  (hashes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec group.Pick) × (alloc.vec.Vec Std.U8))
    ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec group.Pick) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (places, picks, hashes))
  | some k =>
    let o1 ←
      list.List.pick
        {
          «name» := a,
          pool := a1,
          d1 := a2,
          mu := a3,
          slots := i,
          attempts := v,
          step := s,
          coin := v1,
          opened := a4,
          done := i1,
          stage := s1,
          chain := c
        } g k
    match o1 with
    | none => ok (cont (iter1, places, picks, hashes))
    | some p =>
      let s2 ← lift (Array.to_slice p.ctilde)
      let hashes1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 hashes s2
      let places1 ← alloc.vec.Vec.push places k
      let picks1 ← alloc.vec.Vec.push picks p
      ok (cont (iter1, places1, picks1, hashes1))

/-- [ogive::stage::enter]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.enter_loop0
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (a : Array Std.U8 16#usize) (a1 : Array Std.U8 16#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i : Std.Usize)
  (v : alloc.vec.Vec keeper.Attempt) (s : list.Step)
  (v1 : alloc.vec.Vec Std.U8) (a4 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s1 : stage.Stage) (c : chain.Chain) (places : alloc.vec.Vec Std.Usize)
  (picks : alloc.vec.Vec group.Pick) (hashes : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec group.Pick) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, places1, picks1, hashes1) => stage.enter_loop0.body g a a1 a2
      a3 i v s v1 a4 i1 s1 c iter1 places1 picks1 hashes1)
    (iter, places, picks, hashes)

/-- [ogive::stage::enter]: loop body 1:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.enter_loop1.body
  (pool1 : pool.Pool) (kit : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kits : wipe.Wiped (alloc.vec.Vec pool.Kit)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec pool.Kit))) (pool.Pool × (wipe.Wiped (alloc.vec.Vec
    pool.Kit))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pool1, kits))
  | some k =>
    let v := pool1.kits
    let i ← kit + k
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Kit) v i
    let i1 ← kit + k
    let k2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Kit) v i1
    let v1 ← alloc.vec.Vec.push kits { k1 with bits := k2.bits }
    ok (cont (iter1, v1))

/-- [ogive::stage::enter]: loop 1:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.enter_loop1
  (iter : core.ops.range.Range Std.Usize) (pool1 : pool.Pool) (kit : Std.Usize)
  (kits : wipe.Wiped (alloc.vec.Vec pool.Kit)) :
  Result (pool.Pool × (wipe.Wiped (alloc.vec.Vec pool.Kit)))
  := do
  loop
    (fun (iter1, kits1) => stage.enter_loop1.body pool1 kit iter1 kits1)
    (iter, kits)

/-- [ogive::stage::enter]: loop body 2:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.enter_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec pool.Kit)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec pool.Kit))) (wipe.Wiped (alloc.vec.Vec pool.Kit)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some m =>
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice pool.Kit)
        w m
    let k1 ← pool.Kit.Insts.ZeroizeZeroize.zeroize k
    let v := index_mut_back k1
    ok (cont (iter1, v))

/-- [ogive::stage::enter]: loop 2:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.enter_loop2
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec pool.Kit)) :
  Result (wipe.Wiped (alloc.vec.Vec pool.Kit))
  := do
  loop
    (fun (iter1, w1) => stage.enter_loop2.body iter1 w1)
    (iter, w)

/-- [ogive::stage::enter]: loop body 4:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.enter_loop3_loop0.body
  (g : group.Group) (v : alloc.vec.Vec rime.parts.Vector)
  (v1 : alloc.vec.Vec keeper.Attempt) (places : alloc.vec.Vec Std.Usize)
  (picks : alloc.vec.Vec group.Pick) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (kits : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (o : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec pool.Kit)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U8
    2#usize)))) (group.Group × (wipe.Wiped (alloc.vec.Vec pool.Kit)) ×
    (wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize)))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (g, kits, o))
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keeper.Attempt) v1 i
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Drawn)
        a.drawn m
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice group.Pick)
        picks k
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        rime.parts.Vector) v m
    let w ← rime.parts.times 65#u8 p.c v2
    let i1 ← score.count g.scale x.y w x.noise
    let count ← lift (IScalar.hcast .U8 i1)
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Kit) kits
        k
    let i2 ← Array.index_usize k1.mask m
    let i3 ← lift (core.num.U8.wrapping_add i2 count)
    let i4 ← params.Row.circle g.terms.row
    let i5 ← i4 - 1#usize
    let i6 ← lift (UScalar.cast .U8 i5)
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 2#usize)) o k
    let i7 ← lift (i3 &&& i6)
    let a2 ← Array.update a1 m i7
    let v3 := index_mut_back a2
    ok (cont (iter1, kits, v3))

/-- [ogive::stage::enter]: loop 4:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.enter_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (v : alloc.vec.Vec rime.parts.Vector) (v1 : alloc.vec.Vec keeper.Attempt)
  (places : alloc.vec.Vec Std.Usize) (picks : alloc.vec.Vec group.Pick)
  (kits : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (o : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) (k : Std.Usize) :
  Result (group.Group × (wipe.Wiped (alloc.vec.Vec pool.Kit)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 2#usize))))
  := do
  loop
    (fun (iter1, kits1, o1) => stage.enter_loop3_loop0.body g v v1 places picks
      k iter1 kits1 o1)
    (iter, kits, o)

/-- [ogive::stage::enter]: loop body 3:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.enter_loop3.body
  (v : alloc.vec.Vec rime.parts.Vector) (v1 : alloc.vec.Vec keeper.Attempt)
  (places : alloc.vec.Vec Std.Usize) (picks : alloc.vec.Vec group.Pick)
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (kits : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (o : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × group.Group ×
    (wipe.Wiped (alloc.vec.Vec pool.Kit)) × (wipe.Wiped (alloc.vec.Vec (Array
    Std.U8 2#usize)))) ((wipe.Wiped (alloc.vec.Vec pool.Kit)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 2#usize)))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (kits, o))
  | some k =>
    let (g1, kits1, o2) ←
      stage.enter_loop3_loop0 { start := 0#usize, «end» := 2#usize } g v v1
        places picks kits o k
    ok (cont (iter1, g1, kits1, o2))

/-- [ogive::stage::enter]: loop 3:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.enter_loop3
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (v : alloc.vec.Vec rime.parts.Vector) (v1 : alloc.vec.Vec keeper.Attempt)
  (places : alloc.vec.Vec Std.Usize) (picks : alloc.vec.Vec group.Pick)
  (kits : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (o : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) :
  Result ((wipe.Wiped (alloc.vec.Vec pool.Kit)) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.U8 2#usize))))
  := do
  loop
    (fun (iter1, g1, kits1, o1) => stage.enter_loop3.body v v1 places picks
      iter1 g1 kits1 o1)
    (iter, g, kits, o)

/-- [ogive::stage::enter]: loop body 6:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.enter_loop4_loop0.body
  (g : group.Group) (pool1 : pool.Pool) (v : alloc.vec.Vec keeper.Attempt)
  (places : alloc.vec.Vec Std.Usize) (picks : alloc.vec.Vec group.Pick)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kits : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (o : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec pool.Kit)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U8
    2#usize)))) (group.Group × pool.Pool × (wipe.Wiped (alloc.vec.Vec
    pool.Kit)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize)))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (g, pool1, kits, o))
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keeper.Attempt) v i
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Drawn)
        a.drawn m
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice group.Pick)
        picks k
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        rime.parts.Vector) pool1.shares m
    let w ← rime.parts.times 65#u8 p.c v1
    let i1 ← score.count g.scale x.y w x.noise
    let count ← lift (IScalar.hcast .U8 i1)
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Kit) kits
        k
    let i2 ← Array.index_usize k1.mask m
    let i3 ← lift (core.num.U8.wrapping_add i2 count)
    let i4 ← params.Row.circle g.terms.row
    let i5 ← i4 - 1#usize
    let i6 ← lift (UScalar.cast .U8 i5)
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 2#usize)) o k
    let i7 ← lift (i3 &&& i6)
    let a2 ← Array.update a1 m i7
    let v2 := index_mut_back a2
    ok (cont (iter1, kits, v2))

/-- [ogive::stage::enter]: loop 6:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.enter_loop4_loop0
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (pool1 : pool.Pool)
  (v : alloc.vec.Vec keeper.Attempt) (places : alloc.vec.Vec Std.Usize)
  (picks : alloc.vec.Vec group.Pick)
  (kits : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (o : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) (k : Std.Usize) :
  Result (group.Group × pool.Pool × (wipe.Wiped (alloc.vec.Vec pool.Kit)) ×
    (wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))))
  := do
  loop
    (fun (iter1, kits1, o1) => stage.enter_loop4_loop0.body g pool1 v places
      picks k iter1 kits1 o1)
    (iter, kits, o)

/-- [ogive::stage::enter]: loop body 5:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.enter_loop4.body
  (v : alloc.vec.Vec keeper.Attempt) (places : alloc.vec.Vec Std.Usize)
  (picks : alloc.vec.Vec group.Pick) (iter : core.ops.range.Range Std.Usize)
  (g : group.Group) (pool1 : pool.Pool)
  (kits : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (o : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × group.Group ×
    pool.Pool × (wipe.Wiped (alloc.vec.Vec pool.Kit)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 2#usize)))) (pool.Pool × (wipe.Wiped
    (alloc.vec.Vec pool.Kit)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U8
    2#usize)))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (pool1, kits, o))
  | some k =>
    let (g1, pool2, kits1, o2) ←
      stage.enter_loop4_loop0 { start := 0#usize, «end» := 2#usize } g pool1 v
        places picks kits o k
    ok (cont (iter1, g1, pool2, kits1, o2))

/-- [ogive::stage::enter]: loop 5:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.enter_loop4
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (pool1 : pool.Pool)
  (v : alloc.vec.Vec keeper.Attempt) (places : alloc.vec.Vec Std.Usize)
  (picks : alloc.vec.Vec group.Pick)
  (kits : wipe.Wiped (alloc.vec.Vec pool.Kit))
  (o : wipe.Wiped (alloc.vec.Vec (Array Std.U8 2#usize))) :
  Result (pool.Pool × (wipe.Wiped (alloc.vec.Vec pool.Kit)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 2#usize))))
  := do
  loop
    (fun (iter1, g1, pool2, kits1, o1) => stage.enter_loop4.body v places picks
      iter1 g1 pool2 kits1 o1)
    (iter, g, pool1, kits, o)

/-- [ogive::stage::enter]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.enter
  (g : group.Group) (pool1 : pool.Pool) (list1 : list.List) (n : Std.Usize)
  (kit : Std.Usize) :
  Result (pool.Pool × list.List)
  := do
  let i ← list1.done + n
  let (places, picks, hashes) ←
    stage.enter_loop0 { start := list1.done, «end» := i } g list1.name
      list1.pool list1.d1 list1.mu list1.slots list1.attempts list1.step
      list1.coin list1.opened list1.done list1.stage list1.chain
      (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new group.Pick)
      (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.len places
  let v := alloc.vec.Vec.with_capacity pool.Kit s
  let kits ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pool.Kit.Insts.ZeroizeZeroize) v
  let a := Array.repeat 2#usize 0#u8
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 2#usize core.clone.CloneU8) a s
  let o ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 2#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v1
  let (pool2, kits1) ←
    stage.enter_loop1 { start := 0#usize, «end» := s } pool1 kit kits
  let b ← switch.kept switch.Rule.Counter
  if b
  then
    let i1 ← lift (core.convert.num.FromUsizeU16.from pool2.counter)
    let i2 ← kit + s
    let w ← stage.enter_loop2 { start := i1, «end» := i2 } pool2.kits
    let i3 ← kit + s
    let i4 ← lift (UScalar.cast .U16 i3)
    let (kits2, o1) ←
      stage.enter_loop3 { start := 0#usize, «end» := s } g pool2.shares
        list1.attempts places picks kits1 o
    let s1 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 115#u8, 116#u8, 97#u8, 103#u8, 101#u8 ]))
    let f ← frame.h params.Form.Three s1
    let a1 := list1.stage.d
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let f1 ← frame.Framed.part f s2
    let i5 ← lift (UScalar.cast .U16 n)
    let f2 ← frame.Framed.word f1 i5
    let i6 ← lift (UScalar.cast .U16 kit)
    let f3 ← frame.Framed.word f2 i6
    let s3 := alloc.vec.Vec.deref hashes
    let f4 ← frame.Framed.part f3 s3
    let w1 ← frame.Framed.secret 64#usize f4
    let i7 ← list1.done + n
    ok ({ pool2 with kits := w, counter := i4 },
      {
        list1
          with
          done := i7,
          stage :=
            { list1.stage with d := w1, places, picks, kits := kits2, o := o1 }
      })
  else
    let (pool3, kits2, o1) ←
      stage.enter_loop4 { start := 0#usize, «end» := s } g pool2 list1.attempts
        places picks kits1 o
    let s1 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 115#u8, 116#u8, 97#u8, 103#u8, 101#u8 ]))
    let f ← frame.h params.Form.Three s1
    let a1 := list1.stage.d
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let f1 ← frame.Framed.part f s2
    let i1 ← lift (UScalar.cast .U16 n)
    let f2 ← frame.Framed.word f1 i1
    let i2 ← lift (UScalar.cast .U16 kit)
    let f3 ← frame.Framed.word f2 i2
    let s3 := alloc.vec.Vec.deref hashes
    let f4 ← frame.Framed.part f3 s3
    let w ← frame.Framed.secret 64#usize f4
    let i3 ← list1.done + n
    ok (pool3,
      {
        list1
          with
          done := i3,
          stage :=
            { list1.stage with d := w, places, picks, kits := kits2, o := o1 }
      })

/-- [ogive::stage::key]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.key
  (s : signer.Signer) (l : Std.U16) (owner : Std.U16)
  (lb : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a ← signer.Signer.key s l
  let i ← lift (core.convert.num.FromU32U16.from owner)
  frame.f 32#usize a frame.SEAL i lb

/-- [ogive::stage::covered]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.covered
  (s : signer.Signer) (l : Std.U16) (lacked : link.Link)
  (lb : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let sent ← stage.key s l l lb
  let b ← switch.kept switch.Rule.Cover
  if b
  then
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) sent ()
    let s2 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 99#u8, 111#u8, 118#u8, 101#u8, 114#u8 ]))
    let f ← link.Link.stream lacked s2
    let s3 ← lift (Array.to_slice lb)
    let f1 ← frame.Framed.part f s3
    let w ← frame.Framed.secret 32#usize f1
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let s5 ← wipe.xor s1 s4
    let a := index_mut_back s5
    ok a
  else ok sent

/-- [ogive::stage::coded]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.coded_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (led : wipe.Wiped (alloc.vec.Vec Std.U32))
  (held : wipe.Wiped (alloc.vec.Vec Std.U32))
  (m : wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U32)) × (wipe.Wiped (alloc.vec.Vec Std.U32)) ×
    (wipe.Wiped (alloc.vec.Vec Std.U32))) (wipe.Wiped (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some p =>
    let i1 ← params.HALF_Z
    let q ← p + i1
    let (v, v1, v2, iter2, i2) ←
      if i = 0#usize
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            led p
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            held p
        let i5 ← halves.add i3 i4 params.P
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            held q
        let i7 ← halves.sub i5 i6 params.P
        let i8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) m
            p
        let i9 ← halves.add i7 i8 params.P
        ok (led, held, m, iter1, i9)
      else
        do
        let i3 ←
          if i = 1#usize
          then
            do
            let i4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) held q
            let i5 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) led q
            let i6 ← halves.add i4 i5 params.P
            let i7 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) led p
            let i8 ← halves.sub i6 i7 params.P
            let i9 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) m p
            halves.add i8 i9 params.P
          else
            do
            let i4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) held p
            let i5 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) led q
            let i6 ← halves.add i4 i5 params.P
            let i7 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) m p
            halves.sub i6 i7 params.P
        ok (led, held, m, iter1, i3)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v2 p
    let v3 := index_mut_back i2
    ok (cont (iter2, v, v1, v3))

/-- [ogive::stage::coded]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.coded_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (led : wipe.Wiped (alloc.vec.Vec Std.U32))
  (held : wipe.Wiped (alloc.vec.Vec Std.U32))
  (m : wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, led1, held1, m1) => stage.coded_loop.body i iter1 led1 held1
      m1)
    (iter, led, held, m)

/-- [ogive::stage::coded]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.coded
  (pool1 : pool.Pool) (list1 : list.List) (k : Std.Usize)
  (lb : Array Std.U8 64#usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U32))
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      list1.stage.places k
  let x ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Attempt)
      list1.attempts i
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice group.Pick)
      list1.stage.picks k
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Drawn)
      x.drawn 0#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      rime.parts.Vector) pool1.shares 0#usize
  let v1 ← rime.parts.times 65#u8 p.c v
  let led ← response.respond d.y v1 response.THIRD
  let d1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Drawn)
      x.drawn 1#usize
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      rime.parts.Vector) pool1.shares 1#usize
  let v3 ← rime.parts.times 65#u8 p.c v2
  let held ← response.respond d1.y v3 response.THIRD
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 98#u8, 108#u8, 105#u8, 110#u8, 100#u8 ]))
  let f ← frame.h params.Form.Three s
  let a := pool1.common
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice lb)
  let f2 ← frame.Framed.part f1 s2
  let m ← response.mask f2
  let i1 ← params.HALF_Z
  stage.coded_loop { start := 0#usize, «end» := i1 } pool1.at led held m

/-- [ogive::stage::{ogive::keeper::Keeper}::score]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.Keeper.score
  (self : keeper.Keeper) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keeper.Keeper)
  := do
  let r ← keeper.head request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, self1) ← keeper.Keeper.take_list self val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← keeper.Keeper.pool self1 val1.pool
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (pool1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            pool.Pool) self1.pools val2
        let r3 ← pack.Reader.new Abort.Malformed
        let (r4, r5) ← pack.Reader.skip r3 request 16#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r6, r7) ← pack.Reader.byte r5 request
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let n ← lift (core.convert.num.FromUsizeU8.from val3)
            let (r8, r9) ← pack.Reader.word r7 request
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let kit ← lift (core.convert.num.FromUsizeU16.from val4)
              let (r10, _) ← pack.Reader.rest r9 request
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let b ←
                  core.cmp.PartialEq.ne.trait_default
                    params.Form.Insts.CoreCmpPartialEqForm self1.s.g.terms.form
                    params.Form.Three
                if b
                then
                  let v := index_mut_back pool1
                  ok (core.result.Result.Err Abort.Refused,
                    { self1 with pools := v })
                else
                  let b1 ←
                    list.Step.Insts.CoreCmpPartialEqStep.eq val1.step
                      list.Step.Released
                  if b1
                  then
                    let v := index_mut_back pool1
                    ok (core.result.Result.Err Abort.Refused,
                      { self1 with pools := v })
                  else
                    let b2 ←
                      list.Step.Insts.CoreCmpPartialEqStep.eq val1.step
                        list.Step.Tested
                    if b2
                    then
                      let s := alloc.vec.Vec.len val1.stage.places
                      let s1 := alloc.vec.Vec.deref val5
                      let (r11, s2) ←
                        stage.claim self1.s.g.terms.row pool1.at val1.stage s1
                          0#u64 s
                      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r11
                      match cf7 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let places : Bool ←
                          if n >= 1#usize
                          then
                            do
                            let i ← val1.done + n
                            let i1 := alloc.vec.Vec.len val1.attempts
                            ok (i <= i1)
                          else ok false
                        if places
                        then
                          let i ←
                            lift (core.convert.num.FromUsizeU16.from
                              pool1.counter)
                          if kit < i
                          then
                            let v := index_mut_back pool1
                            ok (core.result.Result.Err Abort.Refused,
                              { self1 with pools := v })
                          else
                            let i1 ← kit + n
                            let v := pool1.kits
                            let i2 := alloc.vec.Vec.len v
                            if i1 > i2
                            then
                              let v1 := index_mut_back pool1
                              ok (core.result.Result.Err Abort.Refused,
                                { self1 with pools := v1 })
                            else
                              let a ← stage.asked s2.pb request
                              let (pool2, list1) ←
                                stage.enter self1.s.g pool1
                                  { val1 with stage := { s2 with pb := a } } n
                                  kit
                              let out ←
                                stage.tables self1.s.g.terms.row pool2 list1
                                  kit
                              let v1 ←
                                alloc.vec.Vec.push self1.lists
                                  { list1 with step := list.Step.Tested }
                              let v2 := index_mut_back pool2
                              ok (core.result.Result.Ok out,
                                { self1 with pools := v2, lists := v1 })
                        else
                          let v := index_mut_back pool1
                          ok (core.result.Result.Err Abort.Refused,
                            { self1 with pools := v })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r12 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            Abort) residual
                        let v := index_mut_back pool1
                        ok (r12, { self1 with pools := v })
                    else
                      let i := alloc.vec.Vec.len val5
                      if i != 96#usize
                      then
                        let v := index_mut_back pool1
                        ok (core.result.Result.Err Abort.Malformed,
                          { self1 with pools := v })
                      else
                        let s := alloc.vec.Vec.deref val5
                        let b3 ← stage.true_coin pool1 val1.d1 s
                        if b3
                        then
                          let s1 := alloc.vec.Vec.deref val5
                          let a ← list.opened self1.s.g val1.d1 s1
                          let w ←
                            wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
                              (zeroize.Zeroize.Blanket
                              U8.Insts.ZeroizeDefaultIsZeroes)) a
                          let places : Bool ←
                            if n >= 1#usize
                            then
                              do
                              let i1 ← val1.done + n
                              let i2 := alloc.vec.Vec.len val1.attempts
                              ok (i1 <= i2)
                            else ok false
                          if places
                          then
                            let i1 ←
                              lift (core.convert.num.FromUsizeU16.from
                                pool1.counter)
                            if kit < i1
                            then
                              let v := index_mut_back pool1
                              ok (core.result.Result.Err Abort.Refused,
                                { self1 with pools := v })
                            else
                              let i2 ← kit + n
                              let v := pool1.kits
                              let i3 := alloc.vec.Vec.len v
                              if i2 > i3
                              then
                                let v1 := index_mut_back pool1
                                ok (core.result.Result.Err Abort.Refused,
                                  { self1 with pools := v1 })
                              else
                                let a1 ← stage.asked val1.stage.pb request
                                let (pool2, list1) ←
                                  stage.enter self1.s.g pool1
                                    {
                                      val1
                                        with
                                        coin := val5,
                                        opened := a,
                                        stage :=
                                          { val1.stage with d := w, pb := a1 }
                                    } n kit
                                let out ←
                                  stage.tables self1.s.g.terms.row pool2 list1
                                    kit
                                let v1 ←
                                  alloc.vec.Vec.push self1.lists
                                    { list1 with step := list.Step.Tested }
                                let v2 := index_mut_back pool2
                                ok (core.result.Result.Ok out,
                                  { self1 with pools := v2, lists := v1 })
                          else
                            let v := index_mut_back pool1
                            ok (core.result.Result.Err Abort.Refused,
                              { self1 with pools := v })
                        else
                          let v := index_mut_back pool1
                          ok (core.result.Result.Err Abort.Nobody,
                            { self1 with pools := v })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r11 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                let v := index_mut_back pool1
                ok (r11, { self1 with pools := v })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r10 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              let v := index_mut_back pool1
              ok (r10, { self1 with pools := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r8 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            let v := index_mut_back pool1
            ok (r8, { self1 with pools := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          let v := index_mut_back pool1
          ok (r6, { self1 with pools := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [ogive::stage::{ogive::keeper::Keeper}::release]: loop body 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.Keeper.release_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (m : wipe.Wiped (alloc.vec.Vec Std.U32))
  (mask : wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U32)) × (wipe.Wiped (alloc.vec.Vec Std.U32)))
    (wipe.Wiped (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) m p
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) mask
        p
    let i2 ← halves.add i i1 params.P
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) m
        p
    let v := index_mut_back i2
    ok (cont (iter1, v, mask))

/-- [ogive::stage::{ogive::keeper::Keeper}::release]: loop 0:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.Keeper.release_loop0
  (iter : core.ops.range.Range Std.Usize)
  (m : wipe.Wiped (alloc.vec.Vec Std.U32))
  (mask : wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, m1, mask1) => stage.Keeper.release_loop0.body iter1 m1 mask1)
    (iter, m, mask)

/-- [ogive::stage::{ogive::keeper::Keeper}::release]: loop body 1:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop_body]
def _root_.ogive.stage.Keeper.release_loop1.body
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (i3 : Std.U16)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.U16) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec rime.parts.Vector) (a5 : Array Std.U8 14#usize)
  (v7 : alloc.vec.Vec Std.U16) (i4 : Std.Usize) (v8 : alloc.vec.Vec link.Link)
  (a6 : Array Std.U8 64#usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a7 =>
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a7
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v7 i5
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a7
    let i7 ← i4 + 1#usize
    let i8 ← i7 % 3#usize
    let i9 ← lift (core.convert.num.FromUsizeBool.from (i6 = i8))
    let lacked ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link) v8
        i9
    let w1 ←
      stage.covered
        {
          g :=
            {
              terms :=
                { form := f, row := r, t := i, n := i1, team := i2, blocks := v
                },
              did := a,
              gid := a1,
              sid := a2,
              ids := v1,
              images := v2,
              a := m,
              pk := v3,
              tr := a3,
              «public» := pk,
              steering := s,
              sampler := s1,
              scale := s2,
              trials := a4
            },
          i := i3,
          keys := v4,
          held := v5,
          seeds := w,
          pieces := v6,
          _fill := a5
        } l lacked a6
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
    ok (cont (iter1, out1))

/-- [ogive::stage::{ogive::keeper::Keeper}::release]: loop 1:
    Source: 'ogive/src/stage.rs' -/
@[rust_loop]
def _root_.ogive.stage.Keeper.release_loop1
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (i3 : Std.U16)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.U16) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec rime.parts.Vector) (a5 : Array Std.U8 14#usize)
  (v7 : alloc.vec.Vec Std.U16) (i4 : Std.Usize) (v8 : alloc.vec.Vec link.Link)
  (a6 : Array Std.U8 64#usize) (others : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => stage.Keeper.release_loop1.body f r i i1 i2 v a a1 a2
      v1 v2 m v3 a3 pk s s1 s2 a4 i3 v4 v5 w v6 a5 v7 i4 v8 a6 others iter1
      out1)
    (iter, out)

/-- [ogive::stage::{ogive::keeper::Keeper}::release]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.Keeper.release
  (self : keeper.Keeper) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keeper.Keeper)
  := do
  let r ← keeper.head request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, self1) ← keeper.Keeper.take_list self val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← keeper.Keeper.pool self1 val1.pool
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let pool1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Pool)
            self1.pools val2
        let r3 ← pack.Reader.new Abort.Malformed
        let (r4, r5) ← pack.Reader.skip r3 request 16#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r6, r7) ← pack.Reader.byte r5 request
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let k ← lift (core.convert.num.FromUsizeU8.from val3)
            let (r8, _) ← pack.Reader.rest r7 request
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let b ←
                core.cmp.PartialEq.ne.trait_default
                  params.Form.Insts.CoreCmpPartialEqForm self1.s.g.terms.form
                  params.Form.Three
              if b
              then ok (core.result.Result.Err Abort.Refused, self1)
              else
                let b1 ←
                  core.cmp.PartialEq.ne.trait_default
                    list.Step.Insts.CoreCmpPartialEqStep val1.step
                    list.Step.Tested
                if b1
                then ok (core.result.Result.Err Abort.Refused, self1)
                else
                  if k < 1#usize
                  then ok (core.result.Result.Err Abort.Refused, self1)
                  else
                    let i := alloc.vec.Vec.len val1.stage.places
                    if k > i
                    then ok (core.result.Result.Err Abort.Refused, self1)
                    else
                      let s := alloc.vec.Vec.deref val4
                      let i1 ← k - 1#usize
                      let i2 ← 1#u64 <<< i1
                      let (r9, s1) ←
                        stage.claim self1.s.g.terms.row pool1.at val1.stage s
                          i2 k
                      let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r9
                      match cf6 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let s2 ←
                          lift (Array.to_slice
                            (Array.make 4#usize [
                              99#u8, 97#u8, 108#u8, 108#u8
                              ]))
                        let f ← frame.h params.Form.Three s2
                        let a := s1.d
                        let s3 ←
                          core.array.Array.index (core.ops.index.IndexSlice
                            (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                            a ()
                        let f1 ← frame.Framed.part f s3
                        let i3 ← lift (UScalar.cast .U16 k)
                        let f2 ← frame.Framed.word f1 i3
                        let lb ← frame.Framed.secret 64#usize f2
                        let a1 ← stage.asked s1.pb request
                        let others ← link.partners params.Form.Three pool1.at
                        let i4 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice Std.Usize)
                            others 0#usize
                        let i5 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice Std.U16)
                            pool1.places i4
                        let «seal» ← stage.key self1.s i5 self1.s.i lb
                        let (s4, index_mut_back) ←
                          core.array.Array.index_mut
                            (core.ops.index.IndexMutSlice
                            (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                            «seal» ()
                        let i6 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice Std.Usize)
                            others 1#usize
                        let i7 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice Std.U16)
                            pool1.places i6
                        let w ← stage.key self1.s i7 self1.s.i lb
                        let s5 ←
                          core.array.Array.index (core.ops.index.IndexSlice
                            (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                            w ()
                        let s6 ← wipe.xor s4 s5
                        let i8 ← k - 1#usize
                        let m ←
                          stage.coded pool1
                            { val1 with stage := { s1 with pb := a1 } } i8 lb
                        let a2 := index_mut_back s6
                        let s7 ←
                          core.array.Array.index (core.ops.index.IndexSlice
                            (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                            a2 ()
                        let mask ← stage.sealing a1 self1.s.i s7
                        let i9 ← params.HALF_Z
                        let m1 ←
                          stage.Keeper.release_loop0
                            { start := 0#usize, «end» := i9 } m mask
                        let i10 ← params.PART
                        let i11 ← i10 + 64#usize
                        let out := alloc.vec.Vec.with_capacity Std.U8 i11
                        let s8 := alloc.vec.Vec.deref m1
                        let w1 ← response.packed s8
                        let s9 := alloc.vec.Vec.deref w1
                        let out1 ←
                          alloc.vec.Vec.extend_from_slice core.clone.CloneU8
                            out s9
                        let out2 ←
                          stage.Keeper.release_loop1
                            { start := 0#usize, «end» := 2#usize }
                            self1.s.g.terms.form self1.s.g.terms.row
                            self1.s.g.terms.t self1.s.g.terms.n
                            self1.s.g.terms.team self1.s.g.terms.blocks
                            self1.s.g.did self1.s.g.gid self1.s.g.sid
                            self1.s.g.ids self1.s.g.images self1.s.g.a
                            self1.s.g.pk self1.s.g.tr self1.s.g.public
                            self1.s.g.steering self1.s.g.sampler
                            self1.s.g.scale self1.s.g.trials self1.s.i
                            self1.s.keys self1.s.held self1.s.seeds
                            self1.s.pieces self1.s._fill pool1.places 
                            pool1.at pool1.links lb others out1
                        let i12 ← k - 1#usize
                        let called ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice Std.Usize)
                            s1.places i12
                        let s10 ← stage.Stage.new a1
                        let v ←
                          alloc.vec.Vec.push self1.lists
                            {
                              val1
                                with
                                step := list.Step.Released,
                                stage :=
                                  { s10 with d := lb, «seal» := a2, called }
                            }
                        ok (core.result.Result.Ok out2,
                          { self1 with lists := v })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r10 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            Abort) residual
                        ok (r10, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r9, self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r8 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r8, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r6, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [ogive::stage::{ogive::keeper::Keeper}::reclaim]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.Keeper.reclaim
  (self : keeper.Keeper) (request : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keeper.Keeper)
  := do
  let r ← keeper.head request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, self1) ← keeper.Keeper.take_list self val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := Slice.len request
      if i != 48#usize
      then ok (core.result.Result.Err Abort.Malformed, self1)
      else
        let b ←
          core.cmp.PartialEq.ne.trait_default
            list.Step.Insts.CoreCmpPartialEqStep val1.step list.Step.Released
        if b
        then ok (core.result.Result.Err Abort.Refused, self1)
        else
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
              { start := 16#usize }
          let a := val1.stage.seal
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
          let b1 ← wipe.same s s1
          if b1
          then
            let b2 ← switch.kept switch.Rule.Mark
            let i1 ← lift (core.convert.num.FromUsizeBool.from b2)
            let i2 ← val1.stage.called + i1
            let (later, _) ←
              alloc.vec.Vec.split_off core.core.clone.CloneGlobal val1.attempts
                i2
            let (v, _) ← alloc.vec.Vec.append Global self1.free later
            ok (core.result.Result.Ok (), { self1 with free := v })
          else
            let b2 ← switch.kept switch.Rule.Showing
            if b2
            then ok (core.result.Result.Err Abort.Nobody, self1)
            else
              let b3 ← switch.kept switch.Rule.Mark
              let i1 ← lift (core.convert.num.FromUsizeBool.from b3)
              let i2 ← val1.stage.called + i1
              let (later, _) ←
                alloc.vec.Vec.split_off core.core.clone.CloneGlobal
                  val1.attempts i2
              let (v, _) ← alloc.vec.Vec.append Global self1.free later
              ok (core.result.Result.Ok (), { self1 with free := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

end ogive
