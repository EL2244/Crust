-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Hash
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::wire::word]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.word (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let eight := Array.repeat 8#usize 0#u8
  let i := Slice.len bytes
  let eight1 ←
    if «at» < i
    then
      do
      let i1 := Slice.len bytes
      let i2 ← i1 - «at»
      let «end» ← if i2 < 8#usize
                  then ok (Slice.len bytes)
                  else «at» + 8#usize
      let i3 ← «end» - «at»
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) eight
          { «end» := i3 }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := «at», «end» }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      ok (index_mut_back s2)
    else ok eight
  ok (core.num.U64.from_le_bytes eight1)

/-- [graupel::wire::length]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.length
  (count : Std.Usize) (modulus : Std.U64) : Result Std.Usize := do
  let i ← hash.width modulus
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← count * i1
  let i3 ← i2 + 7#usize
  i3 / 8#usize

/-- [graupel::wire::read]: loop body 0:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop_body]
def _root_.graupel.wire.read_loop.body
  (bytes : Slice Std.U8) (modulus : Std.U64) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (pending : Std.U128)
  (held : Std.U32) («at» : Std.Usize) («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × Std.U128 × Std.U32 × Std.Usize × Std.U64)
    ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × Std.U128 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, pending, «over»))
  | some i =>
    let (pending1, held1, at1) ←
      if held < bits
      then
        do
        let i1 ← wire.word bytes «at»
        let i2 ← lift (UScalar.cast .U128 i1)
        let i3 ← i2 <<< held
        let pending2 ← lift (pending ||| i3)
        let held2 ← held + 64#u32
        let at2 ← «at» + 8#usize
        ok (pending2, held2, at2)
      else ok (pending, held, «at»)
    let i1 ← lift (UScalar.cast .U64 pending1)
    let i2 ← 64#u32 - bits
    let i3 ← core.num.U64.MAX >>> i2
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) values
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let i4 ← lift (i1 &&& i3)
    let pending2 ← pending1 >>> bits
    let held2 ← held1 - bits
    let i5 ← modulus - 1#u64
    let v1 := index_mut_back i4
    let values1 := deref_mut_back v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) values1
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2 i
    let i7 ← lift (core.num.U64.wrapping_sub i5 i6)
    let over1 ← lift («over» ||| i7)
    ok (cont (iter1, values1, pending2, held2, at1, over1))

/-- [graupel::wire::read]: loop 0:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop]
def _root_.graupel.wire.read_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (modulus : Std.U64) (bits : Std.U32)
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (pending : Std.U128)
  (held : Std.U32) («at» : Std.Usize) («over» : Std.U64) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × Std.U128 × Std.U64)
  := do
  loop
    (fun (iter1, values1, pending1, held1, at1, over1) => wire.read_loop.body
      bytes modulus bits iter1 values1 pending1 held1 at1 over1)
    (iter, values, pending, held, «at», «over»)

/-- [graupel::wire::read]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.read
  (bytes : Slice Std.U8) (count : Std.Usize) (modulus : Std.U64) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) Abort)
  := do
  let i := Slice.len bytes
  let i1 ← wire.length count modulus
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let bits ← hash.width modulus
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
    let values ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
    let (values1, pending, «over») ←
      wire.read_loop { start := 0#usize, «end» := count } bytes modulus bits
        values 0#u128 0#u32 0#usize 0#u64
    let i2 ← core.hint.black_box «over»
    let i3 ← i2 >>> 63#i32
    if i3 = 0#u64
    then
      if pending = 0#u128
      then ok (core.result.Result.Ok values1)
      else ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [graupel::wire::piece]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.piece
  (bytes : Slice Std.U8) (size : Std.Usize) (i : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i1 ← size * i
  let i2 ← i + 1#usize
  let i3 ← size * i2
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) bytes { start := i1, «end» := i3 }

/-- [graupel::wire::put]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.put
  (out : alloc.vec.Vec Std.U8) (word : Std.U64) (count : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U64.to_le_bytes word)
  let i ← lift (UScalar.cast .Usize count)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := i }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [graupel::wire::write]: loop body 0:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop_body]
def _root_.graupel.wire.write_loop.body
  (values : Slice Std.U64) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (pending : Std.U128) (held : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U128 × Std.U32) ((alloc.vec.Vec Std.U8) × Std.U128 ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, pending, held))
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← i2 <<< held
    let pending1 ← lift (pending ||| i3)
    let held1 ← held + bits
    if held1 >= 64#u32
    then
      let i4 ← lift (UScalar.cast .U64 pending1)
      let out1 ← wire.put out i4 8#u32
      let pending2 ← pending1 >>> 64#i32
      let held2 ← held1 - 64#u32
      ok (cont (iter1, out1, pending2, held2))
    else ok (cont (iter1, out, pending1, held1))

/-- [graupel::wire::write]: loop 0:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop]
def _root_.graupel.wire.write_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice Std.U64) (bits : Std.U32) (pending : Std.U128)
  (held : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
  := do
  loop
    (fun (iter1, out1, pending1, held1) => wire.write_loop.body values bits
      iter1 out1 pending1 held1)
    (iter, out, pending, held)

/-- [graupel::wire::write]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.write
  (out : alloc.vec.Vec Std.U8) (values : Slice Std.U64) (modulus : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let bits ← hash.width modulus
  let i := Slice.len values
  let (out1, pending, held) ←
    wire.write_loop { start := 0#usize, «end» := i } out values bits 0#u128
      0#u32
  let i1 ← lift (UScalar.cast .U64 pending)
  let i2 ← held + 7#u32
  let i3 ← i2 / 8#u32
  wire.put out1 i1 i3

end graupel
