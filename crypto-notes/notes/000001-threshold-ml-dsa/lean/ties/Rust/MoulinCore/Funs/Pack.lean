-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Funs.Field
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::pack::put]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.put_loop.body
  (word : Std.U64) (count : Std.U32) (out : alloc.vec.Vec Std.U8) (k : Std.U32)
  :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U32) (alloc.vec.Vec
    Std.U8))
  := do
  if k < count
  then
    let i ← 8#u32 * k
    let i1 ← word >>> i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let k1 ← k + 1#u32
    ok (cont (out1, k1))
  else ok (done out)

/-- [moulin_core::pack::put]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.put_loop
  (out : alloc.vec.Vec Std.U8) (word : Std.U64) (count : Std.U32) (k : Std.U32)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (out1, k1) => pack.put_loop.body word count out1 k1)
    (out, k)

/-- [moulin_core::pack::put]:
    Source: 'moulin/core/src/pack.rs' -/
@[reducible]
def _root_.moulin_core.pack.put
  (out : alloc.vec.Vec Std.U8) (word : Std.U64) (count : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  pack.put_loop out word count 0#u32

/-- [moulin_core::pack::{moulin_core::pack::Writer}::end]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Writer.end
  (self : pack.Writer) (out : alloc.vec.Vec Std.U8) (count : Std.Usize)
  (vector : pack.Vector) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U64 self.pending)
  let i1 ← core.num.U32.div_ceil self.held 8#u32
  let out1 ← pack.put out i i1
  let i2 ← core.hint.black_box self.over
  massert (i2 = 0#u128)
  let bits ← lift (UScalar.cast .Usize vector.bits)
  let i3 ← count * bits
  let i4 ← vector.count * bits
  massert (i3 = i4)
  ok out1

/-- [moulin_core::pack::{moulin_core::pack::Writer}::push]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Writer.push
  (self : pack.Writer) (out : alloc.vec.Vec Std.U8) (value : Std.U64)
  (bits : Std.U32) :
  Result (pack.Writer × (alloc.vec.Vec Std.U8))
  := do
  let i ← lift (UScalar.cast .U128 value)
  let i1 ← i >>> bits
  let i2 ← lift (self.over ||| i1)
  let i3 ← lift (UScalar.cast .U128 value)
  let i4 ← i3 <<< self.held
  let i5 ← lift (self.pending ||| i4)
  let i6 ← self.held + bits
  if i6 >= 64#u32
  then
    let i7 ← lift (UScalar.cast .U64 i5)
    let out1 ← pack.put out i7 8#u32
    let i8 ← i5 >>> 64#i32
    let i9 ← i6 - 64#u32
    ok ({ pending := i8, held := i9, «over» := i2 }, out1)
  else ok ({ pending := i5, held := i6, «over» := i2 }, out)

/-- [moulin_core::pack::{moulin_core::pack::Writer}::new]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Writer.new : Result pack.Writer := do
  ok { pending := 0#u128, held := 0#u32, «over» := 0#u128 }

/-- [moulin_core::pack::{moulin_core::pack::Vector}::len]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.len (self : pack.Vector) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize self.bits)
  let i1 ← self.count * i
  core.num.Usize.div_ceil i1 8#usize

/-- [moulin_core::pack::{moulin_core::pack::Vector}::write_words]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.Vector.write_words_loop.body
  (self : pack.Vector) (values : Slice Std.U64) (out : alloc.vec.Vec Std.U8)
  (writer : pack.Writer) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × pack.Writer × Std.Usize)
    (pack.Vector × (alloc.vec.Vec Std.U8) × pack.Writer))
  := do
  let i1 := Slice.len values
  if i < i1
  then
    let i2 ← Slice.index_usize values i
    let (writer1, out1) ← pack.Writer.push writer out i2 self.bits
    let i3 ← i + 1#usize
    ok (cont (out1, writer1, i3))
  else ok (done (self, out, writer))

/-- [moulin_core::pack::{moulin_core::pack::Vector}::write_words]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.Vector.write_words_loop
  (self : pack.Vector) (out : alloc.vec.Vec Std.U8) (values : Slice Std.U64)
  (writer : pack.Writer) (i : Std.Usize) :
  Result (pack.Vector × (alloc.vec.Vec Std.U8) × pack.Writer)
  := do
  loop
    (fun (out1, writer1, i1) => pack.Vector.write_words_loop.body self values
      out1 writer1 i1)
    (out, writer, i)

/-- [moulin_core::pack::{moulin_core::pack::Vector}::write_words]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.write_words
  (self : pack.Vector) (out : alloc.vec.Vec Std.U8) (values : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let writer ← pack.Writer.new
  let i ← pack.Vector.len self
  let out1 ← alloc.vec.Vec.reserve Global out i
  let (self1, out2, writer1) ←
    pack.Vector.write_words_loop self out1 values writer 0#usize
  let i1 := Slice.len values
  pack.Writer.end writer1 out2 i1 self1

/-- [moulin_core::pack::{moulin_core::pack::Vector}::integers]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.integers
  (count : Std.Usize) (bits : Std.U32) : Result pack.Vector := do
  ok { count, bits, modulus := 0#u64 }

/-- [moulin_core::pack::word]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.word_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize) (word : Std.U64) (k : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  if k < 8#usize
  then
    let i ← «at» + k
    let i1 := Slice.len bytes
    let word1 ←
      if i < i1
      then
        do
        let i2 ← «at» + k
        let i3 ← Slice.index_usize bytes i2
        let i4 ← lift (UScalar.cast .U64 i3)
        let i5 ← 8#usize * k
        let i6 ← i4 <<< i5
        ok (word ||| i6)
      else ok word
    let k1 ← k + 1#usize
    ok (cont (word1, k1))
  else ok (done word)

/-- [moulin_core::pack::word]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.word_loop
  (bytes : Slice Std.U8) («at» : Std.Usize) (word : Std.U64) (k : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (word1, k1) => pack.word_loop.body bytes «at» word1 k1)
    (word, k)

/-- [moulin_core::pack::word]:
    Source: 'moulin/core/src/pack.rs' -/
@[reducible]
def _root_.moulin_core.pack.word (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  pack.word_loop bytes «at» 0#u64 0#usize

/-- [moulin_core::pack::{moulin_core::pack::Reader}::take]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Reader.take
  (self : pack.Reader) (bytes : Slice Std.U8) (bits : Std.U32) :
  Result (Std.U64 × pack.Reader)
  := do
  let i ← self.start / 8#usize
  let i1 := Slice.len bytes
  massert (i <= i1)
  let i2 ← lift (UScalar.cast .Usize bits)
  let i3 ← self.start + i2
  let (i4, i5, i6) ←
    if self.held < bits
    then
      do
      let i7 ← pack.word bytes self.at
      let i8 ← lift (UScalar.cast .U128 i7)
      let i9 ← i8 <<< self.held
      let i10 ← lift (self.pending ||| i9)
      let i11 ← self.held + 64#u32
      let i12 ← self.at + 8#usize
      ok (i10, i11, i12)
    else ok (self.pending, self.held, self.at)
  let i7 ← 1#u128 <<< bits
  let i8 ← i7 - 1#u128
  let i9 ← lift (i4 &&& i8)
  let value ← lift (UScalar.cast .U64 i9)
  let i10 ← i4 >>> bits
  let i11 ← i5 - bits
  ok (value, { pending := i10, held := i11, «at» := i6, start := i3 })

/-- [moulin_core::pack::{moulin_core::pack::Reader}::new]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Reader.new : Result pack.Reader := do
  ok { pending := 0#u128, held := 0#u32, «at» := 0#usize, start := 0#usize }

/-- [moulin_core::pack::{moulin_core::pack::Vector}::read_words]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.Vector.read_words_loop.body
  (i : Std.Usize) (i1 : Std.U32) (bytes : Slice Std.U8) (reader : pack.Reader)
  (values : alloc.vec.Vec Std.U64) (i2 : Std.Usize) :
  Result (ControlFlow (pack.Reader × (alloc.vec.Vec Std.U64) × Std.Usize)
    (alloc.vec.Vec Std.U64))
  := do
  if i2 < i
  then
    let (i3, reader1) ← pack.Reader.take reader bytes i1
    let values1 ← alloc.vec.Vec.push values i3
    let i4 ← i2 + 1#usize
    ok (cont (reader1, values1, i4))
  else ok (done values)

/-- [moulin_core::pack::{moulin_core::pack::Vector}::read_words]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.Vector.read_words_loop
  (i : Std.Usize) (i1 : Std.U32) (bytes : Slice Std.U8) (reader : pack.Reader)
  (values : alloc.vec.Vec Std.U64) (i2 : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (reader1, values1, i3) => pack.Vector.read_words_loop.body i i1 bytes
      reader1 values1 i3)
    (reader, values, i2)

/-- [moulin_core::pack::{moulin_core::pack::Vector}::read_words]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.read_words
  (self : pack.Vector) (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let reader ← pack.Reader.new
  let values := alloc.vec.Vec.with_capacity Std.U64 self.count
  pack.Vector.read_words_loop self.count self.bits bytes reader values 0#usize

/-- [moulin_core::pack::{impl core::clone::Clone for moulin_core::pack::Vector}::clone]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.Insts.CoreCloneClone.clone
  (self : pack.Vector) : Result pack.Vector := do
  ok self

/-- Trait implementation: [moulin_core::pack::{impl core::clone::Clone for moulin_core::pack::Vector}]
    Source: 'moulin/core/src/pack.rs' -/
@[reducible]
def _root_.moulin_core.pack.Vector.Insts.CoreCloneClone : core.clone.Clone pack.Vector := {
  clone := pack.Vector.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_core::pack::{impl core::marker::Copy for moulin_core::pack::Vector}]
    Source: 'moulin/core/src/pack.rs' -/
@[reducible]
def _root_.moulin_core.pack.Vector.Insts.CoreMarkerCopy : core.marker.Copy pack.Vector := {
  cloneInst := pack.Vector.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_core::pack::{impl core::marker::StructuralPartialEq for moulin_core::pack::Vector}]
    Source: 'moulin/core/src/pack.rs' -/
@[reducible]
def _root_.moulin_core.pack.Vector.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq pack.Vector := {
}

/-- [moulin_core::pack::{impl core::cmp::PartialEq<moulin_core::pack::Vector> for moulin_core::pack::Vector}::eq]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.Insts.CoreCmpPartialEqVector.eq
  (self : pack.Vector) (other : pack.Vector) : Result Bool := do
  if self.bits = other.bits
  then
    if self.modulus = other.modulus
    then ok (self.count = other.count)
    else ok false
  else ok false

/-- Trait implementation: [moulin_core::pack::{impl core::cmp::PartialEq<moulin_core::pack::Vector> for moulin_core::pack::Vector}]
    Source: 'moulin/core/src/pack.rs' -/
@[reducible]
impl_def pack.Vector.Insts.CoreCmpPartialEqVector : core.cmp.PartialEq
  pack.Vector pack.Vector := {
  eq := pack.Vector.Insts.CoreCmpPartialEqVector.eq
  ne := core.cmp.PartialEq.ne.trait_default
    pack.Vector.Insts.CoreCmpPartialEqVector
}

/-- [moulin_core::pack::{impl core::cmp::Eq for moulin_core::pack::Vector}::assert_fields_are_eq]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.Insts.CoreCmpEq.assert_fields_are_eq
  (self : pack.Vector) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::pack::{impl core::cmp::Eq for moulin_core::pack::Vector}]
    Source: 'moulin/core/src/pack.rs' -/
@[reducible]
def _root_.moulin_core.pack.Vector.Insts.CoreCmpEq : core.cmp.Eq pack.Vector := {
  partialEqInst := pack.Vector.Insts.CoreCmpPartialEqVector
  assert_fields_are_eq := pack.Vector.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_core::pack::{moulin_core::pack::Vector}::values]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.values (count : Std.Usize) : Result pack.Vector := do
  let i ← field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
  ok
    { count, bits := field.Fp.Insts.Moulin_coreFieldScalar.BITS, modulus := i }

/-- [moulin_core::pack::{moulin_core::pack::Vector}::values_q]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.values_q (count : Std.Usize) : Result pack.Vector := do
  let i ← field.Fq.Insts.Moulin_coreFieldScalar.MODULUS
  ok
    { count, bits := field.Fq.Insts.Moulin_coreFieldScalar.BITS, modulus := i }

/-- [moulin_core::pack::{moulin_core::pack::Vector}::of]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.of
  {F : Type} (fieldScalarInst : field.Scalar F) (count : Std.Usize) :
  Result pack.Vector
  := do
  let i ← fieldScalarInst.BITS
  let i1 ← fieldScalarInst.MODULUS
  ok { count, bits := i, modulus := i1 }

/-- [moulin_core::pack::{moulin_core::pack::Vector}::bytes]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.bytes (count : Std.Usize) : Result pack.Vector := do
  pack.Vector.integers count 8#u32

/-- [moulin_core::pack::{moulin_core::pack::Vector}::write_values]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.Vector.write_values_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (self : pack.Vector)
  (values : Slice F) (out : alloc.vec.Vec Std.U8) (writer : pack.Writer)
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × pack.Writer × Std.Usize)
    (pack.Vector × (alloc.vec.Vec Std.U8) × pack.Writer))
  := do
  let i1 := Slice.len values
  if i < i1
  then
    let t ← Slice.index_usize values i
    let i2 ← fieldScalarInst.value t
    let (writer1, out1) ← pack.Writer.push writer out i2 self.bits
    let i3 ← i + 1#usize
    ok (cont (out1, writer1, i3))
  else ok (done (self, out, writer))

/-- [moulin_core::pack::{moulin_core::pack::Vector}::write_values]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.Vector.write_values_loop
  {F : Type} (fieldScalarInst : field.Scalar F) (self : pack.Vector)
  (out : alloc.vec.Vec Std.U8) (values : Slice F) (writer : pack.Writer)
  (i : Std.Usize) :
  Result (pack.Vector × (alloc.vec.Vec Std.U8) × pack.Writer)
  := do
  loop
    (fun (out1, writer1, i1) => pack.Vector.write_values_loop.body
      fieldScalarInst self values out1 writer1 i1)
    (out, writer, i)

/-- [moulin_core::pack::{moulin_core::pack::Vector}::write_values]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.write_values
  {F : Type} (fieldScalarInst : field.Scalar F) (self : pack.Vector)
  (out : alloc.vec.Vec Std.U8) (values : Slice F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let writer ← pack.Writer.new
  let i ← pack.Vector.len self
  let out1 ← alloc.vec.Vec.reserve Global out i
  let (self1, out2, writer1) ←
    pack.Vector.write_values_loop fieldScalarInst self out1 values writer
      0#usize
  let i1 := Slice.len values
  pack.Writer.end writer1 out2 i1 self1

/-- [moulin_core::pack::{moulin_core::pack::Vector}::over]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.Vector.over_loop.body
  (i : Std.Usize) (i1 : Std.U32) (bytes : Slice Std.U8) (top : Std.U64)
  (reader : pack.Reader) («over» : Std.U64) (i2 : Std.Usize) :
  Result (ControlFlow (pack.Reader × Std.U64 × Std.Usize) Std.U64)
  := do
  if i2 < i
  then
    let (i3, reader1) ← pack.Reader.take reader bytes i1
    let i4 ← lift (core.num.U64.wrapping_sub top i3)
    let over1 ← lift («over» ||| i4)
    let i5 ← i2 + 1#usize
    ok (cont (reader1, over1, i5))
  else ok (done «over»)

/-- [moulin_core::pack::{moulin_core::pack::Vector}::over]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.Vector.over_loop
  (i : Std.Usize) (i1 : Std.U32) (bytes : Slice Std.U8) (reader : pack.Reader)
  (top : Std.U64) («over» : Std.U64) (i2 : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (reader1, over1, i3) => pack.Vector.over_loop.body i i1 bytes top
      reader1 over1 i3)
    (reader, «over», i2)

/-- [moulin_core::pack::{moulin_core::pack::Vector}::over]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.over
  (self : pack.Vector) (bytes : Slice Std.U8) : Result Std.U64 := do
  let reader ← pack.Reader.new
  let top ← self.modulus - 1#u64
  pack.Vector.over_loop self.count self.bits bytes reader top 0#u64 0#usize

/-- [moulin_core::pack::{moulin_core::pack::Vector}::holds]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.holds
  (self : pack.Vector) (bytes : Slice Std.U8) : Result Bool := do
  let i ← lift (UScalar.cast .Usize self.bits)
  let i1 ← self.count * i
  let used ← i1 % 8#usize
  let free : Bool ←
    if self.modulus = 0#u64
    then ok true
    else
      do
      let i2 ← lift (UScalar.cast .U128 self.modulus)
      let i3 ← 1#u128 <<< self.bits
      ok (i2 = i3)
  let closed : Bool ←
    if used = 0#usize
    then ok true
    else
      do
      let b ← core.slice.Slice.is_empty bytes
      if b
      then ok false
      else
        let i2 := Slice.len bytes
        let i3 ← i2 - 1#usize
        let i4 ← Slice.index_usize bytes i3
        let i5 ← i4 >>> used
        ok (i5 = 0#u8)
  if closed
  then
    if free
    then ok true
    else
      let i2 ← pack.Vector.over self bytes
      let i3 ← core.hint.black_box i2
      let i4 ← i3 >>> 63#i32
      ok (i4 = 0#u64)
  else ok false

/-- [moulin_core::pack::write_values]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.write_values
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let v ← pack.Vector.of fieldScalarInst i
  pack.Vector.write_values fieldScalarInst v (alloc.vec.Vec.new Std.U8) values

/-- [moulin_core::pack::read_into]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.read_into_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (bytes : Slice Std.U8)
  (count : Std.Usize) (values : alloc.vec.Vec F) (reader : pack.Reader)
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec F) × pack.Reader × Std.Usize)
    (alloc.vec.Vec F))
  := do
  if i < count
  then
    let i1 ← fieldScalarInst.BITS
    let (i2, reader1) ← pack.Reader.take reader bytes i1
    let t ← fieldScalarInst.reduce i2
    let values1 ← alloc.vec.Vec.push values t
    let i3 ← i + 1#usize
    ok (cont (values1, reader1, i3))
  else ok (done values)

/-- [moulin_core::pack::read_into]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.read_into_loop
  {F : Type} (fieldScalarInst : field.Scalar F) (bytes : Slice Std.U8)
  (values : alloc.vec.Vec F) (count : Std.Usize) (reader : pack.Reader)
  (i : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (values1, reader1, i1) => pack.read_into_loop.body fieldScalarInst
      bytes count values1 reader1 i1)
    (values, reader, i)

/-- [moulin_core::pack::read_into]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.read_into
  {F : Type} (fieldScalarInst : field.Scalar F) (bytes : Slice Std.U8)
  (values : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len bytes
  let i1 ← 8#usize * i
  let i2 ← fieldScalarInst.BITS
  let i3 ← lift (UScalar.cast .Usize i2)
  let count ← i1 / i3
  let reader ← pack.Reader.new
  let values1 ← alloc.vec.Vec.reserve Global values count
  pack.read_into_loop fieldScalarInst bytes values1 count reader 0#usize

/-- [moulin_core::pack::read_values]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.read_values
  {F : Type} (fieldScalarInst : field.Scalar F) (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec F)
  := do
  pack.read_into fieldScalarInst bytes (alloc.vec.Vec.new F)

/-- [moulin_core::pack::len]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.len_loop.body
  (vectors : Slice pack.Vector) (len : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i1 := Slice.len vectors
  if i < i1
  then
    let v ← Slice.index_usize vectors i
    let i2 ← pack.Vector.len v
    let len1 ← len + i2
    let i3 ← i + 1#usize
    ok (cont (len1, i3))
  else ok (done len)

/-- [moulin_core::pack::len]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.len_loop
  (vectors : Slice pack.Vector) (len : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (len1, i1) => pack.len_loop.body vectors len1 i1)
    (len, i)

/-- [moulin_core::pack::len]:
    Source: 'moulin/core/src/pack.rs' -/
@[reducible]
def _root_.moulin_core.pack.len (vectors : Slice pack.Vector) : Result Std.Usize := do
  pack.len_loop vectors 0#usize 0#usize

/-- [moulin_core::pack::fits]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.fits_loop.body
  (vectors : Slice pack.Vector) (bytes : Slice Std.U8) (fits : Bool)
  («at» : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize × Std.Usize) Bool)
  := do
  if fits
  then
    let i1 := Slice.len vectors
    if i < i1
    then
      let v ← Slice.index_usize vectors i
      let i2 ← pack.Vector.len v
      let «end» ← «at» + i2
      let v1 ← Slice.index_usize vectors i
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := «at», «end» }
      let fits1 ← pack.Vector.holds v1 s
      let i3 ← i + 1#usize
      ok (cont (fits1, «end», i3))
    else ok (done true)
  else ok (done false)

/-- [moulin_core::pack::fits]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.fits_loop
  (vectors : Slice pack.Vector) (bytes : Slice Std.U8) (fits : Bool)
  («at» : Std.Usize) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (fits1, at1, i1) => pack.fits_loop.body vectors bytes fits1 at1 i1)
    (fits, «at», i)

/-- [moulin_core::pack::fits]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.fits
  (vectors : Slice pack.Vector) (bytes : Slice Std.U8) : Result Bool := do
  let i := Slice.len bytes
  let i1 ← pack.len vectors
  pack.fits_loop vectors bytes (i = i1) 0#usize 0#usize

/-- [moulin_core::pack::{moulin_core::pack::Vector}::write_wide]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.Vector.write_wide_loop.body
  (i : Std.U32) (values : Slice Std.U128) (out : alloc.vec.Vec Std.U8)
  (writer : pack.Writer) (i1 : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × pack.Writer × Std.Usize)
    ((alloc.vec.Vec Std.U8) × pack.Writer))
  := do
  let i2 := Slice.len values
  if i1 < i2
  then
    let i3 ← Slice.index_usize values i1
    let i4 ← lift (UScalar.cast .U64 i3)
    let (writer1, out1) ← pack.Writer.push writer out i4 64#u32
    let i5 ← Slice.index_usize values i1
    let i6 ← i5 >>> 64#i32
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← i - 64#u32
    let (writer2, out2) ← pack.Writer.push writer1 out1 i7 i8
    let i9 ← i1 + 1#usize
    ok (cont (out2, writer2, i9))
  else ok (done (out, writer))

/-- [moulin_core::pack::{moulin_core::pack::Vector}::write_wide]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.Vector.write_wide_loop
  (i : Std.U32) (out : alloc.vec.Vec Std.U8) (values : Slice Std.U128)
  (writer : pack.Writer) (i1 : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × pack.Writer)
  := do
  loop
    (fun (out1, writer1, i2) => pack.Vector.write_wide_loop.body i values out1
      writer1 i2)
    (out, writer, i1)

/-- [moulin_core::pack::{moulin_core::pack::Vector}::write_wide]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.write_wide
  (self : pack.Vector) (out : alloc.vec.Vec Std.U8) (values : Slice Std.U128) :
  Result (alloc.vec.Vec Std.U8)
  := do
  massert (64#u32 < self.bits)
  massert (self.bits <= 128#u32)
  let writer ← pack.Writer.new
  let i ← pack.Vector.len self
  let out1 ← alloc.vec.Vec.reserve Global out i
  let (out2, writer1) ←
    pack.Vector.write_wide_loop self.bits out1 values writer 0#usize
  let i1 := Slice.len values
  pack.Writer.end writer1 out2 i1 self

/-- [moulin_core::pack::{moulin_core::pack::Vector}::read_wide]: loop body 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop_body]
def _root_.moulin_core.pack.Vector.read_wide_loop.body
  (i : Std.Usize) (i1 : Std.U32) (bytes : Slice Std.U8) (reader : pack.Reader)
  (values : alloc.vec.Vec Std.U128) (i2 : Std.Usize) :
  Result (ControlFlow (pack.Reader × (alloc.vec.Vec Std.U128) × Std.Usize)
    (alloc.vec.Vec Std.U128))
  := do
  if i2 < i
  then
    let (low, reader1) ← pack.Reader.take reader bytes 64#u32
    let i3 ← i1 - 64#u32
    let (high, reader2) ← pack.Reader.take reader1 bytes i3
    let i4 ← lift (UScalar.cast .U128 low)
    let i5 ← lift (UScalar.cast .U128 high)
    let i6 ← i5 <<< 64#i32
    let i7 ← lift (i4 ||| i6)
    let values1 ← alloc.vec.Vec.push values i7
    let i8 ← i2 + 1#usize
    ok (cont (reader2, values1, i8))
  else ok (done values)

/-- [moulin_core::pack::{moulin_core::pack::Vector}::read_wide]: loop 0:
    Source: 'moulin/core/src/pack.rs' -/
@[rust_loop]
def _root_.moulin_core.pack.Vector.read_wide_loop
  (i : Std.Usize) (i1 : Std.U32) (bytes : Slice Std.U8) (reader : pack.Reader)
  (values : alloc.vec.Vec Std.U128) (i2 : Std.Usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (reader1, values1, i3) => pack.Vector.read_wide_loop.body i i1 bytes
      reader1 values1 i3)
    (reader, values, i2)

/-- [moulin_core::pack::{moulin_core::pack::Vector}::read_wide]:
    Source: 'moulin/core/src/pack.rs' -/
def _root_.moulin_core.pack.Vector.read_wide
  (self : pack.Vector) (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U128)
  := do
  massert (64#u32 < self.bits)
  massert (self.bits <= 128#u32)
  let reader ← pack.Reader.new
  let values := alloc.vec.Vec.with_capacity Std.U128 self.count
  pack.Vector.read_wide_loop self.count self.bits bytes reader values 0#usize

end moulin_core
