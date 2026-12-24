-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.CoreSrcSliceCmp
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.HashTypes
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::part]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.Stream.part
  (self : hash.Stream) (out : Slice Std.U8) (done1 : Std.Usize) :
  Result (Std.Usize × hash.Stream × (Slice Std.U8))
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.held
  let i := alloc.vec.Vec.len v
  let self1 ← if self.at = i
              then hash.Stream.refill self
              else ok self
  let i1 := Slice.len out
  let wanted ← i1 - done1
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self1.held
  let i2 := alloc.vec.Vec.len v1
  let left ← i2 - self1.at
  let count ← if wanted < left
              then ok wanted
              else ok left
  let i3 ← done1 + count
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
      { start := done1, «end» := i3 }
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self1.held
  let i4 ← self1.at + count
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v2
      { start := self1.at, «end» := i4 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i5 ← self1.at + count
  let out1 := index_mut_back s2
  ok (count, { self1 with «at» := i5 }, out1)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::read]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.Stream.read_loop.body
  (self : hash.Stream) (out : Slice Std.U8) (done1 : Std.Usize) :
  Result (ControlFlow (hash.Stream × (Slice Std.U8) × Std.Usize) (hash.Stream ×
    (Slice Std.U8)))
  := do
  let i := Slice.len out
  if done1 < i
  then
    let (i1, self1, out1) ← hash.Stream.part self out done1
    let done2 ← done1 + i1
    ok (cont (self1, out1, done2))
  else ok (done (self, out))

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::read]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.Stream.read_loop
  (self : hash.Stream) (out : Slice Std.U8) (done1 : Std.Usize) :
  Result (hash.Stream × (Slice Std.U8))
  := do
  loop
    (fun (self1, out1, done2) => hash.Stream.read_loop.body self1 out1 done2)
    (self, out, done1)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::read]:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[reducible]
def _root_.moulin_majority_full.hash.Stream.read
  (self : hash.Stream) (out : Slice Std.U8) :
  Result (hash.Stream × (Slice Std.U8))
  := do
  hash.Stream.read_loop self out 0#usize

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::fill]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.Stream.fill
  (self : hash.Stream) (out : Slice Std.U8) :
  Result (hash.Stream × (Slice Std.U8))
  := do
  hash.Stream.read self out

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::bytes]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.Stream.bytes
  (COUNT : Std.Usize) (self : hash.Stream) :
  Result ((Array Std.U8 COUNT) × hash.Stream)
  := do
  let bytes := Array.repeat COUNT 0#u8
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.held
  let i := alloc.vec.Vec.len v
  let i1 ← i - self.at
  if i1 >= COUNT
  then
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.held
    let i2 ← self.at + COUNT
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := self.at, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let i3 ← self.at + COUNT
    let bytes1 := to_slice_mut_back s2
    ok (bytes1, { self with «at» := i3 })
  else
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let (self1, s1) ← hash.Stream.fill self s
    let bytes1 := to_slice_mut_back s1
    ok (bytes1, self1)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::new]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.Four.new
  (streams : Array hash.Stream 4#usize) : Result hash.Four := do
  let s ← lift (Array.to_slice streams)
  hash.Four.join s

/-- [moulin_majority_full::hash::words_for]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.words_for (count : Std.Usize) : Result Std.Usize := do
  let i ← 2#usize * count
  i + 1024#usize

/-- [moulin_majority_full::hash::owed]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.owed (lacks : Std.Usize) (last : Bool) : Result Std.Usize := do
  if last
  then if lacks > 0#usize
       then hash.spend
            ok 0#usize
       else ok lacks
  else ok lacks

/-- [moulin_majority_full::hash::signed]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.signed
  {F : Type} (fieldScalarInst : field.Scalar F) (x : F) (y : F) (adds : Bool) :
  Result F
  := do
  if adds
  then fieldScalarInst.coreopsarithAddInst.add x y
  else fieldScalarInst.coreopsarithSubInst.sub x y

/-- [moulin_majority_full::hash::add]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.add_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F)
  (adds : Bool) (iter : core.ops.range.Range Std.Usize) (into : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let t ← Slice.index_usize into i
    let t1 ← Slice.index_usize values i
    let t2 ← hash.signed fieldScalarInst t t1 adds
    let s ← Slice.update into i t2
    ok (cont (iter1, s))

/-- [moulin_majority_full::hash::add]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.add_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (into : Slice F) (values : Slice F)
  (adds : Bool) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, into1) => hash.add_loop.body fieldScalarInst values adds iter1
      into1)
    (iter, into)

/-- [moulin_majority_full::hash::add]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.add
  {F : Type} (fieldScalarInst : field.Scalar F) (into : Slice F)
  (values : Slice F) (adds : Bool) :
  Result (Slice F)
  := do
  let i := Slice.len into
  let i1 := Slice.len values
  massert (i = i1)
  let i2 := Slice.len values
  hash.add_loop fieldScalarInst { start := 0#usize, «end» := i2 } into values
    adds

/-- [moulin_majority_full::hash::word_from]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.word_from
  {F : Type} (fieldScalarInst : field.Scalar F) (own : Array Std.U64 4#usize)
  («at» : Std.Usize) :
  Result Std.U64
  := do
  let i ← «at» / 64#usize
  let i1 ← Array.index_usize own i
  let i2 ← «at» % 64#usize
  let i3 ← i1 >>> i2
  let i4 ← «at» / 64#usize
  let i5 ← i4 + 1#usize
  let i6 ← Array.index_usize own i5
  let i7 ← i6 <<< 1#i32
  let i8 ← «at» % 64#usize
  let i9 ← 63#usize - i8
  let i10 ← i7 <<< i9
  let x ← lift (i3 ||| i10)
  let i11 ← fieldScalarInst.BITS
  let i12 ← 64#u32 - i11
  let i13 ← core.num.U64.MAX >>> i12
  ok (x &&& i13)

/-- [moulin_majority_full::hash::width]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.width
  {F : Type} (fieldScalarInst : field.Scalar F) : Result Std.Usize := do
  let i ← fieldScalarInst.BITS
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 + 7#usize
  let i3 ← i2 / 8#usize
  8#usize * i3

/-- [moulin_majority_full::hash::keep]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.keep_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (own : Array Std.U64 4#usize)
  (read : Std.Usize) (room : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kept : Slice F) (held : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F) ×
    Std.Usize) (Std.Usize × (Slice F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, kept))
  | some i =>
    let i1 ← hash.width fieldScalarInst
    let i2 ← i * i1
    let x ← hash.word_from fieldScalarInst own i2
    let t ← fieldScalarInst.residue x
    let s ← Slice.update kept held t
    let i3 ← fieldScalarInst.MODULUS
    let i4 ← lift (core.num.U64.wrapping_sub x i3)
    let i5 ← i4 >>> 63#i32
    let i6 ← lift (UScalar.cast .Usize i5)
    let i7 ← read + i
    let i8 ← lift (UScalar.cast_fromBool .Usize (i7 < room))
    let i9 ← lift (i6 &&& i8)
    let held1 ← held + i9
    ok (cont (iter1, s, held1))

/-- [moulin_majority_full::hash::keep]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.keep_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (own : Array Std.U64 4#usize)
  (read : Std.Usize) (room : Std.Usize) (kept : Slice F) (held : Std.Usize) :
  Result (Std.Usize × (Slice F))
  := do
  loop
    (fun (iter1, kept1, held1) => hash.keep_loop.body fieldScalarInst own read
      room iter1 kept1 held1)
    (iter, kept, held)

/-- [moulin_majority_full::hash::keep]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.keep
  {F : Type} (fieldScalarInst : field.Scalar F) (own : Array Std.U64 4#usize)
  (read : Std.Usize) (room : Std.Usize) (kept : Slice F) (held : Std.Usize) :
  Result (Std.Usize × (Slice F))
  := do
  let i ← hash.width fieldScalarInst
  let i1 ← 192#usize / i
  hash.keep_loop fieldScalarInst { start := 0#usize, «end» := i1 } own read
    room kept held

/-- [moulin_majority_full::hash::WORDS]
    Source: 'moulin/majority-full/src/hash.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.hash.WORDS : Std.Usize := 51#usize

/-- [moulin_majority_full::hash::kept_of]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.kept_of_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (words : Slice Std.U64)
  (lane : Std.Usize) (room : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kept : Slice F) (held : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F) ×
    Std.Usize) (Std.Usize × (Slice F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, kept))
  | some three =>
    let i ← 12#usize * three
    let «at» ← i + lane
    let i1 ← Slice.index_usize words «at»
    let i2 ← «at» + 4#usize
    let i3 ← Slice.index_usize words i2
    let i4 ← «at» + 8#usize
    let i5 ← Slice.index_usize words i4
    let i6 ← hash.width fieldScalarInst
    let i7 ← 192#usize / i6
    let i8 ← three * i7
    let (held1, kept1) ←
      hash.keep fieldScalarInst (Array.make 4#usize [ i1, i3, i5, 0#u64 ]) i8
        room kept held
    ok (cont (iter1, kept1, held1))

/-- [moulin_majority_full::hash::kept_of]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.kept_of_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (lane : Std.Usize) (room : Std.Usize) (kept : Slice F) (held : Std.Usize) :
  Result (Std.Usize × (Slice F))
  := do
  loop
    (fun (iter1, kept1, held1) => hash.kept_of_loop.body fieldScalarInst words
      lane room iter1 kept1 held1)
    (iter, kept, held)

/-- [moulin_majority_full::hash::kept_of]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.kept_of
  {F : Type} (fieldScalarInst : field.Scalar F) (words : Slice Std.U64)
  (lane : Std.Usize) (room : Std.Usize) (kept : Slice F) :
  Result (Std.Usize × (Slice F))
  := do
  let i ← hash.WORDS / 3#usize
  hash.kept_of_loop fieldScalarInst { start := 0#usize, «end» := i } words lane
    room kept 0#usize

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::of]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.Four.of (streams : alloc.vec.Vec hash.Stream) : Result hash.Four := do
  let i := alloc.vec.Vec.len streams
  massert (i <= 4#usize)
  let s := alloc.vec.Vec.deref streams
  hash.Four.join s

/-- [moulin_majority_full::hash::draws_into]: loop body 1:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.draws_into_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (count : Std.Usize)
  (starts : Slice Std.Usize) (adds : Slice Bool) (room : Std.Usize)
  (words : Slice Std.U64) (last : Bool) (iter : core.ops.range.Range Std.Usize)
  (into : Slice F) (left : alloc.vec.Vec Std.Usize) (all : Std.Usize)
  (kept : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F) ×
    (alloc.vec.Vec Std.Usize) × Std.Usize × (Slice F)) ((Slice F) ×
    (alloc.vec.Vec Std.Usize) × Std.Usize × (Slice F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (into, left, all, kept))
  | some lane =>
    let (held, kept1) ← hash.kept_of fieldScalarInst words lane room kept
    let due ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        left lane
    let taken ← if held < due
                then ok held
                else ok due
    let i ← Slice.index_usize starts lane
    let i1 ← count - due
    let «from» ← i + i1
    let i2 ← «from» + taken
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice F) into
        { start := «from», «end» := i2 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice F) kept1
        { «end» := taken }
    let b ← Slice.index_usize adds lane
    let s2 ← hash.add fieldScalarInst s s1 b
    let i3 ← due - taken
    let rest ← hash.owed i3 last
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        left lane
    let i4 ← due - rest
    let all1 ← all - i4
    let left1 := index_mut_back1 rest
    let into1 := index_mut_back s2
    ok (cont (iter1, into1, left1, all1, kept1))

/-- [moulin_majority_full::hash::draws_into]: loop 1:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.draws_into_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) (into : Slice F)
  (starts : Slice Std.Usize) (adds : Slice Bool) (room : Std.Usize)
  (left : alloc.vec.Vec Std.Usize) (all : Std.Usize) (words : Slice Std.U64)
  (kept : Slice F) (last : Bool) :
  Result ((Slice F) × (alloc.vec.Vec Std.Usize) × Std.Usize × (Slice F))
  := do
  loop
    (fun (iter1, into1, left1, all1, kept1) => hash.draws_into_loop0_loop0.body
      fieldScalarInst count starts adds room words last iter1 into1 left1 all1
      kept1)
    (iter, into, left, all, kept)

/-- [moulin_majority_full::hash::draws_into]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.draws_into_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (count : Std.Usize)
  (starts : Slice Std.Usize) (adds : Slice Bool) (lanes : Std.Usize)
  (into : Slice F) (room : Std.Usize) (four : hash.Four)
  (left : alloc.vec.Vec Std.Usize) (all : Std.Usize) (words : Slice Std.U64)
  (kept : Slice F) :
  Result (ControlFlow ((Slice F) × Std.Usize × hash.Four × (alloc.vec.Vec
    Std.Usize) × Std.Usize × (Slice Std.U64) × (Slice F)) (Slice F))
  := do
  if all > 0#usize
  then
    let (four1, words1) ← hash.Four.words four words
    let i := Slice.len kept
    let (into1, left1, all1, kept1) ←
      hash.draws_into_loop0_loop0 fieldScalarInst
        { start := 0#usize, «end» := lanes } count into starts adds room left
        all words1 kept (room <= i)
    let i1 := Slice.len kept1
    let room1 ← lift (core.num.Usize.saturating_sub room i1)
    ok (cont (into1, room1, four1, left1, all1, words1, kept1))
  else ok (done into)

/-- [moulin_majority_full::hash::draws_into]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.draws_into_loop0
  {F : Type} (fieldScalarInst : field.Scalar F) (count : Std.Usize)
  (into : Slice F) (starts : Slice Std.Usize) (adds : Slice Bool)
  (lanes : Std.Usize) (room : Std.Usize) (four : hash.Four)
  (left : alloc.vec.Vec Std.Usize) (all : Std.Usize) (words : Slice Std.U64)
  (kept : Slice F) :
  Result (Slice F)
  := do
  loop
    (fun (into1, room1, four1, left1, all1, words1, kept1) =>
      hash.draws_into_loop0.body fieldScalarInst count starts adds lanes into1
      room1 four1 left1 all1 words1 kept1)
    (into, room, four, left, all, words, kept)

/-- [moulin_majority_full::hash::draws_into]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.draws_into
  {F : Type} (fieldScalarInst : field.Scalar F)
  (streams : alloc.vec.Vec hash.Stream) (count : Std.Usize) (into : Slice F)
  (starts : Slice Std.Usize) (adds : Slice Bool) :
  Result (Slice F)
  := do
  let lanes := alloc.vec.Vec.len streams
  let room ← hash.words_for count
  let four ← hash.Four.of streams
  let left ← alloc.vec.from_elem core.clone.CloneUsize count lanes
  let all ← lanes * count
  let i ← 4#usize * hash.WORDS
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let words ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← 64#usize * hash.WORDS
  let i2 ← hash.width fieldScalarInst
  let i3 ← i1 / i2
  let t ← fieldScalarInst.ZERO
  let v1 ←
    alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i3
  let kept ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v1
  let (v2, _) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) words
  let (words1, _) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice Std.U64)
      v2 ()
  let (v3, _) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) kept
  let (kept1, _) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice F) v3 ()
  hash.draws_into_loop0 fieldScalarInst count into starts adds lanes room four
    left all words1 kept1

/-- [moulin_majority_full::hash::integer]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.integer_loop.body
  {BYTES : Std.Usize} (bytes : Array Std.U8 BYTES)
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Array.index_usize bytes i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 8#usize * i
    let i4 ← i2 <<< i3
    let x1 ← lift (x ||| i4)
    ok (cont (iter1, x1))

/-- [moulin_majority_full::hash::integer]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.integer_loop
  {BYTES : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (bytes : Array Std.U8 BYTES) (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => hash.integer_loop.body bytes iter1 x1)
    (iter, x)

/-- [moulin_majority_full::hash::integer]:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[reducible]
def _root_.moulin_majority_full.hash.integer
  {BYTES : Std.Usize} (bytes : Array Std.U8 BYTES) : Result Std.U64 := do
  hash.integer_loop { start := 0#usize, «end» := BYTES } bytes 0#u64

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::draw_within]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.Stream.draw_within_loop.body
  (BYTES : Std.Usize) (modulus : Std.U64) (bits : Std.U32) (self : hash.Stream)
  (room : Std.Usize) :
  Result (ControlFlow (hash.Stream × Std.Usize) (Std.U64 × hash.Stream ×
    Std.Usize))
  := do
  if room > 0#usize
  then
    let room1 ← room - 1#usize
    let (bytes, self1) ← hash.Stream.bytes BYTES self
    let i ← hash.integer bytes
    let i1 ← 64#u32 - bits
    let i2 ← core.num.U64.MAX >>> i1
    let x ← lift (i &&& i2)
    if x < modulus
    then ok (done (x, self1, room1))
    else ok (cont (self1, room1))
  else hash.spend
       ok (done (0#u64, self, room))

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::draw_within]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.Stream.draw_within_loop
  (BYTES : Std.Usize) (self : hash.Stream) (modulus : Std.U64) (bits : Std.U32)
  (room : Std.Usize) :
  Result (Std.U64 × hash.Stream × Std.Usize)
  := do
  loop
    (fun (self1, room1) => hash.Stream.draw_within_loop.body BYTES modulus bits
      self1 room1)
    (self, room)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::draw_within]:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[reducible]
def _root_.moulin_majority_full.hash.Stream.draw_within
  (BYTES : Std.Usize) (self : hash.Stream) (modulus : Std.U64) (bits : Std.U32)
  (room : Std.Usize) :
  Result (Std.U64 × hash.Stream × Std.Usize)
  := do
  hash.Stream.draw_within_loop BYTES self modulus bits room

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::draw]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.Stream.draw
  (BYTES : Std.Usize) (self : hash.Stream) (modulus : Std.U64) (bits : Std.U32)
  :
  Result (Std.U64 × hash.Stream)
  := do
  let room ← hash.words_for 1#usize
  let (i, self1, _) ← hash.Stream.draw_within BYTES self modulus bits room
  ok (i, self1)

/-- [moulin_majority_full::hash::FOR_BATCH]
    Source: 'moulin/majority-full/src/hash.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.hash.FOR_BATCH : Std.U64 := 2#u64

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::value_within]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.Stream.value_within
  {F : Type} (fieldScalarInst : field.Scalar F) (self : hash.Stream)
  (room : Std.Usize) :
  Result (F × hash.Stream × Std.Usize)
  := do
  let i ← fieldScalarInst.BITS
  let i1 ← i + 7#u32
  let i2 ← i1 / 8#u32
  let (self1, room1, x) ←
    match i2 with
    | 3#uscalar =>
      do
      let i3 ← fieldScalarInst.MODULUS
      let i4 ← fieldScalarInst.BITS
      let (x1, self2, room2) ← hash.Stream.draw_within 3#usize self i3 i4 room
      ok (self2, room2, x1)
    | 6#uscalar =>
      do
      let i3 ← fieldScalarInst.MODULUS
      let i4 ← fieldScalarInst.BITS
      let (x1, self2, room2) ← hash.Stream.draw_within 6#usize self i3 i4 room
      ok (self2, room2, x1)
    | _ => fail panic
  let t ← fieldScalarInst.reduce x
  ok (t, self1, room1)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::value]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.Stream.value
  {F : Type} (fieldScalarInst : field.Scalar F) (self : hash.Stream) :
  Result (F × hash.Stream)
  := do
  let (t, self1, _) ←
    hash.Stream.value_within fieldScalarInst self core.num.Usize.MAX
  ok (t, self1)

/-- [moulin_majority_full::hash::left_encode]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.left_encode (x : Std.U64) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lift (core.num.U64.leading_zeros x)
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 / 8#usize
  let skip ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 7#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 9#usize
  let i3 ← lift (UScalar.cast .U8 skip)
  let i4 ← 8#u8 - i3
  let out1 ← alloc.vec.Vec.push out i4
  let a ← lift (core.num.U64.to_be_bytes x)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
      { start := skip }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s

/-- [moulin_majority_full::hash::prefix]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.prefix (length : Std.Usize) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lift (UScalar.cast .U64 length)
  let i1 ← 8#u64 * i
  hash.left_encode i1

/-- [moulin_majority_full::hash::encode_owned]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.encode_owned_loop.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec Std.U8))) (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize parts i
    let i1 := alloc.vec.Vec.len v
    let v1 ← hash.prefix i1
    let s := alloc.vec.Vec.deref v1
    let out1 ←
      secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes out s
    let v2 ← Slice.index_usize parts i
    let s1 := alloc.vec.Vec.deref v2
    let out2 ←
      secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes out1
        s1
    ok (cont (iter1, out2))

/-- [moulin_majority_full::hash::encode_owned]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.encode_owned_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8))
  (out : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => hash.encode_owned_loop.body parts iter1 out1)
    (iter, out)

/-- [moulin_majority_full::hash::encode_owned]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.encode_owned
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let i := Slice.len parts
  hash.encode_owned_loop { start := 0#usize, «end» := i } parts out

/-- [moulin_majority_full::hash::digest]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.digest
  (part : Slice Std.U8) : Result (Option (Array Std.U8 64#usize)) := do
  let r ←
    core.array.TryFromArrayCopySlice.try_from 64#usize core.marker.CopyU8 part
  core.result.Result.ok r

/-- [moulin_majority_full::hash::number]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.number_loop.body
  (digits : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (x : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← x <<< 8#i32
    let i2 ← Slice.index_usize digits i
    let i3 ← lift (UScalar.cast .U64 i2)
    let x1 ← lift (i1 ||| i3)
    ok (cont (iter1, x1))

/-- [moulin_majority_full::hash::number]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.number_loop
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.U8) (x : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => hash.number_loop.body digits iter1 x1)
    (iter, x)

/-- [moulin_majority_full::hash::number]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.number (digits : Slice Std.U8) : Result Std.U64 := do
  let i := Slice.len digits
  hash.number_loop { start := 0#usize, «end» := i } digits 0#u64

/-- [moulin_majority_full::hash::part_at]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.part_at
  (bytes : Slice Std.U8) (place : Std.Usize) : Result (Option hash.Span) := do
  let i ← Slice.index_usize bytes place
  let width ← lift (UScalar.cast .Usize i)
  if width > 8#usize
  then ok none
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - place
    let i3 ← i2 - 1#usize
    if width > i3
    then ok none
    else
      let i4 ← place + 1#usize
      let start ← i4 + width
      let i5 ← place + 1#usize
      let digits ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := i5, «end» := start }
      let bits ← hash.number digits
      let i6 ← bits % 8#u64
      if i6 != 0#u64
      then ok none
      else
        let v ← hash.left_encode bits
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) v { start := 1#usize }
        let b ←
          core.cmp.PartialEq.ne.trait_default
            (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s digits
        if b
        then ok none
        else
          let i7 ← bits / 8#u64
          let i8 := Slice.len bytes
          let i9 ← i8 - start
          let i10 ← lift (UScalar.cast .U64 i9)
          if i7 > i10
          then ok none
          else
            let i11 ← bits / 8#u64
            let i12 ← lift (UScalar.cast .Usize i11)
            let i13 ← start + i12
            ok (some { start, «end» := i13 })

/-- [moulin_majority_full::hash::spans_most]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.spans_most_loop.body
  (bytes : Slice Std.U8) (most : Std.Usize) (spans : alloc.vec.Vec hash.Span)
  (place : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec hash.Span) × Std.Usize) (Option
    (alloc.vec.Vec hash.Span)))
  := do
  let i := Slice.len bytes
  if place < i
  then
    let i1 := alloc.vec.Vec.len spans
    if i1 >= most
    then ok (done none)
    else
      let o ← hash.part_at bytes place
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let spans1 ← alloc.vec.Vec.push spans val
        ok (cont (spans1, val.end))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec hash.Span) residual
        ok (done o1)
  else ok (done (some spans))

/-- [moulin_majority_full::hash::spans_most]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.spans_most_loop
  (bytes : Slice Std.U8) (most : Std.Usize) (spans : alloc.vec.Vec hash.Span)
  (place : Std.Usize) :
  Result (Option (alloc.vec.Vec hash.Span))
  := do
  loop
    (fun (spans1, place1) => hash.spans_most_loop.body bytes most spans1
      place1)
    (spans, place)

/-- [moulin_majority_full::hash::spans_most]:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[reducible]
def _root_.moulin_majority_full.hash.spans_most
  (bytes : Slice Std.U8) (most : Std.Usize) :
  Result (Option (alloc.vec.Vec hash.Span))
  := do
  hash.spans_most_loop bytes most (alloc.vec.Vec.new hash.Span) 0#usize

/-- [moulin_majority_full::hash::spans]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.spans
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec hash.Span))
  := do
  let o ← hash.spans_most bytes count
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    if i = count
    then ok (some val)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec hash.Span) residual

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Span}::of]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.Span.of
  (self : hash.Span) (bytes : Slice Std.U8) : Result (Slice Std.U8) := do
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) bytes { start := self.start, «end» := self.end }

/-- [moulin_majority_full::hash::append]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.append
  (out : secret.Secret (alloc.vec.Vec Std.U8)) (parts : Slice (Slice Std.U8))
  (first : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len parts
  if first < i
  then
    let s ← Slice.index_usize parts first
    let _ ← Slice.index_usize parts first
    let i1 := Slice.len s
    let v ← hash.prefix i1
    let s1 := alloc.vec.Vec.deref v
    let out1 ←
      secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes out s1
    let s2 ← Slice.index_usize parts first
    let _ ← Slice.index_usize parts first
    let out2 ←
      secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes out1
        s2
    let i2 ← first + 1#usize
    hash.append out2 parts i2
  else ok out
partial_fixpoint

/-- [moulin_majority_full::hash::room]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.room
  (parts : Slice (Slice Std.U8)) (first : Std.Usize) : Result Std.Usize := do
  let i := Slice.len parts
  if first < i
  then
    let s ← Slice.index_usize parts first
    let _ ← Slice.index_usize parts first
    let i1 := Slice.len s
    let i2 ← i1 + 9#usize
    let i3 ← first + 1#usize
    let i4 ← hash.room parts i3
    i2 + i4
  else ok 0#usize
partial_fixpoint

/-- [moulin_majority_full::hash::encode]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.encode
  (parts : Slice (Slice Std.U8)) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i ← hash.room parts 0#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  hash.append out parts 0#usize

/-- [moulin_majority_full::hash::hash_long]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.hash_long
  («name» : Str) (bytes : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let i := Slice.len bytes
  let i1 ← 4#usize * 136#usize
  let rounds1 ← i / i1
  let v ← hash.lanes bytes rounds1
  let s := alloc.vec.Vec.deref v
  let i2 ← 4#usize * 136#usize
  let i3 ← i2 * rounds1
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
      { start := i3 }
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hash.hash «name» s2

/-- [moulin_majority_full::hash::encoded_length]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.encoded_length_loop.body
  (lengths : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize lengths i
    let v ← hash.prefix i1
    let i2 := alloc.vec.Vec.len v
    let i3 ← Slice.index_usize lengths i
    let i4 ← i2 + i3
    let sum1 ← sum + i4
    ok (cont (iter1, sum1))

/-- [moulin_majority_full::hash::encoded_length]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.encoded_length_loop
  (iter : core.ops.range.Range Std.Usize) (lengths : Slice Std.Usize)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => hash.encoded_length_loop.body lengths iter1 sum1)
    (iter, sum)

/-- [moulin_majority_full::hash::encoded_length]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.encoded_length (lengths : Slice Std.Usize) : Result Std.Usize := do
  let i := Slice.len lengths
  hash.encoded_length_loop { start := 0#usize, «end» := i } lengths 0#usize

/-- [moulin_majority_full::hash::differs]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.differs_loop.body
  (due : Slice Std.U8) (bytes : Slice Std.U8) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some i =>
    let i1 ← Slice.index_usize due i
    let i2 ← place + i
    let i3 ← Slice.index_usize bytes i2
    let i4 ← lift (i1 ^^^ i3)
    let differ1 ← lift (differ ||| i4)
    ok (cont (iter1, differ1))

/-- [moulin_majority_full::hash::differs]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.differs_loop
  (iter : core.ops.range.Range Std.Usize) (due : Slice Std.U8)
  (bytes : Slice Std.U8) (place : Std.Usize) (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => hash.differs_loop.body due bytes place iter1
      differ1)
    (iter, differ)

/-- [moulin_majority_full::hash::differs]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.differs
  (due : Slice Std.U8) (bytes : Slice Std.U8) (place : Std.Usize) :
  Result Std.U8
  := do
  let i := Slice.len due
  hash.differs_loop { start := 0#usize, «end» := i } due bytes place 0#u8

/-- [moulin_majority_full::hash::spans_as]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hash.spans_as_loop.body
  (bytes : Slice Std.U8) (lengths : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (spans : alloc.vec.Vec hash.Span)
  (place : Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hash.Span) × Std.Usize × Std.U8) ((alloc.vec.Vec hash.Span) × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (spans, differ))
  | some i =>
    let i1 ← Slice.index_usize lengths i
    let due ← hash.prefix i1
    let s := alloc.vec.Vec.deref due
    let i2 ← hash.differs s bytes place
    let differ1 ← lift (differ ||| i2)
    let i3 := alloc.vec.Vec.len due
    let start ← place + i3
    let i4 ← Slice.index_usize lengths i
    let place1 ← start + i4
    let spans1 ←
      alloc.vec.Vec.push spans ({ start, «end» := place1 } : hash.Span)
    ok (cont (iter1, spans1, place1, differ1))

/-- [moulin_majority_full::hash::spans_as]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hash.spans_as_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (lengths : Slice Std.Usize) (spans : alloc.vec.Vec hash.Span)
  (place : Std.Usize) (differ : Std.U8) :
  Result ((alloc.vec.Vec hash.Span) × Std.U8)
  := do
  loop
    (fun (iter1, spans1, place1, differ1) => hash.spans_as_loop.body bytes
      lengths iter1 spans1 place1 differ1)
    (iter, spans, place, differ)

/-- [moulin_majority_full::hash::spans_as]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full.hash.spans_as
  (bytes : Slice Std.U8) (lengths : Slice Std.Usize) :
  Result (Option (alloc.vec.Vec hash.Span))
  := do
  let i := Slice.len bytes
  let i1 ← hash.encoded_length lengths
  if i != i1
  then ok none
  else
    let i2 := Slice.len lengths
    let (spans, differ) ←
      hash.spans_as_loop { start := 0#usize, «end» := i2 } bytes lengths
        (alloc.vec.Vec.new hash.Span) 0#usize 0#u8
    let i3 ← core.hint.black_box differ
    if i3 = 0#u8
    then ok (some spans)
    else ok none

/-- [moulin_majority_full::hash::FOR_KEM]
    Source: 'moulin/majority-full/src/hash.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.hash.FOR_KEM : Std.U64 := 0#u64

/-- [moulin_majority_full::hash::FOR_NONCE]
    Source: 'moulin/majority-full/src/hash.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.hash.FOR_NONCE : Std.U64 := 1#u64

/-- [moulin_majority_full::hash::FOR_WIDE]
    Source: 'moulin/majority-full/src/hash.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.hash.FOR_WIDE : Std.U64 := 3#u64

end moulin_majority_full
