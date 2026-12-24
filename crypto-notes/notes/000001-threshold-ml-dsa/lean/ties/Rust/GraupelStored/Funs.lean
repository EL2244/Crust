-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelStored.Types
import Rust.Std.Extra.OptionMore
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : graupel.Ext]

/-- Trait implementation: [core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
impl_def core.option.Option.Insts.CoreCmpPartialEqOption {T : Type}
  (cmpPartialEqInst : core.cmp.PartialEq T T) : core.cmp.PartialEq (Option T)
  (Option T) := {
  eq := core.option.Option.Insts.CoreCmpPartialEqOption.eq cmpPartialEqInst
  ne := core.cmp.PartialEq.ne.trait_default
    (core.option.Option.Insts.CoreCmpPartialEqOption cmpPartialEqInst)
}

/-- Trait implementation: [core::option::{impl core::cmp::PartialOrd<core::option::Option<T>> for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
impl_def core.option.Option.Insts.CoreCmpPartialOrdOption {T : Type}
  (cmpPartialOrdInst : core.cmp.PartialOrd T T) : core.cmp.PartialOrd (Option
  T) (Option T) := {
  partialEqInst := core.option.Option.Insts.CoreCmpPartialEqOption
    cmpPartialOrdInst.partialEqInst
  partial_cmp := core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp
    cmpPartialOrdInst
  gt := core.cmp.PartialOrd.gt.trait_default
    (core.option.Option.Insts.CoreCmpPartialOrdOption cmpPartialOrdInst)
}

/-- [graupel::fips::SIGNATURE_BYTES]
    Source: 'graupel/core/src/fips.rs' -/
@[global_simps, irreducible] def _root_.graupel.fips.SIGNATURE_BYTES : Std.Usize := 3309#usize

/-- [graupel::fips::SET]
    Source: 'graupel/core/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.graupel.fips.SET : mldsa.params.Set := mldsa.params.Set.MlDsa65

/-- [graupel::ext::key_file_holds]:
    Source: 'graupel/core/src/ext.rs' -/
def _root_.graupel.ext.key_file_holds
  (key1 : Array Std.U8 1952#usize) (table1 : Array Std.U8 64#usize)
  (file : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len file
  let i1 ← key.REPORT_BYTES
  let i2 ← i1 + fips.SIGNATURE_BYTES
  if i != i2
  then ok false
  else
    let i3 ← key.REPORT_BYTES
    let report ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) file
        { «end» := i3 }
    let i4 ← key.REPORT_BYTES
    let signature ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) file
        { start := i4 }
    let i5 ← 8#usize + 64#usize
    let «at» ← i5 + 66#usize
    let i6 ← «at» + fips.PK_BYTES
    let named_key ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) report { start := «at», «end» := i6 }
    let i7 ← «at» + fips.PK_BYTES
    let i8 ← «at» + fips.PK_BYTES
    let i9 ← i8 + 64#usize
    let named_table ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) report { start := i7, «end» := i9 }
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) key1 ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 named_key s
    if b
    then
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) table1 ()
      let b1 ←
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 named_table s1
      if b1
      then
        let s2 ← lift (Array.to_slice key1)
        let v ← session.key_file_form report
        let s3 := alloc.vec.Vec.deref v
        mldsa.verify.verify_internal fips.SET s2 s3 signature
      else ok false
    else ok false

/-- [graupel::hash::label::STORED]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel.hash.label.STORED : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 115#u8,
      116#u8, 111#u8, 114#u8, 101#u8, 100#u8
      ])

/-- [graupel::hash::label::MARK]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel.hash.label.MARK : Slice Std.U8 :=
  Array.to_slice
    (Array.make 12#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 109#u8,
      97#u8, 114#u8, 107#u8
      ])

/-- [graupel::hash::label::COMMITTEE]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel.hash.label.COMMITTEE : Slice Std.U8 :=
  Array.to_slice
    (Array.make 17#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 99#u8,
      111#u8, 109#u8, 109#u8, 105#u8, 116#u8, 116#u8, 101#u8, 101#u8
      ])

/-- [graupel::wire::{graupel::wire::Parts}::bytes]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.Parts.bytes (self : wire.Parts) : Result (Slice Std.U8) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self
  ok (alloc.vec.Vec.deref v)

/-- [graupel::hash::sha3]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel.hash.sha3
  (label : Slice Std.U8) (parts : wire.Parts) :
  Result (Array Std.U8 64#usize)
  := do
  let sponge ← mldsa.keccak.Xof.sha3_512
  let sponge1 ← mldsa.keccak.Xof.absorb_string sponge label
  let s ← wire.Parts.bytes parts
  let x ← mldsa.keccak.Xof.with sponge1 s
  mldsa.keccak.Xof.digest64 x

/-- [graupel::hash::kmac]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel.hash.kmac
  (key1 : Slice Std.U8) (label : Slice Std.U8) (parts : wire.Parts) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.kmac256 key1 label
  let s ← wire.Parts.bytes parts
  let x1 ← mldsa.keccak.Xof.with x s
  mldsa.keccak.Xof.finish_kmac_xof x1

/-- [graupel::hash::bytes]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel.hash.bytes
  (N : Std.Usize) (stream : mldsa.keccak.Stream) :
  Result (Array Std.U8 N)
  := do
  let out := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← mldsa.keccak.Stream.squeeze stream s
  ok (to_slice_mut_back s1)

/-- [graupel::hash::number]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel.hash.number (x : Std.Usize) : Result (Array Std.U8 2#usize) := do
  let i ← lift (UScalar.cast .U16 x)
  ok (core.num.U16.to_le_bytes i)

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop body 0:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop_body]
def _root_.graupel.wire.Parts.part_loop0.body
  (bits : Std.U64) (length : Std.U32) :
  Result (ControlFlow Std.U32 Std.U32)
  := do
  if length < 8#u32
  then
    let i ← 8#u32 * length
    let i1 ← bits >>> i
    if i1 != 0#u64
    then let length1 ← length + 1#u32
         ok (cont length1)
    else ok (done length)
  else ok (done length)

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop 0:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop]
def _root_.graupel.wire.Parts.part_loop0
  (bits : Std.U64) (length : Std.U32) : Result Std.U32 := do
  loop
    (fun length1 => wire.Parts.part_loop0.body bits length1)
    length

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop body 1:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop_body]
def _root_.graupel.wire.Parts.part_loop1.body
  (bits : Std.U64) (length : Std.U32) (iter : core.ops.range.Range Std.U32)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done z)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← length - 1#u32
    let i2 ← i1 - i
    let i3 ← 8#u32 * i2
    let i4 ← bits >>> i3
    let i5 ← lift (UScalar.cast .U8 i4)
    let v1 ← alloc.vec.Vec.push v i5
    let z1 := deref_mut_back v1
    ok (cont (iter1, z1))

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop 1:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop]
def _root_.graupel.wire.Parts.part_loop1
  (iter : core.ops.range.Range Std.U32)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (bits : Std.U64)
  (length : Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, z1) => wire.Parts.part_loop1.body bits length iter1 z1)
    (iter, z)

/-- [graupel::wire::{graupel::wire::Parts}::part]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.Parts.part
  (self : wire.Parts) (bytes : Slice Std.U8) : Result wire.Parts := do
  let i := Slice.len bytes
  let i1 ← lift (UScalar.cast .U64 i)
  let bits ← 8#u64 * i1
  let length ← wire.Parts.part_loop0 bits 1#u32
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self
  let i2 ← lift (UScalar.cast .U8 length)
  let v1 ← alloc.vec.Vec.push v i2
  let z := deref_mut_back v1
  let z1 ←
    wire.Parts.part_loop1 { start := 0#u32, «end» := length } z bits length
  let (v2, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 bytes
  let z2 := deref_mut_back1 v3
  ok z2

/-- [graupel::wire::{graupel::wire::Parts}::with]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.Parts.with
  (self : wire.Parts) (bytes : Slice Std.U8) : Result wire.Parts := do
  wire.Parts.part self bytes

/-- [graupel::wire::{graupel::wire::Parts}::new]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.Parts.new : Result wire.Parts := do
  let v := alloc.vec.Vec.with_capacity Std.U8 512#usize
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  ok z

/-- [graupel::hash::mark]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel.hash.mark
  (coin_key : Slice Std.U8) (key1 : Array Std.U8 64#usize)
  (committee : Array Std.U8 64#usize) (party1 : Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice key1)
  let p1 ← wire.Parts.with p s
  let s1 ← lift (Array.to_slice committee)
  let p2 ← wire.Parts.with p1 s1
  let i ← lift (UScalar.cast .Usize party1)
  let a ← hash.number i
  let s2 ← lift (Array.to_slice a)
  let p3 ← wire.Parts.with p2 s2
  let s3 ← hash.kmac coin_key hash.label.MARK p3
  hash.bytes 32#usize s3

/-- [graupel::hash::stored]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel.hash.stored (record : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let p ← wire.Parts.new
  let p1 ← wire.Parts.with p record
  hash.sha3 hash.label.STORED p1

/-- [graupel::wire::{graupel::wire::Parts}::number]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel.wire.Parts.number
  (self : wire.Parts) (x : Std.Usize) : Result wire.Parts := do
  let i ← lift (UScalar.cast .U16 x)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  wire.Parts.part self s

/-- [graupel::hash::committee]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel.hash.committee_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (input : wire.Parts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Parts)
    wire.Parts)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some k =>
    let v ← Slice.index_usize keys k
    let s := alloc.vec.Vec.deref v
    let input1 ← wire.Parts.part input s
    ok (cont (iter1, input1))

/-- [graupel::hash::committee]: loop 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop]
def _root_.graupel.hash.committee_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (input : wire.Parts) :
  Result wire.Parts
  := do
  loop
    (fun (iter1, input1) => hash.committee_loop.body keys iter1 input1)
    (iter, input)

/-- [graupel::hash::committee]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel.hash.committee
  (threshold : Std.U8) (order : Std.U64) (keys : Slice (alloc.vec.Vec Std.U8))
  :
  Result (Array Std.U8 64#usize)
  := do
  let input ← wire.Parts.new
  let i ← lift (UScalar.cast .Usize threshold)
  let input1 ← wire.Parts.number input i
  let i1 := Slice.len keys
  let input2 ← wire.Parts.number input1 i1
  let a ← lift (core.num.U64.to_le_bytes order)
  let s ← lift (Array.to_slice a)
  let input3 ← wire.Parts.part input2 s
  let i2 := Slice.len keys
  let input4 ←
    hash.committee_loop { start := 0#usize, «end» := i2 } keys input3
  hash.sha3 hash.label.COMMITTEE input4

/-- [graupel::mark::NAME]
    Source: 'graupel/core/src/mark.rs' -/
@[global_simps, irreducible]
def _root_.graupel.mark.NAME : Result Std.Usize := do let i ← 64#usize + 64#usize
                                                      i + 1#usize

/-- [graupel::mark::BYTES]
    Source: 'graupel/core/src/mark.rs' -/
@[global_simps, irreducible]
def _root_.graupel.mark.BYTES : Result Std.Usize := do let i ← mark.NAME
                                                       i + 32#usize

/-- [graupel::mark::name]:
    Source: 'graupel/core/src/mark.rs' -/
def _root_.graupel.mark.name (share : key.KeyShare) : Result (Array Std.U8 129#usize) := do
  let i ← key.KeyShare.impl.party share
  let out := Array.repeat 129#usize i
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 64#usize }
  let gk ← key.KeyShare.impl.group share
  let a ← key.GroupKey.id gk
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out1
      { start := 64#usize, «end» := 128#usize }
  let a1 ← key.KeyShare.impl.committee share
  let s4 ← lift (Array.to_slice a1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  ok (index_mut_back1 s5)

/-- [graupel::mark::named]:
    Source: 'graupel/core/src/mark.rs' -/
def _root_.graupel.mark.named (share : key.KeyShare) : Result (Array Std.U8 161#usize) := do
  let out := Array.repeat 161#usize 0#u8
  let gk ← key.KeyShare.impl.group share
  let key1 ← key.GroupKey.id gk
  let i ← mark.NAME
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out { «end» := i }
  let a ← mark.name share
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let i1 ← mark.NAME
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out1
      { start := i1 }
  let a1 ← key.KeyShare.impl.coin_key share
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let a2 ← key.KeyShare.impl.committee share
  let i2 ← key.KeyShare.impl.party share
  let a3 ← hash.mark s4 key1 a2 i2
  let s5 ← lift (Array.to_slice a3)
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s5
  ok (index_mut_back1 s6)

/-- [graupel::mark::to_store]:
    Source: 'graupel/core/src/mark.rs' -/
def _root_.graupel.mark.to_store
  (share : key.KeyShare) :
  Result (core.result.Result (Array Std.U8 161#usize) Abort)
  := do
  let b ← key.KeyShare.marked share
  if b
  then let a ← mark.named share
       ok (core.result.Result.Ok a)
  else ok (core.result.Result.Err Abort.NotMarked)

/-- [graupel::stored::equal]: loop body 0:
    Source: 'graupel/core/src/stored.rs' -/
@[rust_loop_body]
def _root_.graupel.stored.equal_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (wrong : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrong)
  | some k =>
    let i ← Slice.index_usize a k
    let i1 ← Slice.index_usize b k
    let i2 ← lift (i ^^^ i1)
    let wrong1 ← lift (wrong ||| i2)
    ok (cont (iter1, wrong1))

/-- [graupel::stored::equal]: loop 0:
    Source: 'graupel/core/src/stored.rs' -/
@[rust_loop]
def _root_.graupel.stored.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (wrong : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, wrong1) => stored.equal_loop.body a b iter1 wrong1)
    (iter, wrong)

/-- [graupel::stored::equal]:
    Source: 'graupel/core/src/stored.rs' -/
def _root_.graupel.stored.equal (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let wrong ← stored.equal_loop { start := 0#usize, «end» := i2 } a b 0#u8
    let i3 ← core.hint.black_box wrong
    ct.open core.core.marker.CopyBool (i3 = 0#u8)

/-- [graupel::mark::restore]:
    Source: 'graupel/core/src/mark.rs' -/
def _root_.graupel.mark.restore
  (share : key.KeyShare) (stored1 : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × key.KeyShare)
  := do
  let a ← mark.named share
  let s ← lift (Array.to_slice a)
  let b ← stored.equal stored1 s
  if b
  then
    let share1 ← key.KeyShare.set_mark share
    ok (core.result.Result.Ok (), share1)
  else ok (core.result.Result.Err Abort.NotMarked, share)

/-- [graupel::stored::STACK]
    Source: 'graupel/core/src/stored.rs' -/
@[global_simps, irreducible]
def _root_.graupel.stored.STACK : Result Std.Usize := 1#usize <<< 14#i32

/-- [graupel::stored::CHECKSUM]
    Source: 'graupel/core/src/stored.rs' -/
@[global_simps, irreducible] def _root_.graupel.stored.CHECKSUM : Std.Usize := 32#usize

/-- [graupel::stored::seal]:
    Source: 'graupel/core/src/stored.rs' -/
def _root_.graupel.stored.seal
  (record : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len record
  let i1 ← i + stored.CHECKSUM
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 record
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let a ← hash.stored record
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := stored.CHECKSUM }
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
  ok (deref_mut_back1 v4)

/-- [graupel::stored::open]:
    Source: 'graupel/core/src/stored.rs' -/
def _root_.graupel.stored.open
  (bytes : Slice Std.U8) :
  Result (core.result.Result (Slice Std.U8) Abort)
  := do
  let i := Slice.len bytes
  if i < stored.CHECKSUM
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - stored.CHECKSUM
    let (record, checksum) ← core.slice.Slice.split_at bytes i2
    let a ← hash.stored record
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := stored.CHECKSUM }
    let b ← stored.equal checksum s
    if b
    then ok (core.result.Result.Ok record)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [graupel::stored::{graupel::key::KeyShare}::sealed]:
    Source: 'graupel/core/src/stored.rs' -/
def _root_.graupel.stored.KeyShare.sealed
  (self : key.KeyShare) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let z ← key.KeyShare.encode self
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  stored.seal s

/-- [graupel::stored::{graupel::key::KeyShare}::unseal]:
    Source: 'graupel/core/src/stored.rs' -/
def _root_.graupel.stored.KeyShare.unseal
  (bytes : Slice Std.U8) : Result (core.result.Result key.KeyShare Abort) := do
  let r ← stored.open bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => key.KeyShare.decode val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.KeyShare (core.convert.FromSame Abort) residual

/-- [graupel::stored::{graupel::key::KeyShare}::unseal_dealt]:
    Source: 'graupel/core/src/stored.rs' -/
def _root_.graupel.stored.KeyShare.unseal_dealt
  (bytes : Slice Std.U8) : Result (core.result.Result key.KeyShare Abort) := do
  let r ← stored.KeyShare.unseal bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
        val.group.handle val.group.table
    let dealt : Bool ←
      if b
      then
        if val.order = 0#u64
        then
          let a := Array.repeat 64#usize 0#u8
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
            val.origin a
        else ok false
      else ok false
    if dealt
    then ok (core.result.Result.Ok val)
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.KeyShare (core.convert.FromSame Abort) residual

/-- [graupel::stored::file_order]:
    Source: 'graupel/core/src/stored.rs' -/
def _root_.graupel.stored.file_order
  (key1 : Array Std.U8 1952#usize) (table1 : Array Std.U8 64#usize)
  (file : Slice Std.U8) :
  Result (Option Std.U64)
  := do
  let b ← ext.key_file_holds key1 table1 file
  if b
  then
    let order := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut order)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) file
        { «end» := 8#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let order1 := to_slice_mut_back s2
    let i ← lift (core.num.U64.from_le_bytes order1)
    ok (some i)
  else ok none

/-- [graupel::stored::{graupel::key::KeyShare}::retired_by]:
    Source: 'graupel/core/src/stored.rs' -/
def _root_.graupel.stored.KeyShare.retired_by
  (self : key.KeyShare) (file : Slice Std.U8) : Result Bool := do
  let order ← stored.file_order self.group.public_key self.group.table file
  let s ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
  let a ← hash.committee self.group.threshold 0#u64 s
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.committee a
  if b
  then
    core.cmp.PartialOrd.gt.trait_default
      (core.option.Option.Insts.CoreCmpPartialOrdOption core.cmp.PartialOrdU64)
      order (some self.order)
  else ok false

end graupel
