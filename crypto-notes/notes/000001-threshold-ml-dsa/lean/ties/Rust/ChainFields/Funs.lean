-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainFields.Types
import Rust.ChainFields.Ext
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.MapEnds
import Rust.Std.Extra.MapMore
import Rust.Std.Extra.Numbers
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_fields

variable [X : Ext]

/-- Trait implementation: [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T; N]}]
    Source: 'core/src/array/equality.rs' -/
@[reducible]
def _root_.chain_fields.Array.Insts.CoreCmpPartialEqArray {T : Type} {U : Type} (N : Std.Usize)
  (cmpPartialEqInst : core.cmp.PartialEq T U) : core.cmp.PartialEq (Array T N)
  (Array U N) := {
  eq := core.array.equality.PartialEqArray.eq cmpPartialEqInst
  ne := core.array.equality.PartialEqArray.ne cmpPartialEqInst
}

/-- Trait implementation: [core::borrow::{impl core::borrow::Borrow<T> for T}]
    Source: 'core/src/borrow.rs' -/
@[reducible]
def _root_.chain_fields.core.borrow.Borrow.Blanket (T : Type) : core.borrow.Borrow T T := {
  borrow := core.borrow.Borrow.Blanket.borrow
}

/-- Trait implementation: [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.chain_fields.Pair.Insts.CoreCmpPartialEqPair {U : Type} {T : Type} (cmpPartialEqInst :
  core.cmp.PartialEq U U) (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
  core.cmp.PartialEq (U × T) (U × T) := {
  eq := Pair.Insts.CoreCmpPartialEqPair.eq cmpPartialEqInst cmpPartialEqInst1
  ne := Pair.Insts.CoreCmpPartialEqPair.ne cmpPartialEqInst cmpPartialEqInst1
}

/-- Trait implementation: [core::tuple::{impl core::cmp::Eq for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
impl_def Pair.Insts.CoreCmpEq {U : Type} {T : Type} (cmpEqInst : core.cmp.Eq U)
  (cmpEqInst1 : core.cmp.Eq T) : core.cmp.Eq (U × T) := {
  partialEqInst := Pair.Insts.CoreCmpPartialEqPair cmpEqInst.partialEqInst
    cmpEqInst1.partialEqInst
  assert_fields_are_eq := core.cmp.Eq.assert_fields_are_eq.trait_default
    (Pair.Insts.CoreCmpEq cmpEqInst cmpEqInst1)
}

/-- Trait implementation: [core::tuple::{impl core::cmp::PartialOrd<(U, T)> for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.chain_fields.Pair.Insts.CoreCmpPartialOrdPair {U : Type} {T : Type} (cmpPartialOrdInst :
  core.cmp.PartialOrd U U) (cmpPartialOrdInst1 : core.cmp.PartialOrd T T) :
  core.cmp.PartialOrd (U × T) (U × T) := {
  partialEqInst := Pair.Insts.CoreCmpPartialEqPair
    cmpPartialOrdInst.partialEqInst cmpPartialOrdInst1.partialEqInst
  partial_cmp := Pair.Insts.CoreCmpPartialOrdPair.partial_cmp cmpPartialOrdInst
    cmpPartialOrdInst1
  lt := Pair.Insts.CoreCmpPartialOrdPair.lt cmpPartialOrdInst
    cmpPartialOrdInst1
}

/-- Trait implementation: [core::tuple::{impl core::cmp::Ord for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
impl_def Pair.Insts.CoreCmpOrd {U : Type} {T : Type} (cmpOrdInst : core.cmp.Ord
  U) (cmpOrdInst1 : core.cmp.Ord T) : core.cmp.Ord (U × T) := {
  eqInst := Pair.Insts.CoreCmpEq cmpOrdInst.eqInst cmpOrdInst1.eqInst
  partialOrdInst := Pair.Insts.CoreCmpPartialOrdPair cmpOrdInst.partialOrdInst
    cmpOrdInst1.partialOrdInst
  cmp := Pair.Insts.CoreCmpOrd.cmp cmpOrdInst cmpOrdInst1
  min := core.cmp.Ord.min.trait_default (Pair.Insts.CoreCmpOrd cmpOrdInst
    cmpOrdInst1)
}

/-- [chain_core::bytes::get_u16]:
    Source: 'core/src/bytes.rs' -/
def _root_.chain_fields.chain_core.bytes.get_u16 (input : Slice Std.U8) : Result Std.Usize := do
  let i ← Slice.index_usize input 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 * 256#usize
  let i3 ← Slice.index_usize input 1#usize
  let i4 ← lift (UScalar.cast .Usize i3)
  i2 + i4

/-- [chain_core::committee::MAX_MEMBERS]
    Source: 'core/src/committee.rs' -/
@[global_simps, irreducible]
def _root_.chain_fields.chain_core.committee.MAX_MEMBERS : Std.Usize := 1024#usize

/-- [chain_core::committee::faults]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_fields.chain_core.committee.faults (n : Std.Usize) : Result Std.Usize := do
  let i ← n - 1#usize
  i / 3#usize

/-- [chain_core::committee::quorum]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_fields.chain_core.committee.quorum (n : Std.Usize) : Result Std.Usize := do
  let i ← chain_core.committee.faults n
  n - i

/-- [chain_core::SIGNATURE]
    Source: 'core/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.chain_fields.chain_core.SIGNATURE : Std.Usize := 3309#usize

/-- [chain_core::list::head]:
    Source: 'core/src/list.rs' -/
def _root_.chain_fields.chain_core.list.head (n : Std.Usize) : Result Std.Usize := do
  let i ← n + 7#usize
  let i1 ← i / 8#usize
  2#usize + i1

/-- [chain_core::list::size]:
    Source: 'core/src/list.rs' -/
def _root_.chain_fields.chain_core.list.size
  (n : Std.Usize) (count : Std.Usize) : Result Std.Usize := do
  let i ← chain_core.list.head n
  let i1 ← count * chain_core.SIGNATURE
  i + i1

/-- [chain_core::list::bit]:
    Source: 'core/src/list.rs' -/
def _root_.chain_fields.chain_core.list.bit
  (list : Slice Std.U8) (i : Std.Usize) : Result Bool := do
  let i1 ← i / 8#usize
  let i2 ← 2#usize + i1
  let i3 ← Slice.index_usize list i2
  let i4 ← i % 8#usize
  let i5 ← i3 >>> i4
  let i6 ← lift (i5 &&& 1#u8)
  ok (i6 = 1#u8)

/-- [chain_core::list::shaped]:
    Source: 'core/src/list.rs' -/
def _root_.chain_fields.chain_core.list.shaped
  (n : Std.Usize) (count : Std.Usize) (list : Slice Std.U8) : Result Bool := do
  if n <= chain_core.committee.MAX_MEMBERS
  then
    if count <= n
    then
      let i := Slice.len list
      let i1 ← chain_core.list.size n count
      if i = i1
      then let i2 ← chain_core.bytes.get_u16 list
           ok (i2 = n)
      else ok false
    else ok false
  else ok false

/-- [chain_core::list::signers]: loop body 0:
    Source: 'core/src/list.rs' -/
@[rust_loop_body]
def _root_.chain_fields.chain_core.list.signers_loop.body
  (n : Std.Usize) (list : Slice Std.U8) (bits : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (padded : Bool) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Bool × Std.Usize)
    ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  if i < bits
  then
    let b ← chain_core.list.bit list i
    let (out1, padded1) ←
      if b
      then
        if i < n
        then do
             let out2 ← alloc.vec.Vec.push out i
             ok (out2, padded)
        else ok (out, true)
      else ok (out, padded)
    let i1 ← i + 1#usize
    ok (cont (out1, padded1, i1))
  else ok (done (out, padded))

/-- [chain_core::list::signers]: loop 0:
    Source: 'core/src/list.rs' -/
@[rust_loop]
def _root_.chain_fields.chain_core.list.signers_loop
  (n : Std.Usize) (list : Slice Std.U8) (out : alloc.vec.Vec Std.Usize)
  (padded : Bool) (bits : Std.Usize) (i : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (out1, padded1, i1) => chain_core.list.signers_loop.body n list bits
      out1 padded1 i1)
    (out, padded, i)

/-- [chain_core::list::signers]:
    Source: 'core/src/list.rs' -/
def _root_.chain_fields.chain_core.list.signers
  (n : Std.Usize) (count : Std.Usize) (list : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let b ← chain_core.list.shaped n count list
  if b
  then
    let i ← chain_core.list.head n
    let i1 ← i - 2#usize
    let bits ← 8#usize * i1
    let (out, padded) ←
      chain_core.list.signers_loop n list (alloc.vec.Vec.new Std.Usize) false
        bits 0#usize
    let (o, b1) ←
      if padded
      then ok (none, true)
      else
        let i2 := alloc.vec.Vec.len out
        if i2 != count
        then ok (none, true)
        else ok (some out, false)
    if b1
    then ok o
    else ok o
  else ok none

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.chain_fields.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u16}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.chain_fields.U16.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U16 := {
  coremarkerCopyInst := core.marker.CopyU16
  coredefaultDefaultInst := core.default.DefaultU16
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.chain_fields.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.chain_fields.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [chain_prepared::parts::ones]: loop body 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop_body]
def _root_.chain_fields.parts.ones_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize bytes1 i
    let i2 ← core.num.U8.count_ones i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let sum1 ← sum + i3
    ok (cont (iter1, sum1))

/-- [chain_prepared::parts::ones]: loop 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop]
def _root_.chain_fields.parts.ones_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => parts.ones_loop.body bytes1 iter1 sum1)
    (iter, sum)

/-- [chain_prepared::parts::ones]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.ones (bytes1 : Slice Std.U8) : Result Std.Usize := do
  let i := Slice.len bytes1
  parts.ones_loop { start := 0#usize, «end» := i } bytes1 0#usize

/-- [chain_prepared::parts::cut]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.cut
  (n : Std.Usize) (bytes1 : Slice Std.U8) :
  Result (Option (votes.Certificate × Std.Usize × Std.Usize × Std.Usize))
  := do
  if n = 0#usize
  then ok none
  else
    if n > chain_core.committee.MAX_MEMBERS
    then ok none
    else
      let o ← codec.first n bytes1
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (side, «from») := val
        let i ← chain_core.list.head n
        let «to» ← «from» + i
        let i1 := Slice.len bytes1
        if i1 < «to»
        then ok none
        else
          let i2 ← «from» + 2#usize
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
              { start := i2, «end» := «to» }
          let i3 ← parts.ones s
          ok (some (side, «from», «to», i3))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (votes.Certificate × Std.Usize × Std.Usize × Std.Usize) residual

/-- [chain_prepared::votes::SET]
    Source: 'prepared/src/votes.rs' -/
@[global_simps, irreducible] def _root_.chain_fields.votes.SET : Std.Usize := 16#usize

/-- [chain_prepared::parts::long]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.long (n : Std.Usize) : Result Std.Usize := do
  let i ← chain_core.committee.faults n
  let i1 ← i + 1#usize
  let i2 ← varve.wire.KEY * i1
  votes.SET + i2

/-- [chain_prepared::parts::same]: loop body 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop_body]
def _root_.chain_fields.parts.same_loop.body
  (voters : Slice Std.U16) (signers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    if all
    then
      let i1 ← Slice.index_usize voters i
      let i2 ← lift (core.convert.num.FromUsizeU16.from i1)
      let i3 ← Slice.index_usize signers i
      let i4 ← i3 + 1#usize
      ok (cont (iter1, i2 = i4))
    else ok (cont (iter1, false))

/-- [chain_prepared::parts::same]: loop 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop]
def _root_.chain_fields.parts.same_loop
  (iter : core.ops.range.Range Std.Usize) (voters : Slice Std.U16)
  (signers : Slice Std.Usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => parts.same_loop.body voters signers iter1 all1)
    (iter, all)

/-- [chain_prepared::parts::same]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.same
  (voters : Slice Std.U16) (signers : Slice Std.Usize) : Result Bool := do
  let i := Slice.len voters
  let i1 := Slice.len signers
  let i2 := Slice.len voters
  parts.same_loop { start := 0#usize, «end» := i2 } voters signers (i = i1)

/-- [chain_prepared::parts::next]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.next (n : Std.Usize) (rest : Slice Std.U8) : Result Std.Usize := do
  let i := Slice.len rest
  let i1 ← parts.long n
  if i >= i1
  then
    let o ← varve.setup.set_of rest 0#usize n
    match o with
    | none =>
      let i2 := Slice.len rest
      core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 varve.wire.KEY
    | some set =>
      let i2 := alloc.vec.Vec.len set
      let i3 ← chain_core.committee.faults n
      let i4 ← i3 + 1#usize
      if i2 = i4
      then parts.long n
      else
        let i5 := Slice.len rest
        core.cmp.Ord.min.trait_default core.cmp.OrdUsize i5 varve.wire.KEY
  else
    let i2 := Slice.len rest
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 varve.wire.KEY

/-- [chain_prepared::parts::starts]: loop body 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop_body]
def _root_.chain_fields.parts.starts_loop.body
  (n : Std.Usize) (fields1 : Slice Std.U8) (count : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i := Slice.len fields1
  if «at» < i
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) fields1
        { start := «at» }
    let i1 ← parts.next n s
    let i2 ← parts.long n
    let count1 ← if i1 = i2
                 then count + 1#usize
                 else ok count
    let at1 ← «at» + votes.SET
    ok (cont (count1, at1))
  else ok (done count)

/-- [chain_prepared::parts::starts]: loop 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop]
def _root_.chain_fields.parts.starts_loop
  (n : Std.Usize) (fields1 : Slice Std.U8) (count : Std.Usize)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (count1, at1) => parts.starts_loop.body n fields1 count1 at1)
    (count, «at»)

/-- [chain_prepared::parts::starts]:
    Source: 'prepared/src/parts.rs' -/
@[reducible]
def _root_.chain_fields.parts.starts
  (n : Std.Usize) (fields1 : Slice Std.U8) : Result Std.Usize := do
  parts.starts_loop n fields1 0#usize 0#usize

/-- [chain_prepared::parts::plain]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.plain
  (n : Std.Usize) (count : Std.Usize) (fields1 : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len fields1
  let i1 ← varve.wire.KEY * count
  let i2 ← parts.starts n fields1
  let i3 ← parts.long n
  let i4 ← i3 - varve.wire.KEY
  let i5 ← i2 * i4
  let i6 ← i1 + i5
  ok (i = i6)

/-- [chain_prepared::parts::spread]: loop body 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop_body]
def _root_.chain_fields.parts.spread_loop.body
  (part : Std.Usize) (n : Std.Usize) (fields1 : Slice Std.U8)
  (signatures : Slice Std.U8) (out : alloc.vec.Vec Std.U8) («at» : Std.Usize)
  («from» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize × Std.Usize) (Option
    (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len signatures
  if «at» < i
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) fields1
        { start := «from» }
    let len ← parts.next n s
    let i1 := Slice.len signatures
    let i2 ← «at» + chain_core.SIGNATURE
    let «to» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
    let i3 ← len + chain_core.SIGNATURE
    if part < i3
    then ok (done none)
    else
      let i4 ← «from» + len
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) fields1
          { start := «from», «end» := i4 }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      let i5 := alloc.vec.Vec.len out1
      let i6 ← part - len
      let i7 ← i6 - chain_core.SIGNATURE
      let i8 ← i5 + i7
      let out2 ← alloc.vec.Vec.resize core.clone.CloneU8 out1 i8 0#u8
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) signatures
          { start := «at», «end» := «to» }
      let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
      let from1 ← «from» + len
      ok (cont (out3, «to», from1))
  else ok (done (some out))

/-- [chain_prepared::parts::spread]: loop 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop]
def _root_.chain_fields.parts.spread_loop
  (part : Std.Usize) (n : Std.Usize) (fields1 : Slice Std.U8)
  (signatures : Slice Std.U8) (out : alloc.vec.Vec Std.U8) («at» : Std.Usize)
  («from» : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (out1, at1, from1) => parts.spread_loop.body part n fields1 signatures
      out1 at1 from1)
    (out, «at», «from»)

/-- [chain_prepared::parts::spread]:
    Source: 'prepared/src/parts.rs' -/
@[reducible]
def _root_.chain_fields.parts.spread
  (part : Std.Usize) (n : Std.Usize) (fields1 : Slice Std.U8)
  (signatures : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  parts.spread_loop part n fields1 signatures out 0#usize 0#usize

/-- [chain_prepared::parts::arrange]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.arrange
  (part : Std.Usize) (n : Std.Usize) (body : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← parts.cut n body
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (side, «from», «to», count) := val
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
        { start := «from» }
    let o1 ← chain_core.list.signers n count s
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 ← lift (Array.to_slice side.voters)
      let o2 ← varve.setup.set_of s1 0#usize n
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let b := core.option.Option.is_some side.seed
        if b
        then
          let s2 := alloc.vec.Vec.deref val2
          let s3 := alloc.vec.Vec.deref val1
          let b1 ← parts.same s2 s3
          if b1
          then
            let s4 ←
              bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref
                side.fields
            let b2 ← parts.plain n count s4
            if b2
            then
              let b3 ← bytes.bytes.Bytes.new
              let out ← codec.encoded { side with fields := b3 }
              let s5 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
                  { start := «from», «end» := «to» }
              let out1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
              let s6 ←
                bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref
                  side.fields
              let s7 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
                  { start := «to» }
              parts.spread part n s6 s7 out1
            else ok none
          else ok none
        else
          let b1 ← bytes.bytes.Bytes.new
          let out ← codec.encoded { side with fields := b1 }
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
              { start := «from», «end» := «to» }
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
          let s3 ←
            bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref side.fields
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
              { start := «to» }
          parts.spread part n s3 s4 out1
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec Std.U8) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U8) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [chain_prepared::parts::kept]: loop body 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop_body]
def _root_.chain_fields.parts.kept_loop.body
  (n : Std.Usize) (field : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done len)
  | some i =>
    let i1 ← Slice.index_usize field i
    if i1 != 0#u8
    then let len1 ← parts.long n
         ok (cont (iter1, len1))
    else ok (cont (iter1, len))

/-- [chain_prepared::parts::kept]: loop 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop]
def _root_.chain_fields.parts.kept_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (field : Slice Std.U8) (len : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len1) => parts.kept_loop.body n field iter1 len1)
    (iter, len)

/-- [chain_prepared::parts::kept]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.kept (n : Std.Usize) (field : Slice Std.U8) : Result Std.Usize := do
  let i := Slice.len field
  let len ←
    parts.kept_loop { start := varve.wire.KEY, «end» := i } n field
      varve.wire.KEY
  let i1 := Slice.len field
  if len <= i1
  then ok len
  else ok 0#usize

/-- [chain_prepared::parts::gather]: loop body 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop_body]
def _root_.chain_fields.parts.gather_loop.body
  (part : Std.Usize) (n : Std.Usize) (seeded : Bool) (parts1 : Slice Std.U8)
  (fields1 : alloc.vec.Vec Std.U8) (signatures : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
    Std.Usize) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len parts1
  if «at» < i
  then
    let i1 ← part - chain_core.SIGNATURE
    let mid ← «at» + i1
    let «to» ← «at» + part
    let fields2 ←
      if seeded
      then
        do
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) parts1
            { start := «at», «end» := mid }
        let i2 ← parts.kept n s
        let i3 ← «at» + i2
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) parts1
            { start := «at», «end» := i3 }
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 fields1 s1
      else ok fields1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) parts1 { start := mid, «end» := «to» }
    let signatures1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 signatures s
    ok (cont (fields2, signatures1, «to»))
  else ok (done (fields1, signatures))

/-- [chain_prepared::parts::gather]: loop 0:
    Source: 'prepared/src/parts.rs' -/
@[rust_loop]
def _root_.chain_fields.parts.gather_loop
  (part : Std.Usize) (n : Std.Usize) (seeded : Bool) (parts1 : Slice Std.U8)
  (fields1 : alloc.vec.Vec Std.U8) (signatures : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (fields2, signatures1, at1) => parts.gather_loop.body part n seeded
      parts1 fields2 signatures1 at1)
    (fields1, signatures, «at»)

/-- [chain_prepared::parts::gather]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.gather
  (part : Std.Usize) (n : Std.Usize) (seeded : Bool) (parts1 : Slice Std.U8)
  (room : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let signatures := alloc.vec.Vec.with_capacity Std.U8 room
  parts.gather_loop part n seeded parts1 (alloc.vec.Vec.new Std.U8) signatures
    0#usize

/-- [chain_prepared::parts::restore]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.restore
  (part : Std.Usize) (n : Std.Usize) (arranged : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← parts.cut n arranged
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (side, «from», «to», count) := val
    let i := Slice.len arranged
    let i1 ← i - «to»
    let i2 ← count * part
    if i1 != i2
    then ok none
    else
      let b := core.option.Option.is_some side.seed
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) arranged
          { start := «to» }
      let i3 ← count * chain_core.SIGNATURE
      let (fields1, signatures) ← parts.gather part n b s i3
      let b1 ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from fields1
      let out ← codec.encoded { side with fields := b1 }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) arranged
          { start := «from», «end» := «to» }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      let s2 := alloc.vec.Vec.deref signatures
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
      ok (some out2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [chain_prepared::parts::before]:
    Source: 'prepared/src/parts.rs' -/
def _root_.chain_fields.parts.before
  (n : Std.Usize) (bytes1 : Slice Std.U8) : Result (Option Std.Usize) := do
  let o ← parts.cut n bytes1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (side, «from», _, _) := val
    let b ← bytes.bytes.Bytes.is_empty side.fields
    if b
    then ok (some «from»)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.Usize residual

/-- [chain_prepared::votes::KEPT]
    Source: 'prepared/src/votes.rs' -/
@[global_simps, irreducible] def _root_.chain_fields.votes.KEPT : Std.Usize := 256#usize

/-- [chain_prepared::votes::MOST]
    Source: 'prepared/src/votes.rs' -/
@[global_simps, irreducible]
def _root_.chain_fields.votes.MOST : Result Std.Usize := 1#usize <<< 16#i32

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::row]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Prepared.row
  (self : votes.Prepared) (view : Std.U64) : Result (Option Std.Usize) := do
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
  varve.table.Table.place_of self.table s view

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::len]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Prepared.len
  (self : votes.Prepared) (j : Std.U16) : Result Std.Usize := do
  let s := alloc.vec.Vec.deref self.table.head.dealers
  let o ← varve.setup.place s j
  match o with
  | none =>
    let s1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
    let i ← s1.f + 1#usize
    let i1 ← varve.wire.KEY * i
    votes.SET + i1
  | some _ => ok varve.wire.KEY

/-- [chain_prepared::votes::gave]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.gave (point : Option (alloc.vec.Vec Std.U16)) : Result Bool := do
  match point with
  | none => ok false
  | some point1 =>
    let _ ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) point1
    ok true

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::check]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Prepared.check
  (self : votes.Prepared) (row : Std.Usize) (view : Std.U64) (j : Std.U16)
  (keys : Slice Std.U8) :
  Result Bool
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice varve.table.Row)
      self.table.rows row
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
  let o ← varve.table.Row.check r s self.table.head view j keys
  votes.gave o

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::check_hashed]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Prepared.check_hashed
  (self : votes.Prepared) (hashed : varve.table.HashedHead) (row : Std.Usize)
  (view : Std.U64) (j : Std.U16) (keys : Slice Std.U8) :
  Result Bool
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice varve.table.Row)
      self.table.rows row
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
  let o ← varve.table.Row.check_hashed r s hashed view j keys
  ok (core.option.Option.is_some o)

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::field]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Prepared.field
  (self : votes.Prepared) (row : Std.Usize) (view : Std.U64)
  (voter : varve.table.Voter) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice varve.table.Row)
      self.table.rows row
  varve.table.Voter.field voter s self.table.head r view

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::open]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Prepared.open
  (self : votes.Prepared) (row : Std.Usize) (view : Std.U64)
  (voters : Slice Std.U16) (fields1 : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option ((Array Std.U8 32#usize) × bytes.bytes.Bytes))
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice varve.table.Row)
      self.table.rows row
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
  let o ← varve.table.Row.open_seed r s self.table.head view voters fields1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (seed, value) := val
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U16) value { start := varve.setup.WIDTH }
    let v ← varve.open.packed s1
    let b ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from v
    ok (some (seed, b))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Array Std.U8 32#usize) × bytes.bytes.Bytes) residual

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::cut]: loop body 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop_body]
def _root_.chain_fields.votes.Prepared.cut_loop.body
  (self : votes.Prepared) (voters : Slice Std.U16) (bytes1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (fields1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize) (Option (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i := Slice.len bytes1
    if «at» = i
    then ok (done (some fields1))
    else ok (done none)
  | some i =>
    let i1 ← Slice.index_usize voters i
    let len ← votes.Prepared.len self i1
    let i2 := Slice.len bytes1
    let i3 ← i2 - «at»
    if i3 < len
    then ok (done none)
    else
      let i4 ← «at» + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
          { start := «at», «end» := i4 }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let fields2 ← alloc.vec.Vec.push fields1 v
      let at1 ← «at» + len
      ok (cont (iter1, fields2, at1))

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::cut]: loop 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop]
def _root_.chain_fields.votes.Prepared.cut_loop
  (iter : core.ops.range.Range Std.Usize) (self : votes.Prepared)
  (voters : Slice Std.U16) (bytes1 : Slice Std.U8)
  (fields1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, fields2, at1) => votes.Prepared.cut_loop.body self voters
      bytes1 iter1 fields2 at1)
    (iter, fields1, «at»)

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::cut]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Prepared.cut
  (self : votes.Prepared) (voters : Slice Std.U16) (bytes1 : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len voters
  let fields1 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len voters
  votes.Prepared.cut_loop { start := 0#usize, «end» := i1 } self voters bytes1
    fields1 0#usize

/-- [chain_prepared::votes::zero]: loop body 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop_body]
def _root_.chain_fields.votes.zero_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (all : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    if all
    then let i1 ← Slice.index_usize bytes1 i
         ok (cont (iter1, i1 = 0#u8))
    else ok (cont (iter1, false))

/-- [chain_prepared::votes::zero]: loop 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop]
def _root_.chain_fields.votes.zero_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8) (all : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => votes.zero_loop.body bytes1 iter1 all1)
    (iter, all)

/-- [chain_prepared::votes::zero]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.zero (bytes1 : Slice Std.U8) : Result Bool := do
  let i := Slice.len bytes1
  votes.zero_loop { start := 0#usize, «end» := i } bytes1 true

/-- [chain_prepared::votes::ends_at]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.ends_at (field : Slice Std.U8) (len : Std.Usize) : Result Bool := do
  let i := Slice.len field
  let i1 ← i - 8#usize
  if len <= i1
  then
    let i2 ← 8#usize + len
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) field
        { start := i2 }
    votes.zero s
  else ok false

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::take]: loop body 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop_body]
def _root_.chain_fields.votes.Prepared.take_loop.body
  (self : votes.Prepared) (count : Std.Usize)
  (iter : alloc.collections.btree.map.Iter Std.U16 bytes.bytes.Bytes)
  (voters : alloc.vec.Vec Std.U16)
  (fields1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (padded : Bool) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Std.U16
    bytes.bytes.Bytes) × (alloc.vec.Vec Std.U16) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec Std.U16) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done (voters, fields1, padded))
  | some p =>
    let (j, field) := p
    let i := alloc.vec.Vec.len voters
    if i < count
    then
      let len ← votes.Prepared.len self j
      let padded1 : Bool ←
        if padded
        then
          do
          let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref field
          votes.ends_at s len
        else ok false
      let voters1 ← alloc.vec.Vec.push voters j
      if padded1
      then
        let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref field
        let i1 ← 8#usize + len
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
            { start := 8#usize, «end» := i1 }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let fields2 ← alloc.vec.Vec.push fields1 v
        ok (cont (iter1, voters1, fields2, true))
      else
        let fields2 ← alloc.vec.Vec.push fields1 (alloc.vec.Vec.new Std.U8)
        ok (cont (iter1, voters1, fields2, false))
    else ok (cont (iter1, voters, fields1, padded))

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::take]: loop 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop]
def _root_.chain_fields.votes.Prepared.take_loop
  (iter : alloc.collections.btree.map.Iter Std.U16 bytes.bytes.Bytes)
  (self : votes.Prepared) (count : Std.Usize) (voters : alloc.vec.Vec Std.U16)
  (fields1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (padded : Bool) :
  Result ((alloc.vec.Vec Std.U16) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool)
  := do
  loop
    (fun (iter1, voters1, fields2, padded1) => votes.Prepared.take_loop.body
      self count iter1 voters1 fields2 padded1)
    (iter, voters, fields1, padded)

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::take]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Prepared.take
  (self : votes.Prepared)
  (held : alloc.collections.btree.map.BTreeMap Std.U16 bytes.bytes.Bytes
  Global) (count : Std.Usize) :
  Result (Option ((alloc.vec.Vec Std.U16) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal held
  let (voters, fields1, padded) ←
    votes.Prepared.take_loop iter self count (alloc.vec.Vec.new Std.U16)
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true
  if padded
  then ok (some (voters, fields1))
  else ok none

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::serves]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Prepared.serves
  (self : votes.Prepared) (members : Std.Usize) (helpers : Std.Usize) :
  Result Bool
  := do
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
  if s.n = members
  then
    let s1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
    if s1.f < helpers
    then let b ← alloc.vec.Vec.is_empty Global self.table.rows
         ok (¬ b)
    else ok false
  else ok false

/-- [chain_prepared::votes::{chain_prepared::votes::Prepared}::fits]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Prepared.fits
  (self : votes.Prepared) (j : Std.U16) (voter : varve.table.Voter) :
  Result Bool
  := do
  let o ← votes.Prepared.field self 0#usize 1#u64 voter
  match o with
  | none => ok false
  | some field =>
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) field
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v
    votes.Prepared.check self 0#usize 1#u64 j s

/-- [chain_prepared::votes::number]: loop body 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop_body]
def _root_.chain_fields.votes.number_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← out * 256#u128
    let i2 ← Slice.index_usize bytes1 i
    let i3 ← lift (core.convert.num.FromU128U8.from i2)
    let out1 ← i1 + i3
    ok (cont (iter1, out1))

/-- [chain_prepared::votes::number]: loop 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop]
def _root_.chain_fields.votes.number_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  (out : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, out1) => votes.number_loop.body bytes1 iter1 out1)
    (iter, out)

/-- [chain_prepared::votes::number]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.number (bytes1 : Slice Std.U8) : Result Std.U128 := do
  let i := Slice.len bytes1
  votes.number_loop { start := 0#usize, «end» := i } bytes1 0#u128

/-- [chain_prepared::votes::field]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.field
  (size : Std.Usize) (view : Std.U64) (keys : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len keys
  let i1 ← 8#usize + i
  if i1 > size
  then ok none
  else
    let out := alloc.vec.Vec.with_capacity Std.U8 size
    let a ← lift (core.num.U64.to_be_bytes view)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 keys
    let out3 ← alloc.vec.Vec.resize core.clone.CloneU8 out2 size 0#u8
    ok (some out3)

/-- [chain_prepared::votes::view_of]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.view_of (field : Slice Std.U8) : Result Std.U64 := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) field { «end» := 8#usize }
  let i ← votes.number s
  ok (UScalar.cast .U64 i)

/-- [chain_prepared::votes::{impl core::default::Default for chain_prepared::votes::Certificate}::default]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Certificate.Insts.CoreDefaultDefault.default
  : Result votes.Certificate := do
  let o ←
    core.option.Option.Insts.CoreDefaultDefault.default (Array Std.U8 32#usize)
  let b ← bytes.bytes.Bytes.Insts.CoreDefaultDefault.default
  let a ← core.default.DefaultArray.default 16#usize core.default.DefaultU8
  let b1 ← bytes.bytes.Bytes.Insts.CoreDefaultDefault.default
  ok { seed := o, tail := b, voters := a, fields := b1 }

/-- Trait implementation: [chain_prepared::votes::{impl core::default::Default for chain_prepared::votes::Certificate}]
    Source: 'prepared/src/votes.rs' -/
@[reducible]
def _root_.chain_fields.votes.Certificate.Insts.CoreDefaultDefault : core.default.Default
  votes.Certificate := {
  default := votes.Certificate.Insts.CoreDefaultDefault.default
}

/-- [chain_prepared::votes::{impl core::cmp::PartialEq<chain_prepared::votes::Certificate> for chain_prepared::votes::Certificate}::eq]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Certificate.Insts.CoreCmpPartialEqCertificate.eq
  (self : votes.Certificate) (other : votes.Certificate) : Result Bool := do
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (Array.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8)
      self.seed other.seed
  if b
  then
    let b1 ←
      bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq self.tail other.tail
    if b1
    then
      let b2 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.voters
          other.voters
      if b2
      then
        bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq self.fields
          other.fields
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [chain_prepared::votes::{impl core::cmp::PartialEq<chain_prepared::votes::Certificate> for chain_prepared::votes::Certificate}]
    Source: 'prepared/src/votes.rs' -/
@[reducible]
impl_def votes.Certificate.Insts.CoreCmpPartialEqCertificate :
  core.cmp.PartialEq votes.Certificate votes.Certificate := {
  eq := votes.Certificate.Insts.CoreCmpPartialEqCertificate.eq
  ne := core.cmp.PartialEq.ne.trait_default
    votes.Certificate.Insts.CoreCmpPartialEqCertificate
}

/-- [chain_prepared::votes::{chain_prepared::votes::Certificate}::empty]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Certificate.empty : Result votes.Certificate := do
  let b ← bytes.bytes.Bytes.new
  let a := Array.repeat 16#usize 0#u8
  let b1 ← bytes.bytes.Bytes.new
  ok { seed := none, tail := b, voters := a, fields := b1 }

/-- [chain_prepared::votes::{chain_prepared::votes::Certificate}::is_empty]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Certificate.is_empty (self : votes.Certificate) : Result Bool := do
  let b := core.option.Option.is_none self.seed
  if b
  then
    let b1 ← bytes.bytes.Bytes.is_empty self.tail
    if b1
    then
      let s ← lift (Array.to_slice self.voters)
      let b2 ← votes.zero s
      if b2
      then bytes.bytes.Bytes.is_empty self.fields
      else ok false
    else ok false
  else ok false

/-- [chain_prepared::votes::max_fields]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.max_fields (n : Std.Usize) : Result Std.Usize := do
  let i ← lift (core.num.Usize.saturating_sub n 1#usize)
  let f ← i / 3#usize
  let i1 ← n - f
  let i2 ← varve.wire.KEY * i1
  let i3 ← varve.wire.KEY * f
  let i4 ← votes.SET + i3
  let i5 ← f * i4
  i2 + i5

/-- [chain_prepared::votes::{chain_prepared::votes::Reads}::table]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Reads.table
  (prepared : alloc.sync.Arc votes.Prepared) : Result votes.Reads := do
  let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global prepared
  let h ← varve.table.Head.Insts.CoreCloneClone.clone p.table.head
  let hashed ← varve.table.HashedHead.new h
  let a ← alloc.sync.Arc.new hashed
  ok (votes.Reads.Table prepared a)

/-- [chain_prepared::votes::{impl core::cmp::PartialEq<chain_prepared::votes::Refusal> for chain_prepared::votes::Refusal}::eq]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Refusal.Insts.CoreCmpPartialEqRefusal.eq
  (self : votes.Refusal) (other : votes.Refusal) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | votes.Refusal.Malformed __self_0 =>
      match other with
      | votes.Refusal.Malformed __arg1_0 =>
        lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
      | votes.Refusal.Unknown _ => ok true
      | votes.Refusal.Twice _ => ok true
      | votes.Refusal.Few _ _ => ok true
      | votes.Refusal.Failed => ok true
    | votes.Refusal.Unknown __self_0 =>
      match other with
      | votes.Refusal.Malformed _ => ok true
      | votes.Refusal.Unknown __arg1_0 =>
        lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
      | votes.Refusal.Twice _ => ok true
      | votes.Refusal.Few _ _ => ok true
      | votes.Refusal.Failed => ok true
    | votes.Refusal.Twice __self_0 =>
      match other with
      | votes.Refusal.Malformed _ => ok true
      | votes.Refusal.Unknown _ => ok true
      | votes.Refusal.Twice __arg1_0 =>
        lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
      | votes.Refusal.Few _ _ => ok true
      | votes.Refusal.Failed => ok true
    | votes.Refusal.Few __self_0 __self_1 =>
      match other with
      | votes.Refusal.Malformed _ => ok true
      | votes.Refusal.Unknown _ => ok true
      | votes.Refusal.Twice _ => ok true
      | votes.Refusal.Few __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
        if b
        then lift (core.cmp.impls.PartialEqU32.eq __self_1 __arg1_1)
        else ok false
      | votes.Refusal.Failed => ok true
    | votes.Refusal.Failed => ok true
  else ok false

/-- Trait implementation: [chain_prepared::votes::{impl core::cmp::PartialEq<chain_prepared::votes::Refusal> for chain_prepared::votes::Refusal}]
    Source: 'prepared/src/votes.rs' -/
@[reducible]
impl_def votes.Refusal.Insts.CoreCmpPartialEqRefusal : core.cmp.PartialEq
  votes.Refusal votes.Refusal := {
  eq := votes.Refusal.Insts.CoreCmpPartialEqRefusal.eq
  ne := core.cmp.PartialEq.ne.trait_default
    votes.Refusal.Insts.CoreCmpPartialEqRefusal
}

/-- [chain_prepared::votes::by_party]: loop body 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop_body]
def _root_.chain_fields.votes.by_party_loop.body
  (members : Std.Usize) (votes1 : Slice (Std.U32 × (Option bytes.bytes.Bytes)))
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.collections.btree.map.BTreeMap Std.U16 bytes.bytes.Bytes
  Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.map.BTreeMap Std.U16 bytes.bytes.Bytes Global))
    (core.result.Result (alloc.collections.btree.map.BTreeMap Std.U16
    bytes.bytes.Bytes Global) votes.Refusal))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok held))
  | some i =>
    let (signer, _) ← Slice.index_usize votes1 i
    let (_, o1) ← Slice.index_usize votes1 i
    match o1 with
    | none =>
      ok (done (core.result.Result.Err (votes.Refusal.Malformed signer)))
    | some field =>
      let i1 ← lift (UScalar.cast .Usize signer)
      if i1 >= members
      then ok (done (core.result.Result.Err (votes.Refusal.Unknown signer)))
      else
        let i2 ← lift (UScalar.cast .U16 signer)
        let i3 ← i2 + 1#u16
        let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone field
        let (o2, held1) ←
          alloc.collections.btree.map.BTreeMap.insert
            core.core.clone.CloneGlobal core.cmp.OrdU16 held i3 b
        let b1 := core.option.Option.is_some o2
        if b1
        then ok (done (core.result.Result.Err (votes.Refusal.Twice signer)))
        else ok (cont (iter1, held1))

/-- [chain_prepared::votes::by_party]: loop 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop]
def _root_.chain_fields.votes.by_party_loop
  (iter : core.ops.range.Range Std.Usize) (members : Std.Usize)
  (votes1 : Slice (Std.U32 × (Option bytes.bytes.Bytes)))
  (held : alloc.collections.btree.map.BTreeMap Std.U16 bytes.bytes.Bytes
  Global) :
  Result (core.result.Result (alloc.collections.btree.map.BTreeMap Std.U16
    bytes.bytes.Bytes Global) votes.Refusal)
  := do
  loop
    (fun (iter1, held1) => votes.by_party_loop.body members votes1 iter1 held1)
    (iter, held)

/-- [chain_prepared::votes::by_party]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.by_party
  (members : Std.Usize) (votes1 : Slice (Std.U32 × (Option bytes.bytes.Bytes)))
  :
  Result (core.result.Result (alloc.collections.btree.map.BTreeMap Std.U16
    bytes.bytes.Bytes Global) votes.Refusal)
  := do
  let held ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U16 bytes.bytes.Bytes
  let i := Slice.len votes1
  votes.by_party_loop { start := 0#usize, «end» := i } members votes1 held

/-- [chain_prepared::votes::joined]: loop body 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop_body]
def _root_.chain_fields.votes.joined_loop.body
  (fields1 : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize fields1 i
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [chain_prepared::votes::joined]: loop 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop]
def _root_.chain_fields.votes.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (fields1 : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => votes.joined_loop.body fields1 iter1 out1)
    (iter, out)

/-- [chain_prepared::votes::joined]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.joined
  (fields1 : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len fields1
  votes.joined_loop { start := 0#usize, «end» := i } fields1 (alloc.vec.Vec.new
    Std.U8)

/-- [chain_prepared::votes::{chain_prepared::votes::Side}::row]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Side.row
  (self : votes.Side) (view : Std.U64) : Result (Option Std.Usize) := do
  match self.reads with
  | votes.Reads.Nothing => ok none
  | votes.Reads.Table prepared _ =>
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global prepared
    votes.Prepared.row p view
  | votes.Reads.Unchecked => ok none

/-- [chain_prepared::votes::{chain_prepared::votes::Side}::checks]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Side.checks (self : votes.Side) : Result Bool := do
  let b : Bool ←
    match self.reads with
    | votes.Reads.Nothing => ok false
    | votes.Reads.Table _ _ => ok false
    | votes.Reads.Unchecked => ok true
  ok (¬ b)

/-- [chain_prepared::votes::{chain_prepared::votes::Side}::keys]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Side.keys
  (self : votes.Side) (voter : Option (alloc.sync.Arc varve.table.Voter))
  (view : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let o ← votes.Side.row self view
  match self.reads with
  | votes.Reads.Nothing => ok (alloc.vec.Vec.new Std.U8)
  | votes.Reads.Table prepared _ =>
    match o with
    | none => ok (alloc.vec.Vec.new Std.U8)
    | some row =>
      match voter with
      | none => ok (alloc.vec.Vec.new Std.U8)
      | some voter1 =>
        let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global prepared
        let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global voter1
        let o1 ← votes.Prepared.field p row view v
        match o1 with
        | none => ok (alloc.vec.Vec.new Std.U8)
        | some keys => ok keys
  | votes.Reads.Unchecked => ok (alloc.vec.Vec.new Std.U8)

/-- [chain_prepared::votes::{chain_prepared::votes::Side}::sign]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Side.sign
  (self : votes.Side) (size : Std.Usize)
  (voter : Option (alloc.sync.Arc varve.table.Voter)) (epoch : Std.U64)
  (view : Std.U64) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  if epoch != self.epoch
  then ok none
  else
    let v ← votes.Side.keys self voter view
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v1
    votes.field size view s

/-- [chain_prepared::votes::{chain_prepared::votes::Side}::passes]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Side.passes
  (self : votes.Side) (epoch : Std.U64) (view : Std.U64) (signer : Std.U32)
  (field : Slice Std.U8) :
  Result Bool
  := do
  if epoch != self.epoch
  then ok false
  else
    let i ← votes.view_of field
    if i != view
    then ok false
    else
      let i1 ← lift (UScalar.cast .Usize signer)
      if i1 >= self.members
      then ok false
      else
        let o ← votes.Side.row self view
        match self.reads with
        | votes.Reads.Nothing =>
          let b ← votes.Side.checks self
          if b
          then votes.ends_at field 0#usize
          else ok false
        | votes.Reads.Table prepared hashed =>
          match o with
          | none =>
            let b ← votes.Side.checks self
            if b
            then votes.ends_at field 0#usize
            else ok false
          | some row =>
            let i2 ← lift (UScalar.cast .U16 signer)
            let j ← i2 + 1#u16
            let p ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global prepared
            let len ← votes.Prepared.len p j
            let b ← votes.ends_at field len
            if b
            then
              let p1 ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global prepared
              let hh ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global hashed
              let i3 ← 8#usize + len
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) field
                  { start := 8#usize, «end» := i3 }
              votes.Prepared.check_hashed p1 hh row view j s
            else ok false
        | votes.Reads.Unchecked =>
          let b ← votes.Side.checks self
          if b
          then votes.ends_at field 0#usize
          else ok false

/-- [chain_prepared::votes::{chain_prepared::votes::Side}::verify]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Side.verify
  (self : votes.Side) (epoch : Std.U64) (view : Std.U64)
  (certificate : votes.Certificate) :
  Result (Option (Option ((Array Std.U8 32#usize) × bytes.bytes.Bytes)))
  := do
  if epoch != self.epoch
  then ok none
  else
    let o ← votes.Side.row self view
    match self.reads with
    | votes.Reads.Nothing =>
      let b ← votes.Side.checks self
      if b
      then
        let b1 ← votes.Certificate.is_empty certificate
        if b1
        then ok (some none)
        else ok none
      else ok (some none)
    | votes.Reads.Table prepared _ =>
      match o with
      | none =>
        let b ← votes.Side.checks self
        if b
        then
          let b1 ← votes.Certificate.is_empty certificate
          if b1
          then ok (some none)
          else ok none
        else ok (some none)
      | some row =>
        let s ← lift (Array.to_slice certificate.voters)
        let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global prepared
        let s1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global p.setup
        let o1 ← varve.setup.set_of s 0#usize s1.n
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let p1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global prepared
          let s2 := alloc.vec.Vec.deref val
          let s3 ←
            bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref
              certificate.fields
          let o2 ← votes.Prepared.cut p1 s2 s3
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let p2 ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global prepared
            let s4 := alloc.vec.Vec.deref val
            let s5 := alloc.vec.Vec.deref val1
            let o3 ← votes.Prepared.open p2 row view s4 s5
            let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (seed, tail) := val2
              match certificate.seed with
              | none => ok none
              | some named =>
                let b ←
                  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                    named seed
                if b
                then
                  let b1 ←
                    bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq
                      certificate.tail tail
                  if b1
                  then ok (some (some val2))
                  else ok none
                else ok none
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                (Option ((Array Std.U8 32#usize) × bytes.bytes.Bytes)) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (Option ((Array Std.U8 32#usize) × bytes.bytes.Bytes)) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (Option ((Array Std.U8 32#usize) × bytes.bytes.Bytes)) residual
    | votes.Reads.Unchecked =>
      let b ← votes.Side.checks self
      if b
      then
        let b1 ← votes.Certificate.is_empty certificate
        if b1
        then ok (some none)
        else ok none
      else ok (some none)

/-- [chain_prepared::votes::{chain_prepared::votes::Side}::assemble]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Side.assemble
  (self : votes.Side) (votes1 : Slice (Std.U32 × (Option bytes.bytes.Bytes))) :
  Result (core.result.Result (votes.Certificate × Std.U64) votes.Refusal)
  := do
  let r ← votes.by_party self.members votes1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let count ← chain_core.committee.quorum self.members
    let i ←
      alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal val
    if i < count
    then
      let i1 ← lift (UScalar.cast .U32 count)
      let i2 ←
        alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal
          val
      let i3 ← lift (UScalar.cast .U32 i2)
      ok (core.result.Result.Err (votes.Refusal.Few i1 i3))
    else
      let o ←
        alloc.collections.btree.map.BTreeMap.first_key_value
          core.core.clone.CloneGlobal core.cmp.OrdU16 val
      match o with
      | none => ok (core.result.Result.Err votes.Refusal.Failed)
      | some p =>
        let (_, first) := p
        let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref first
        let view ← votes.view_of s
        let o1 ← votes.Side.row self view
        match self.reads with
        | votes.Reads.Nothing =>
          let b ← votes.Side.checks self
          if b
          then
            let c ← votes.Certificate.empty
            ok (core.result.Result.Ok (c, view))
          else ok (core.result.Result.Err votes.Refusal.Failed)
        | votes.Reads.Table prepared _ =>
          match o1 with
          | none =>
            let b ← votes.Side.checks self
            if b
            then
              let c ← votes.Certificate.empty
              ok (core.result.Result.Ok (c, view))
            else ok (core.result.Result.Err votes.Refusal.Failed)
          | some row =>
            let p1 ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global prepared
            let o2 ← votes.Prepared.take p1 val count
            match o2 with
            | none => ok (core.result.Result.Err votes.Refusal.Failed)
            | some p2 =>
              let (voters, fields1) := p2
              let p3 ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global prepared
              let s1 := alloc.vec.Vec.deref voters
              let s2 := alloc.vec.Vec.deref fields1
              let o3 ← votes.Prepared.open p3 row view s1 s2
              match o3 with
              | none => ok (core.result.Result.Err votes.Refusal.Failed)
              | some p4 =>
                let (seed, tail) := p4
                let s3 := alloc.vec.Vec.deref voters
                let voters1 ← varve.setup.set_bytes s3
                let s4 := alloc.vec.Vec.deref fields1
                let v ← votes.joined s4
                let fields2 ←
                  bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from v
                ok (core.result.Result.Ok
                  ({
                     seed := (some seed),
                     tail,
                     voters := voters1,
                     fields := fields2
                   }, view))
        | votes.Reads.Unchecked =>
          let b ← votes.Side.checks self
          if b
          then
            let c ← votes.Certificate.empty
            ok (core.result.Result.Ok (c, view))
          else ok (core.result.Result.Err votes.Refusal.Failed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (votes.Certificate × Std.U64) (core.convert.FromSame votes.Refusal)
      residual

/-- [chain_prepared::votes::{impl core::default::Default for chain_prepared::votes::Record}::default]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Record.Insts.CoreDefaultDefault.default : Result votes.Record := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
      (Std.U64 × Std.U64) ((Array Std.U8 32#usize) × bytes.bytes.Bytes)
  let p ←
    Pair.Insts.CoreDefaultDefault.default core.default.DefaultU64
      core.default.DefaultU64
  let p1 ←
    Pair.Insts.CoreDefaultDefault.default core.default.DefaultU64
      core.default.DefaultU64
  let p2 ←
    Pair.Insts.CoreDefaultDefault.default core.default.DefaultU64
      core.default.DefaultU64
  ok { held := bm, floor := p, tested := p1, built := p2 }

/-- Trait implementation: [chain_prepared::votes::{impl core::default::Default for chain_prepared::votes::Record}]
    Source: 'prepared/src/votes.rs' -/
@[reducible]
def _root_.chain_fields.votes.Record.Insts.CoreDefaultDefault : core.default.Default votes.Record
  := {
  default := votes.Record.Insts.CoreDefaultDefault.default
}

/-- [chain_prepared::votes::{chain_prepared::votes::Record}::yields]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Record.yields (self : votes.Record) : Result Bool := do
  let o ←
    alloc.collections.btree.map.BTreeMap.first_key_value
      core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      core.cmp.OrdU64) self.held
  match o with
  | none => ok false
  | some p =>
    let (first, _) := p
    let i ←
      alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal
        self.held
    if i > votes.KEPT
    then
      Pair.Insts.CoreCmpPartialOrdPair.lt core.cmp.PartialOrdU64
        core.cmp.PartialOrdU64 first self.floor
    else ok false

/-- [chain_prepared::votes::{chain_prepared::votes::Record}::spare]: loop body 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop_body]
def _root_.chain_fields.votes.Record.spare_loop.body
  (p : (Std.U64 × Std.U64)) (p1 : (Std.U64 × Std.U64))
  (p2 : (Std.U64 × Std.U64))
  (iter : alloc.collections.btree.map.Iter (Std.U64 × Std.U64) ((Array Std.U8
  32#usize) × bytes.bytes.Bytes)) :
  Result (ControlFlow (alloc.collections.btree.map.Iter (Std.U64 × Std.U64)
    ((Array Std.U8 32#usize) × bytes.bytes.Bytes)) (Option (Std.U64 ×
    Std.U64)))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done none)
  | some p3 =>
    let («at», _) := p3
    let b ←
      Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqU64
        core.cmp.PartialEqU64 «at» p
    if b
    then
      let b1 ←
        Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqU64
          core.cmp.PartialEqU64 «at» p1
      if b1
      then
        let b2 ←
          Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqU64
            core.cmp.PartialEqU64 «at» p2
        if b2
        then ok (done (some «at»))
        else ok (cont iter1)
      else ok (cont iter1)
    else ok (cont iter1)

/-- [chain_prepared::votes::{chain_prepared::votes::Record}::spare]: loop 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop]
def _root_.chain_fields.votes.Record.spare_loop
  (iter : alloc.collections.btree.map.Iter (Std.U64 × Std.U64) ((Array Std.U8
  32#usize) × bytes.bytes.Bytes)) (p : (Std.U64 × Std.U64))
  (p1 : (Std.U64 × Std.U64)) (p2 : (Std.U64 × Std.U64)) :
  Result (Option (Std.U64 × Std.U64))
  := do
  loop
    (fun iter1 => votes.Record.spare_loop.body p p1 p2 iter1)
    iter

/-- [chain_prepared::votes::{chain_prepared::votes::Record}::spare]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Record.spare
  (self : votes.Record) : Result (Option (Std.U64 × Std.U64)) := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.held
  votes.Record.spare_loop iter self.floor self.tested self.built

/-- [chain_prepared::votes::{chain_prepared::votes::Record}::put]: loop body 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop_body]
def _root_.chain_fields.votes.Record.put_loop.body
  (p : (Std.U64 × Std.U64)) (p1 : (Std.U64 × Std.U64))
  (p2 : (Std.U64 × Std.U64))
  (bm : alloc.collections.btree.map.BTreeMap (Std.U64 × Std.U64) ((Array Std.U8
  32#usize) × bytes.bytes.Bytes) Global) :
  Result (ControlFlow (alloc.collections.btree.map.BTreeMap (Std.U64 × Std.U64)
    ((Array Std.U8 32#usize) × bytes.bytes.Bytes) Global)
    (alloc.collections.btree.map.BTreeMap (Std.U64 × Std.U64) ((Array Std.U8
    32#usize) × bytes.bytes.Bytes) Global))
  := do
  let b ←
    votes.Record.yields { held := bm, floor := p, tested := p1, built := p2 }
  if b
  then
    let (_, bm1) ←
      alloc.collections.btree.map.BTreeMap.pop_first
        core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
        core.cmp.OrdU64) bm
    ok (cont bm1)
  else ok (done bm)

/-- [chain_prepared::votes::{chain_prepared::votes::Record}::put]: loop 0:
    Source: 'prepared/src/votes.rs' -/
@[rust_loop]
def _root_.chain_fields.votes.Record.put_loop
  (bm : alloc.collections.btree.map.BTreeMap (Std.U64 × Std.U64) ((Array Std.U8
  32#usize) × bytes.bytes.Bytes) Global) (p : (Std.U64 × Std.U64))
  (p1 : (Std.U64 × Std.U64)) (p2 : (Std.U64 × Std.U64)) :
  Result (alloc.collections.btree.map.BTreeMap (Std.U64 × Std.U64) ((Array
    Std.U8 32#usize) × bytes.bytes.Bytes) Global)
  := do
  loop
    (fun bm1 => votes.Record.put_loop.body p p1 p2 bm1)
    bm

/-- [chain_prepared::votes::{chain_prepared::votes::Record}::put]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.Record.put
  (self : votes.Record) («at» : (Std.U64 × Std.U64))
  (value : ((Array Std.U8 32#usize) × bytes.bytes.Bytes)) :
  Result votes.Record
  := do
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) self.held «at»
      value
  let bm1 ← votes.Record.put_loop bm self.floor self.tested self.built
  let i ←
    alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal bm1
  let i1 ← votes.MOST
  if i > i1
  then
    let o ← votes.Record.spare { self with held := bm1 }
    match o with
    | none => ok { self with held := bm1 }
    | some spare =>
      let (_, bm2) ←
        alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
          (core.borrow.Borrow.Blanket (Std.U64 × Std.U64))
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64)
          (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) bm1 spare
      ok { self with held := bm2 }
  else ok { self with held := bm1 }

/-- [chain_prepared::votes::drawn]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.drawn
  (seed : Array Std.U8 32#usize) (n : Std.U32) : Result Std.U32 := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) seed
      { «end» := 16#usize }
  let i ← votes.number s
  let i1 ← lift (core.convert.num.FromU128U32.from n)
  let i2 ← i % i1
  ok (UScalar.cast .U32 i2)

/-- [chain_prepared::votes::elect]:
    Source: 'prepared/src/votes.rs' -/
def _root_.chain_fields.votes.elect
  (epoch : Std.U64) (view : Std.U64) (seed : Option (Array Std.U8 32#usize))
  (n : Std.U32) :
  Result Std.U32
  := do
  match seed with
  | none =>
    let i ← lift (core.num.U64.wrapping_add epoch view)
    let i1 ← lift (core.convert.num.FromU64U32.from n)
    let i2 ← i % i1
    ok (UScalar.cast .U32 i2)
  | some seed1 => votes.drawn seed1 n

end chain_fields
