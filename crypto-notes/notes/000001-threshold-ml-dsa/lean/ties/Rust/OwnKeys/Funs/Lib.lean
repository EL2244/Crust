-- Written by code/translate.sh from the crate own-key-timelock. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OwnKeys.Types
import Rust.OwnKeys.Ext
import Rust.OwnKeys.Funs.Field
import Rust.OwnKeys.Funs.Table
import Rust.OwnKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace own_key_timelock

variable [X : Ext]

/-- [own_key_timelock::SLOT_BYTES]
    Source: 'own-key-timelock/src/lib.rs' -/
@[global_simps, irreducible]
def SLOT_BYTES : Result Std.Usize := do
  let i ← table.KEM_BYTES + field.VALUE_BYTES
  i + 32#usize

/-- [own_key_timelock::TAIL_BYTES]
    Source: 'own-key-timelock/src/lib.rs' -/
@[global_simps, irreducible]
def TAIL_BYTES : Result Std.Usize := 32#usize + 64#usize

/-- [own_key_timelock::{impl core::clone::Clone for own_key_timelock::Reading}::clone]:
    Source: 'own-key-timelock/src/lib.rs' -/
def _root_.own_key_timelock.Reading.Insts.CoreCloneClone.clone (self : Reading) : Result Reading := do
  ok self

/-- Trait implementation: [own_key_timelock::{impl core::clone::Clone for own_key_timelock::Reading}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Reading.Insts.CoreCloneClone : core.clone.Clone Reading := {
  clone := Reading.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [own_key_timelock::{impl core::marker::Copy for own_key_timelock::Reading}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Reading.Insts.CoreMarkerCopy : core.marker.Copy Reading := {
  cloneInst := Reading.Insts.CoreCloneClone
}

/-- [own_key_timelock::{impl core::fmt::Debug for own_key_timelock::Reading}::fmt]:
    Source: 'own-key-timelock/src/lib.rs' -/
def _root_.own_key_timelock.Reading.Insts.CoreFmtDebug.fmt
  (self : Reading) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | Reading.Plain => core.fmt.Formatter.write_str f (Rust.toStr "Plain")
  | Reading.Deciding => core.fmt.Formatter.write_str f (Rust.toStr "Deciding")

/-- Trait implementation: [own_key_timelock::{impl core::fmt::Debug for own_key_timelock::Reading}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Reading.Insts.CoreFmtDebug : core.fmt.Debug Reading := {
  fmt := Reading.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [own_key_timelock::{impl core::marker::StructuralPartialEq for own_key_timelock::Reading}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Reading.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq Reading := {
}

/-- [own_key_timelock::{impl core::cmp::PartialEq<own_key_timelock::Reading> for own_key_timelock::Reading}::eq]:
    Source: 'own-key-timelock/src/lib.rs' -/
def _root_.own_key_timelock.Reading.Insts.CoreCmpPartialEqReading.eq
  (self : Reading) (other : Reading) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [own_key_timelock::{impl core::cmp::PartialEq<own_key_timelock::Reading> for own_key_timelock::Reading}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Reading.Insts.CoreCmpPartialEqReading : core.cmp.PartialEq Reading Reading
  := {
  eq := Reading.Insts.CoreCmpPartialEqReading.eq
}

/-- [own_key_timelock::{impl core::cmp::Eq for own_key_timelock::Reading}::assert_fields_are_eq]:
    Source: 'own-key-timelock/src/lib.rs' -/
def _root_.own_key_timelock.Reading.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Reading) : Result Unit := do
  ok ()

/-- Trait implementation: [own_key_timelock::{impl core::cmp::Eq for own_key_timelock::Reading}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Reading.Insts.CoreCmpEq : core.cmp.Eq Reading := {
  partialEqInst := Reading.Insts.CoreCmpPartialEqReading
  assert_fields_are_eq := Reading.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [own_key_timelock::{impl core::clone::Clone for own_key_timelock::Verdict}::clone]:
    Source: 'own-key-timelock/src/lib.rs' -/
def _root_.own_key_timelock.Verdict.Insts.CoreCloneClone.clone (self : Verdict) : Result Verdict := do
  ok self

/-- Trait implementation: [own_key_timelock::{impl core::clone::Clone for own_key_timelock::Verdict}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Verdict.Insts.CoreCloneClone : core.clone.Clone Verdict := {
  clone := Verdict.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [own_key_timelock::{impl core::marker::Copy for own_key_timelock::Verdict}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Verdict.Insts.CoreMarkerCopy : core.marker.Copy Verdict := {
  cloneInst := Verdict.Insts.CoreCloneClone
}

/-- [own_key_timelock::{impl core::fmt::Debug for own_key_timelock::Verdict}::fmt]:
    Source: 'own-key-timelock/src/lib.rs' -/
def _root_.own_key_timelock.Verdict.Insts.CoreFmtDebug.fmt
  (self : Verdict) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | Verdict.Accept __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared (Array.Insts.CoreFmtDebug 32#usize
        core.fmt.DebugU8)) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Accept") __self_01
  | Verdict.Refuse => core.fmt.Formatter.write_str f (Rust.toStr "Refuse")
  | Verdict.Wait => core.fmt.Formatter.write_str f (Rust.toStr "Wait")

/-- Trait implementation: [own_key_timelock::{impl core::fmt::Debug for own_key_timelock::Verdict}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Verdict.Insts.CoreFmtDebug : core.fmt.Debug Verdict := {
  fmt := Verdict.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [own_key_timelock::{impl core::marker::StructuralPartialEq for own_key_timelock::Verdict}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Verdict.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq Verdict := {
}

/-- [own_key_timelock::{impl core::cmp::PartialEq<own_key_timelock::Verdict> for own_key_timelock::Verdict}::eq]:
    Source: 'own-key-timelock/src/lib.rs' -/
def _root_.own_key_timelock.Verdict.Insts.CoreCmpPartialEqVerdict.eq
  (self : Verdict) (other : Verdict) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | Verdict.Accept __self_0 =>
      match other with
      | Verdict.Accept __arg1_0 =>
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | Verdict.Refuse => ok true
      | Verdict.Wait => ok true
    | Verdict.Refuse => ok true
    | Verdict.Wait => ok true
  else ok false

/-- Trait implementation: [own_key_timelock::{impl core::cmp::PartialEq<own_key_timelock::Verdict> for own_key_timelock::Verdict}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Verdict.Insts.CoreCmpPartialEqVerdict : core.cmp.PartialEq Verdict Verdict
  := {
  eq := Verdict.Insts.CoreCmpPartialEqVerdict.eq
}

/-- [own_key_timelock::{impl core::cmp::Eq for own_key_timelock::Verdict}::assert_fields_are_eq]:
    Source: 'own-key-timelock/src/lib.rs' -/
def _root_.own_key_timelock.Verdict.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Verdict) : Result Unit := do
  ok ()

/-- Trait implementation: [own_key_timelock::{impl core::cmp::Eq for own_key_timelock::Verdict}]
    Source: 'own-key-timelock/src/lib.rs' -/
@[reducible]
def _root_.own_key_timelock.Verdict.Insts.CoreCmpEq : core.cmp.Eq Verdict := {
  partialEqInst := Verdict.Insts.CoreCmpPartialEqVerdict
  assert_fields_are_eq := Verdict.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [own_key_timelock::point]:
    Source: 'own-key-timelock/src/lib.rs' -/
def point (j : Std.Usize) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U16 j)
  i + 1#u16

/-- [own_key_timelock::xor]: loop body 0:
    Source: 'own-key-timelock/src/lib.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.xor_loop.body
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let a1 ← Array.update out i i3
    ok (cont (iter1, a1))

/-- [own_key_timelock::xor]: loop 0:
    Source: 'own-key-timelock/src/lib.rs' -/
@[rust_loop]
def xor_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (b : Array Std.U8 32#usize) (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => xor_loop.body a b iter1 out1)
    (iter, out)

/-- [own_key_timelock::xor]:
    Source: 'own-key-timelock/src/lib.rs' -/
def xor
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  xor_loop { start := 0#usize, «end» := 32#usize } a b out

/-- [own_key_timelock::push_slot]:
    Source: 'own-key-timelock/src/lib.rs' -/
def push_slot
  (out : alloc.vec.Vec Std.U8) (tb : table.Table) (label : Slice Std.U8)
  (head : Head) (j : Std.Usize) (e : table.Entry)
  (coins : Array Std.U8 32#usize) (share : Array Std.U16 21#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (c, key) ← ext.encaps e.key coins
  let i ← lift (UScalar.cast .U64 j)
  let (pad, tag) ← hash.wrap tb.d label head.w head.v i c key
  let s ← lift (Array.to_slice c)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a ← field.add_scaled share 1#u16 pad
  let a1 ← field.encode a
  let s1 ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 ← lift (Array.to_slice tag)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) key
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes) pad
  ok out3

/-- [own_key_timelock::seal_with]: loop body 0:
    Source: 'own-key-timelock/src/lib.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.seal_with_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 32#usize)
  (v : alloc.vec.Vec (Option table.Entry)) (i : Std.Usize) (i1 : Std.Usize)
  (a2 : Array Std.U8 64#usize) (label : Slice Std.U8)
  (sigma : Array Std.U16 21#usize)
  (a3 : alloc.vec.Vec (Array Std.U16 21#usize))
  (coins : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let entry ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        table.Entry)) v j
    match entry with
    | none => ok (cont (iter1, out))
    | some e =>
      let s := alloc.vec.Vec.deref a3
      let i2 ← point j
      let share ← field.poly i1 sigma s i2
      let a5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) coins j
      let out1 ←
        push_slot out
          { cx := a, salt := a1, entry := v, slots := i, t := i1, d := a2 }
          label { w := a4, v := v1 } j e a5 share
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U16.Insts.ZeroizeDefaultIsZeroes) share
      ok (cont (iter1, out1))

/-- [own_key_timelock::seal_with]: loop 0:
    Source: 'own-key-timelock/src/lib.rs' -/
@[rust_loop]
def seal_with_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 32#usize) (v : alloc.vec.Vec (Option table.Entry))
  (i : Std.Usize) (i1 : Std.Usize) (a2 : Array Std.U8 64#usize)
  (label : Slice Std.U8) (sigma : Array Std.U16 21#usize)
  (a3 : alloc.vec.Vec (Array Std.U16 21#usize))
  (coins : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => seal_with_loop.body a a1 v i i1 a2 label sigma a3
      coins v1 a4 iter1 out1)
    (iter, out)

/-- [own_key_timelock::seal_with]:
    Source: 'own-key-timelock/src/lib.rs' -/
def seal_with
  (tb : table.Table) (label : Slice Std.U8) (sigma : Array Std.U16 21#usize)
  (message : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let n := alloc.vec.Vec.len tb.entry
  let (a, coins) ← hash.expand tb.cx sigma n
  let (p, v) ← hash.mask tb.d label sigma
  let a1 ← xor message p
  let i ← SLOT_BYTES
  let i1 ← tb.slots * i
  let i2 ← TAIL_BYTES
  let i3 ← i1 + i2
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let out1 ←
    seal_with_loop { start := 0#usize, «end» := n } tb.cx tb.salt tb.entry
      tb.slots tb.t tb.d label sigma a coins v a1 out
  let s ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let s1 ← lift (Array.to_slice v)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      21#usize (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) a
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) coins
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) p
  ok out3

/-- [own_key_timelock::seal_fresh]:
    Source: 'own-key-timelock/src/lib.rs' -/
def seal_fresh
  (tb : table.Table) (label : Slice Std.U8) (message : Array Std.U8 32#usize)
  (fresh : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let sigma ← hash.secret tb.d label message fresh
  let out ← seal_with tb label sigma message
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes) sigma
  let s := alloc.vec.Vec.deref out
  ct.open_slice core.marker.CopyU8 s
  ok out

/-- [own_key_timelock::seal]:
    Source: 'own-key-timelock/src/lib.rs' -/
def «seal»
  (tb : table.Table) (label : Slice Std.U8) (message : Array Std.U8 32#usize)
  (fresh : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  seal_fresh tb label message fresh

/-- [own_key_timelock::take]:
    Source: 'own-key-timelock/src/lib.rs' -/
def take
  (N : Std.Usize) (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 N)
  := do
  let out := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + N
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [own_key_timelock::slot_at]:
    Source: 'own-key-timelock/src/lib.rs' -/
def slot_at
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result (Option Slot) := do
  let i ← «at» + table.KEM_BYTES
  let a ← take 32#usize bytes i
  let o ← field.decode a
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a1 ← take 1568#usize bytes «at»
    let i1 ← «at» + table.KEM_BYTES
    let i2 ← i1 + field.VALUE_BYTES
    let a2 ← take 32#usize bytes i2
    ok (some { c := a1, e := val, h := a2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Slot residual

/-- [own_key_timelock::parse]: loop body 0:
    Source: 'own-key-timelock/src/lib.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.parse_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Slot))
    (alloc.vec.Vec Slot))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let i1 ← SLOT_BYTES
    let i2 ← i * i1
    let o1 ← slot_at bytes i2
    match o1 with
    | none => ok (cont (iter1, slots))
    | some s =>
      let slots1 ← alloc.vec.Vec.push slots s
      ok (cont (iter1, slots1))

/-- [own_key_timelock::parse]: loop 0:
    Source: 'own-key-timelock/src/lib.rs' -/
@[rust_loop]
def parse_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (slots : alloc.vec.Vec Slot) :
  Result (alloc.vec.Vec Slot)
  := do
  loop
    (fun (iter1, slots1) => parse_loop.body bytes iter1 slots1)
    (iter, slots)

/-- [own_key_timelock::parse]:
    Source: 'own-key-timelock/src/lib.rs' -/
def parse
  (tb : table.Table) (bytes : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec Slot) × Head))
  := do
  let i ← SLOT_BYTES
  let «end» ← tb.slots * i
  let i1 := Slice.len bytes
  let i2 ← TAIL_BYTES
  let i3 ← «end» + i2
  if i1 != i3
  then ok none
  else
    let slots := alloc.vec.Vec.with_capacity Slot tb.slots
    let slots1 ← parse_loop { start := 0#usize, «end» := tb.slots } bytes slots
    let i4 := alloc.vec.Vec.len slots1
    if i4 != tb.slots
    then ok none
    else
      let a ← take 32#usize bytes «end»
      let i5 ← «end» + 32#usize
      let a1 ← take 64#usize bytes i5
      ok (some (slots1, { w := a, v := a1 }))

/-- [own_key_timelock::key_from]:
    Source: 'own-key-timelock/src/lib.rs' -/
def key_from
  (tb : table.Table) (given : Slice (Option (Array Std.U8 32#usize)))
  (j : Std.Usize) (s : Slot) :
  Result (Option (Array Std.U8 32#usize))
  := do
  let i := Slice.len given
  if j >= i
  then ok none
  else
    let o ← Slice.index_usize given j
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o1 ← table.Table.passes tb j val
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← ext.decaps val1 s.c
        ok (some a)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (Array Std.U8 32#usize) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Array Std.U8 32#usize) residual

/-- [own_key_timelock::share_from]:
    Source: 'own-key-timelock/src/lib.rs' -/
def share_from
  (tb : table.Table) (label : Slice Std.U8) (head : Head) (j : Std.Usize)
  (s : Slot) (key : Array Std.U8 32#usize) :
  Result (Option (Array Std.U16 21#usize))
  := do
  let i ← lift (UScalar.cast .U64 j)
  let (pad, tag) ← hash.wrap tb.d label head.w head.v i s.c key
  let s1 ← lift (Array.to_slice tag)
  let s2 ← lift (Array.to_slice s.h)
  let b ← table.same s1 s2
  if b
  then
    let i1 ← lift (UScalar.cast .U16 field.P)
    let i2 ← i1 - 1#u16
    let a ← field.add_scaled s.e i2 pad
    ok (some a)
  else ok none

/-- [own_key_timelock::look]:
    Source: 'own-key-timelock/src/lib.rs' -/
def look
  (found : Found) (tb : table.Table) (label : Slice Std.U8) (head : Head)
  (given : Slice (Option (Array Std.U8 32#usize))) (j : Std.Usize) (s : Slot) :
  Result Found
  := do
  let o ← key_from tb given j s
  match o with
  | none => ok found
  | some key =>
    let o1 ← share_from tb label head j s key
    match o1 with
    | none => let i ← found.failed + 1#usize
              ok { found with failed := i }
    | some y =>
      let i ← point j
      let v ← alloc.vec.Vec.push found.x i
      let v1 ← alloc.vec.Vec.push found.y y
      ok { found with x := v, y := v1 }

/-- [own_key_timelock::find]: loop body 0:
    Source: 'own-key-timelock/src/lib.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.find_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 32#usize)
  (v : alloc.vec.Vec (Option table.Entry)) (i : Std.Usize) (i1 : Std.Usize)
  (a2 : Array Std.U8 64#usize) (label : Slice Std.U8) (head : Head)
  (given : Slice (Option (Array Std.U8 32#usize))) (slots : Slice Slot)
  (iter : core.ops.range.Range Std.Usize) (found : Found) (i2 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Found × Std.Usize)
    Found)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        table.Entry)) v j
    let b := core.option.Option.is_some o1
    if b
    then
      let s ← Slice.index_usize slots i2
      let found1 ←
        look found
          { cx := a, salt := a1, entry := v, slots := i, t := i1, d := a2 }
          label head given j s
      let i3 ← i2 + 1#usize
      ok (cont (iter1, found1, i3))
    else ok (cont (iter1, found, i2))

/-- [own_key_timelock::find]: loop 0:
    Source: 'own-key-timelock/src/lib.rs' -/
@[rust_loop]
def find_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 32#usize) (v : alloc.vec.Vec (Option table.Entry))
  (i : Std.Usize) (i1 : Std.Usize) (a2 : Array Std.U8 64#usize)
  (label : Slice Std.U8) (head : Head)
  (given : Slice (Option (Array Std.U8 32#usize))) (slots : Slice Slot)
  (found : Found) (i2 : Std.Usize) :
  Result Found
  := do
  loop
    (fun (iter1, found1, i3) => find_loop.body a a1 v i i1 a2 label head given
      slots iter1 found1 i3)
    (iter, found, i2)

/-- [own_key_timelock::find]:
    Source: 'own-key-timelock/src/lib.rs' -/
def find
  (tb : table.Table) (label : Slice Std.U8) (head : Head)
  (given : Slice (Option (Array Std.U8 32#usize))) (slots : Slice Slot) :
  Result Found
  := do
  let i := alloc.vec.Vec.len tb.entry
  find_loop { start := 0#usize, «end» := i } tb.cx tb.salt tb.entry tb.slots
    tb.t tb.d label head given slots
    {
      x := (alloc.vec.Vec.new Std.U16),
      y := (alloc.vec.Vec.new (Array Std.U16 21#usize)),
      failed := 0#usize
    } 0#usize

/-- [own_key_timelock::open]:
    Source: 'own-key-timelock/src/lib.rs' -/
def «open»
  (tb : table.Table) (label : Slice Std.U8)
  (given : Slice (Option (Array Std.U8 32#usize))) (bytes : Slice Std.U8)
  (reading : Reading) :
  Result Verdict
  := do
  let o ← parse tb bytes
  match o with
  | none => ok Verdict.Refuse
  | some parts =>
    let (slots, head) := parts
    let s := alloc.vec.Vec.deref slots
    let found ← find tb label head given s
    let i := alloc.vec.Vec.len found.x
    if i >= tb.t
    then
      let s1 := alloc.vec.Vec.deref found.x
      let s2 := alloc.vec.Vec.deref found.y
      let sigma ← field.at_zero tb.t s1 s2
      let (a, _) ← hash.mask tb.d label sigma
      let message ← xor head.w a
      let v ← seal_with tb label sigma message
      let s3 := alloc.vec.Vec.deref v
      let b ← table.same s3 bytes
      if b
      then ok (Verdict.Accept message)
      else ok Verdict.Refuse
    else
      let i1 ← found.failed + tb.t
      if tb.slots < i1
      then ok Verdict.Refuse
      else
        let b ←
          Reading.Insts.CoreCmpPartialEqReading.eq reading Reading.Deciding
        if b
        then
          if found.failed > 0#usize
          then ok Verdict.Refuse
          else ok Verdict.Wait
        else ok Verdict.Wait

end own_key_timelock
