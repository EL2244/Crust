-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.AllocSrcVecMod
import Rust.MoulinMajority.Funs.CoreSrcTuple
import Rust.MoulinMajority.Funs.Decode
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::select::{impl core::default::Default for moulin_majority::select::Findings}::default]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Findings.Insts.CoreDefaultDefault.default
  : Result select.Findings := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.U8 × Std.U8)
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  let o ← core.option.Option.Insts.CoreDefaultDefault.default decode.Misfit
  ok { cheaters := v, disputes := v1, silent := v2, misfit := o }

/-- [moulin_majority::select::ATTEMPTS_AFTER_A_FAILURE]
    Source: 'moulin/majority/src/select.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.select.ATTEMPTS_AFTER_A_FAILURE : Std.Usize := 4#usize

/-- [moulin_majority::select::COVER_WORK]
    Source: 'moulin/majority/src/select.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.select.COVER_WORK : Result Std.Usize := 1#usize <<< 22#i32

/-- [moulin_majority::select::{impl core::clone::Clone for moulin_majority::select::Findings}::clone]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Findings.Insts.CoreCloneClone.clone
  (self : select.Findings) : Result select.Findings := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.cheaters
  let v1 ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.U8 × Std.U8)) self.disputes
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.silent
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      decode.Misfit.Insts.CoreCloneClone self.misfit
  ok { cheaters := v, disputes := v1, silent := v2, misfit := o }

/-- Trait implementation: [moulin_majority::select::{impl core::clone::Clone for moulin_majority::select::Findings}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Findings.Insts.CoreCloneClone : core.clone.Clone select.Findings
  := {
  clone := select.Findings.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::select::{impl core::default::Default for moulin_majority::select::Findings}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Findings.Insts.CoreDefaultDefault : core.default.Default
  select.Findings := {
  default := select.Findings.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority::select::{impl core::clone::Clone for moulin_majority::select::Pick}::clone]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Pick.Insts.CoreCloneClone.clone
  (self : select.Pick) : Result select.Pick := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.parties
  let i ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let b ← lift (core.clone.impls.CloneBool.clone self.wide)
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.allowed
  ok { parties := v, attempts := i, wide := b, allowed := v1 }

/-- Trait implementation: [moulin_majority::select::{impl core::clone::Clone for moulin_majority::select::Pick}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Pick.Insts.CoreCloneClone : core.clone.Clone select.Pick := {
  clone := select.Pick.Insts.CoreCloneClone.clone
}

/-- [moulin_majority::select::{impl core::fmt::Debug for moulin_majority::select::Pick}::fmt]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Pick.Insts.CoreFmtDebug.fmt
  (self : select.Pick) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU8) self.parties
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.attempts
  let dyn2 := Dyn.mk _ core.fmt.DebugBool self.wide
  let dyn3 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
      self.allowed
  core.fmt.Formatter.debug_struct_field4_finish f (Rust.toStr "Pick") (Rust.toStr
    "parties") dyn (Rust.toStr "attempts") dyn1 (Rust.toStr "wide") dyn2 (Rust.toStr
    "allowed") dyn3

/-- Trait implementation: [moulin_majority::select::{impl core::fmt::Debug for moulin_majority::select::Pick}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Pick.Insts.CoreFmtDebug : core.fmt.Debug select.Pick := {
  fmt := select.Pick.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [moulin_majority::select::{impl core::marker::StructuralPartialEq for moulin_majority::select::Pick}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Pick.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq select.Pick := {
}

/-- [moulin_majority::select::{impl core::cmp::PartialEq<moulin_majority::select::Pick> for moulin_majority::select::Pick}::eq]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Pick.Insts.CoreCmpPartialEqPick.eq
  (self : select.Pick) (other : select.Pick) : Result Bool := do
  if self.wide = other.wide
  then
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.parties
        other.parties
    if b
    then
      if self.attempts = other.attempts
      then
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.allowed
          other.allowed
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [moulin_majority::select::{impl core::cmp::PartialEq<moulin_majority::select::Pick> for moulin_majority::select::Pick}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
impl_def select.Pick.Insts.CoreCmpPartialEqPick : core.cmp.PartialEq
  select.Pick select.Pick := {
  eq := select.Pick.Insts.CoreCmpPartialEqPick.eq
  ne := core.cmp.PartialEq.ne.trait_default
    select.Pick.Insts.CoreCmpPartialEqPick
}

/-- [moulin_majority::select::{impl core::cmp::Eq for moulin_majority::select::Pick}::assert_fields_are_eq]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Pick.Insts.CoreCmpEq.assert_fields_are_eq
  (self : select.Pick) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority::select::{impl core::cmp::Eq for moulin_majority::select::Pick}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Pick.Insts.CoreCmpEq : core.cmp.Eq select.Pick := {
  partialEqInst := select.Pick.Insts.CoreCmpPartialEqPick
  assert_fields_are_eq := select.Pick.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority::select::{impl core::clone::Clone for moulin_majority::select::Selector}::clone]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.Insts.CoreCloneClone.clone
  (self : select.Selector) : Result select.Selector := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.n)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.t)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.f)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let b ← lift (core.clone.impls.CloneBool.clone self.failed)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.named
  let v1 ← alloc.vec.CloneVec.clone (BuiltinClone (Std.U8 × Std.U8)) self.pairs
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.queue
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.suspects
  let v4 ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.U8 × Std.U8)) self.matched
  let b1 ← lift (core.clone.impls.CloneBool.clone self.wide)
  let b2 ← lift (core.clone.impls.CloneBool.clone self.stuck)
  let b3 ← lift (core.clone.impls.CloneBool.clone self.bounded)
  let i4 ← lift (core.clone.impls.CloneUsize.clone self.work)
  ok
    {
      n := i,
      t := i1,
      f := i2,
      attempts := i3,
      failed := b,
      named := v,
      pairs := v1,
      queue := v2,
      suspects := v3,
      matched := v4,
      wide := b1,
      stuck := b2,
      bounded := b3,
      work := i4
    }

/-- Trait implementation: [moulin_majority::select::{impl core::clone::Clone for moulin_majority::select::Selector}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Selector.Insts.CoreCloneClone : core.clone.Clone select.Selector
  := {
  clone := select.Selector.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::select::{impl core::marker::StructuralPartialEq for moulin_majority::select::Selector}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Selector.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq select.Selector := {
}

/-- [moulin_majority::select::{impl core::cmp::PartialEq<moulin_majority::select::Selector> for moulin_majority::select::Selector}::eq]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.Insts.CoreCmpPartialEqSelector.eq
  (self : select.Selector) (other : select.Selector) : Result Bool := do
  if self.failed = other.failed
  then
    if self.wide = other.wide
    then
      if self.stuck = other.stuck
      then
        if self.bounded = other.bounded
        then
          if self.n = other.n
          then
            if self.t = other.t
            then
              if self.f = other.f
              then
                if self.attempts = other.attempts
                then
                  let b ←
                    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8
                      self.named other.named
                  if b
                  then
                    let b1 ←
                      alloc.vec.partial_eq.PartialEqVec.eq
                        (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqU8
                        core.cmp.PartialEqU8) self.pairs other.pairs
                    if b1
                    then
                      let b2 ←
                        alloc.vec.partial_eq.PartialEqVec.eq
                          core.cmp.PartialEqU8 self.queue other.queue
                      if b2
                      then
                        let b3 ←
                          alloc.vec.partial_eq.PartialEqVec.eq
                            core.cmp.PartialEqU8 self.suspects other.suspects
                        if b3
                        then
                          let b4 ←
                            alloc.vec.partial_eq.PartialEqVec.eq
                              (Pair.Insts.CoreCmpPartialEqPair
                              core.cmp.PartialEqU8 core.cmp.PartialEqU8)
                              self.matched other.matched
                          if b4
                          then ok (self.work = other.work)
                          else ok false
                        else ok false
                      else ok false
                    else ok false
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [moulin_majority::select::{impl core::cmp::PartialEq<moulin_majority::select::Selector> for moulin_majority::select::Selector}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
impl_def select.Selector.Insts.CoreCmpPartialEqSelector : core.cmp.PartialEq
  select.Selector select.Selector := {
  eq := select.Selector.Insts.CoreCmpPartialEqSelector.eq
  ne := core.cmp.PartialEq.ne.trait_default
    select.Selector.Insts.CoreCmpPartialEqSelector
}

/-- [moulin_majority::select::{impl core::cmp::Eq for moulin_majority::select::Selector}::assert_fields_are_eq]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.Insts.CoreCmpEq.assert_fields_are_eq
  (self : select.Selector) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority::select::{impl core::cmp::Eq for moulin_majority::select::Selector}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Selector.Insts.CoreCmpEq : core.cmp.Eq select.Selector := {
  partialEqInst := select.Selector.Insts.CoreCmpPartialEqSelector
  assert_fields_are_eq := select.Selector.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority::select::{moulin_majority::select::Selector}::with]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.with
  (n : Std.Usize) (t : Std.Usize) (f : Std.Usize) (attempts : Std.Usize) :
  Result select.Selector
  := do
  massert (1#usize <= t)
  massert (t <= n)
  massert (n <= 128#usize)
  let i ← select.COVER_WORK
  ok
    {
      n,
      t,
      f,
      attempts,
      failed := false,
      named := (alloc.vec.Vec.new Std.U8),
      pairs := (alloc.vec.Vec.new (Std.U8 × Std.U8)),
      queue := (alloc.vec.Vec.new Std.U8),
      suspects := (alloc.vec.Vec.new Std.U8),
      matched := (alloc.vec.Vec.new (Std.U8 × Std.U8)),
      wide := false,
      stuck := false,
      bounded := false,
      work := i
    }

/-- [moulin_majority::select::{moulin_majority::select::Selector}::new]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.new
  (n : Std.Usize) (t : Std.Usize) (attempts : Std.Usize) :
  Result select.Selector
  := do
  let i ← lift (core.num.Usize.saturating_sub t 1#usize)
  let i1 ← i / 2#usize
  select.Selector.with n t i1 attempts

/-- [moulin_majority::select::first]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.first (b : Std.U128) : Result Std.U8 := do
  if b = 0#u128
  then ok 0#u8
  else
    let i ← core.num.U128.trailing_zeros b
    let i1 ← lift (UScalar.cast .U8 i)
    i1 + 1#u8

/-- [moulin_majority::select::bit]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.bit (s : Std.U8) : Result Std.U128 := do
  let i ← s - 1#u8
  1#u128 <<< i

/-- [moulin_majority::select::parties]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.parties_loop.body
  (left : Std.U128) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow (Std.U128 × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec
    Std.U8))
  := do
  if left != 0#u128
  then
    let s ← select.first left
    let i ← select.bit s
    let i1 ← lift (~~~ i)
    let left1 ← lift (left &&& i1)
    let all1 ← alloc.vec.Vec.push all s
    ok (cont (left1, all1))
  else ok (done all)

/-- [moulin_majority::select::parties]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.parties_loop
  (left : Std.U128) (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (left1, all1) => select.parties_loop.body left1 all1)
    (left, all)

/-- [moulin_majority::select::parties]:
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.parties (b : Std.U128) : Result (alloc.vec.Vec Std.U8) := do
  select.parties_loop b (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority::select::set]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.set_loop.body
  (parties : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (b : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some k =>
    let i ← Slice.index_usize parties k
    let i1 ← select.bit i
    let b1 ← lift (b ||| i1)
    ok (cont (iter1, b1))

/-- [moulin_majority::select::set]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.set_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (b : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, b1) => select.set_loop.body parties iter1 b1)
    (iter, b)

/-- [moulin_majority::select::set]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.set (parties : Slice Std.U8) : Result Std.U128 := do
  let i := Slice.len parties
  select.set_loop { start := 0#usize, «end» := i } parties 0#u128

/-- [moulin_majority::select::{moulin_majority::select::Selector}::widen]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.widen
  (self : select.Selector) (pick : select.Pick) :
  Result ((alloc.vec.Vec Std.U8) × Std.Usize × Std.Usize)
  := do
  let w := alloc.vec.Vec.len pick.parties
  let i := alloc.vec.Vec.len pick.allowed
  let i1 ← i + 1#usize
  let i2 ← 2#usize * self.f
  let most ←
    if i1 < i2
    then ok 0#usize
    else
      do
      let i3 := alloc.vec.Vec.len pick.allowed
      let i4 ← i3 + 1#usize
      let i5 ← 2#usize * self.f
      let i6 ← i4 - i5
      i6 / 2#usize
  if self.f < 3#usize
  then
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 pick.parties
    ok (v, 0#usize, 0#usize)
  else
    if most < 2#usize
    then
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 pick.parties
      ok (v, 0#usize, 0#usize)
    else
      let i3 ← core.num.Usize.div_ceil 256#usize most
      let k ← core.num.Usize.div_ceil 256#usize i3
      let i4 ← self.f + k
      let i5 ← 2#usize * i4
      let i6 ← i5 - 1#usize
      let i7 ←
        if w > i6
        then ok w
        else do
             let i8 ← self.f + k
             let i9 ← 2#usize * i8
             i9 - 1#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) pick.allowed { «end» := i7 }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      ok (v, k, w)

/-- [moulin_majority::select::is_party]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.is_party (n : Std.Usize) (s : Std.U8) : Result Bool := do
  if 1#u8 <= s
  then let i ← lift (UScalar.cast .Usize s)
       ok (i <= n)
  else ok false

/-- [moulin_majority::select::{moulin_majority::select::Selector}::silence]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.Selector.silence_loop.body
  (i : Std.Usize) (silent : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (queue : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done queue)
  | some k =>
    let i1 ← Slice.index_usize silent k
    let b ← select.is_party i i1
    if b
    then
      let i2 ← Slice.index_usize silent k
      let queue1 ← alloc.vec.Vec.push queue i2
      ok (cont (iter1, queue1))
    else ok (cont (iter1, queue))

/-- [moulin_majority::select::{moulin_majority::select::Selector}::silence]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.Selector.silence_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (silent : Slice Std.U8) (queue : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, queue1) => select.Selector.silence_loop.body i silent iter1
      queue1)
    (iter, queue)

/-- [moulin_majority::select::{moulin_majority::select::Selector}::silence]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.silence
  (self : select.Selector) (silent : Slice Std.U8) :
  Result select.Selector
  := do
  let s := alloc.vec.Vec.deref self.queue
  let queue ← decode.unlisted s silent
  let i := Slice.len silent
  let queue1 ←
    select.Selector.silence_loop { start := 0#usize, «end» := i } self.n silent
      queue
  ok { self with queue := queue1 }

/-- [moulin_majority::select::meeting]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.meeting_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (s : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (many : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done many)
  | some k =>
    let (i, _) ← Slice.index_usize pairs1 k
    if i = s
    then let many1 ← many + 1#usize
         ok (cont (iter1, many1))
    else
      let (_, i1) ← Slice.index_usize pairs1 k
      if i1 = s
      then let many1 ← many + 1#usize
           ok (cont (iter1, many1))
      else ok (cont (iter1, many))

/-- [moulin_majority::select::meeting]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.meeting_loop
  (iter : core.ops.range.Range Std.Usize) (pairs1 : Slice (Std.U8 × Std.U8))
  (s : Std.U8) (many : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, many1) => select.meeting_loop.body pairs1 s iter1 many1)
    (iter, many)

/-- [moulin_majority::select::meeting]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.meeting
  (pairs1 : Slice (Std.U8 × Std.U8)) (s : Std.U8) : Result Std.Usize := do
  let i := Slice.len pairs1
  select.meeting_loop { start := 0#usize, «end» := i } pairs1 s 0#usize

/-- [moulin_majority::select::{moulin_majority::select::Selector}::name]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.Selector.name_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (Std.U8 × Std.U8)) (names : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i1 =>
    let s ← lift (UScalar.cast .U8 i1)
    let b ← decode.lists names s
    if b
    then
      let s1 := alloc.vec.Vec.deref v1
      let b1 ← decode.lists s1 s
      if b1
      then ok (cont (iter1, v1))
      else let v2 ← alloc.vec.Vec.push v1 s
           ok (cont (iter1, v2))
    else
      let s1 := alloc.vec.Vec.deref v
      let i2 ← select.meeting s1 s
      if i2 > i
      then
        let s2 := alloc.vec.Vec.deref v1
        let b1 ← decode.lists s2 s
        if b1
        then ok (cont (iter1, v1))
        else let v2 ← alloc.vec.Vec.push v1 s
             ok (cont (iter1, v2))
      else ok (cont (iter1, v1))

/-- [moulin_majority::select::{moulin_majority::select::Selector}::name]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.Selector.name_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U8 × Std.U8))
  (names : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v2) => select.Selector.name_loop.body i v1 names iter1 v2)
    (iter, v)

/-- [moulin_majority::select::{moulin_majority::select::Selector}::name]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.name
  (self : select.Selector) (names : Slice Std.U8) :
  Result select.Selector
  := do
  let i ← self.n + 1#usize
  let v ←
    select.Selector.name_loop { start := 1#usize, «end» := i } self.f
      self.named self.pairs names
  ok { self with named := v }

/-- [moulin_majority::select::has_pair]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.has_pair_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (low : Std.U8) (high : Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done false)
  | some k =>
    let (i, _) ← Slice.index_usize pairs1 k
    if i = low
    then
      let (_, i1) ← Slice.index_usize pairs1 k
      if i1 = high
      then ok (done true)
      else ok (cont iter1)
    else ok (cont iter1)

/-- [moulin_majority::select::has_pair]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.has_pair_loop
  (iter : core.ops.range.Range Std.Usize) (pairs1 : Slice (Std.U8 × Std.U8))
  (low : Std.U8) (high : Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => select.has_pair_loop.body pairs1 low high iter1)
    iter

/-- [moulin_majority::select::has_pair]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.has_pair
  (pairs1 : Slice (Std.U8 × Std.U8)) (low : Std.U8) (high : Std.U8) :
  Result Bool
  := do
  let i := Slice.len pairs1
  select.has_pair_loop { start := 0#usize, «end» := i } pairs1 low high

/-- [moulin_majority::select::{moulin_majority::select::Selector}::pair]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.Selector.pair_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (self : select.Selector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × select.Selector)
    select.Selector)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let (u, _) ← Slice.index_usize pairs1 k
    let (_, w) ← Slice.index_usize pairs1 k
    let low ← core.cmp.Ord.min.trait_default core.cmp.OrdU8 u w
    let high ← core.cmp.Ord.max.trait_default core.cmp.OrdU8 u w
    if u != w
    then
      let b ← select.is_party self.n u
      if b
      then
        let b1 ← select.is_party self.n w
        if b1
        then
          let s := alloc.vec.Vec.deref self.pairs
          let b2 ← select.has_pair s low high
          if b2
          then ok (cont (iter1, self))
          else
            let v ← alloc.vec.Vec.push self.pairs (low, high)
            ok (cont (iter1, { self with pairs := v }))
        else ok (cont (iter1, self))
      else ok (cont (iter1, self))
    else ok (cont (iter1, self))

/-- [moulin_majority::select::{moulin_majority::select::Selector}::pair]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.Selector.pair_loop
  (iter : core.ops.range.Range Std.Usize) (self : select.Selector)
  (pairs1 : Slice (Std.U8 × Std.U8)) :
  Result select.Selector
  := do
  loop
    (fun (iter1, self1) => select.Selector.pair_loop.body pairs1 iter1 self1)
    (iter, self)

/-- [moulin_majority::select::{moulin_majority::select::Selector}::pair]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.pair
  (self : select.Selector) (pairs1 : Slice (Std.U8 × Std.U8)) :
  Result select.Selector
  := do
  let i := Slice.len pairs1
  select.Selector.pair_loop { start := 0#usize, «end» := i } self pairs1

/-- [moulin_majority::select::{moulin_majority::select::Selector}::note]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.note
  (self : select.Selector) (finding : select.Findings) :
  Result select.Selector
  := do
  let before := alloc.vec.Vec.len self.named
  let s := alloc.vec.Vec.deref finding.disputes
  let self1 ← select.Selector.pair { self with failed := true } s
  let s1 := alloc.vec.Vec.deref finding.cheaters
  let self2 ← select.Selector.name self1 s1
  let s2 := alloc.vec.Vec.deref finding.silent
  let self3 ← select.Selector.silence self2 s2
  match finding.misfit with
  | none => ok self3
  | some misfit =>
    let s3 := alloc.vec.Vec.deref self3.named
    let s4 := alloc.vec.Vec.deref self3.matched
    let verdict ← decode.judge misfit s3 s4 (¬ self3.wide)
    let s5 := alloc.vec.Vec.deref verdict.names
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self3.named s5
    if verdict.misfits
    then
      let i := alloc.vec.Vec.len v
      if i > before
      then ok { self3 with named := v }
      else
        let b ← alloc.vec.Vec.is_empty Global verdict.suspects
        if b
        then
          if self3.wide
          then
            let b1 ← alloc.vec.Vec.is_empty Global self3.queue
            if b1
            then ok { self3 with named := v, stuck := true }
            else
              let s6 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  self3.queue { start := 1#usize }
              let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
              ok { self3 with named := v, queue := v1, stuck := false }
          else
            ok
              {
                self3
                  with
                  named := v,
                  suspects := (alloc.vec.Vec.new Std.U8),
                  wide := true
              }
        else
          let s6 := alloc.vec.Vec.deref verdict.suspects
          let v1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self3.suspects
              s6
          ok { self3 with named := v, suspects := v1 }
    else ok { self3 with named := v }

/-- [moulin_majority::select::both]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.both (pair : (Std.U8 × Std.U8)) : Result Std.U128 := do
  let (i, i1) := pair
  let i2 ← select.bit i
  let i3 ← select.bit i1
  ok (i2 ||| i3)

/-- [moulin_majority::select::disjoint]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.disjoint_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (taken : Std.U128) (kept : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128 ×
    (alloc.vec.Vec (Std.U8 × Std.U8))) (alloc.vec.Vec (Std.U8 × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some k =>
    let p ← Slice.index_usize pairs1 k
    let i ← select.both p
    let i1 ← lift (taken &&& i)
    if i1 = 0#u128
    then
      let p1 ← Slice.index_usize pairs1 k
      let i2 ← select.both p1
      let taken1 ← lift (taken ||| i2)
      let p2 ← Slice.index_usize pairs1 k
      let kept1 ← alloc.vec.Vec.push kept p2
      ok (cont (iter1, taken1, kept1))
    else ok (cont (iter1, taken, kept))

/-- [moulin_majority::select::disjoint]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.disjoint_loop
  (iter : core.ops.range.Range Std.Usize) (pairs1 : Slice (Std.U8 × Std.U8))
  (taken : Std.U128) (kept : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, taken1, kept1) => select.disjoint_loop.body pairs1 iter1
      taken1 kept1)
    (iter, taken, kept)

/-- [moulin_majority::select::disjoint]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.disjoint
  (pairs1 : Slice (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  let i := Slice.len pairs1
  select.disjoint_loop { start := 0#usize, «end» := i } pairs1 0#u128
    (alloc.vec.Vec.new (Std.U8 × Std.U8))

/-- [moulin_majority::select::among]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.among_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (out : Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U8 × Std.U8))) (alloc.vec.Vec (Std.U8 × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some k =>
    let p ← Slice.index_usize pairs1 k
    let i ← select.both p
    let i1 ← lift (out &&& i)
    if i1 = 0#u128
    then
      let p1 ← Slice.index_usize pairs1 k
      let kept1 ← alloc.vec.Vec.push kept p1
      ok (cont (iter1, kept1))
    else ok (cont (iter1, kept))

/-- [moulin_majority::select::among]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.among_loop
  (iter : core.ops.range.Range Std.Usize) (pairs1 : Slice (Std.U8 × Std.U8))
  (out : Std.U128) (kept : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, kept1) => select.among_loop.body pairs1 out iter1 kept1)
    (iter, kept)

/-- [moulin_majority::select::among]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.among
  (pairs1 : Slice (Std.U8 × Std.U8)) (out : Std.U128) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  let i := Slice.len pairs1
  select.among_loop { start := 0#usize, «end» := i } pairs1 out
    (alloc.vec.Vec.new (Std.U8 × Std.U8))

/-- [moulin_majority::select::count]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.count (b : Std.U128) : Result Std.Usize := do
  let i ← core.num.U128.count_ones b
  ok (UScalar.cast .Usize i)

/-- [moulin_majority::select::partners_of]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.partners_of_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (partners : Array Std.U128 129#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    129#usize)) (Array Std.U128 129#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done partners)
  | some k =>
    let (u, _) ← Slice.index_usize pairs1 k
    let (_, w) ← Slice.index_usize pairs1 k
    let i ← select.bit w
    let i1 ← lift (UScalar.cast .Usize u)
    let i2 ← Array.index_usize partners i1
    let i3 ← lift (i2 ||| i)
    let partners1 ← Array.update partners i1 i3
    let i4 ← select.bit u
    let i5 ← lift (UScalar.cast .Usize w)
    let i6 ← Array.index_usize partners1 i5
    let i7 ← lift (i6 ||| i4)
    let a ← Array.update partners1 i5 i7
    ok (cont (iter1, a))

/-- [moulin_majority::select::partners_of]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.partners_of_loop
  (iter : core.ops.range.Range Std.Usize) (pairs1 : Slice (Std.U8 × Std.U8))
  (partners : Array Std.U128 129#usize) :
  Result (Array Std.U128 129#usize)
  := do
  loop
    (fun (iter1, partners1) => select.partners_of_loop.body pairs1 iter1
      partners1)
    (iter, partners)

/-- [moulin_majority::select::partners_of]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.partners_of
  (pairs1 : Slice (Std.U8 × Std.U8)) : Result (Array Std.U128 129#usize) := do
  let partners := Array.repeat 129#usize 0#u128
  let i := Slice.len pairs1
  select.partners_of_loop { start := 0#usize, «end» := i } pairs1 partners

/-- [moulin_majority::select::cycle_cover]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.cycle_cover_loop.body
  (partners : Array Std.U128 129#usize) (left : Std.U128) (cycle : Std.U128)
  (taken : Std.U128) («at» : Std.U8) (length : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.U128 × Std.U8 × Std.Usize) (Std.U128 ×
    Std.U128 × Std.Usize))
  := do
  if «at» != 0#u8
  then
    let i ← select.bit «at»
    let cycle1 ← lift (cycle ||| i)
    let i1 ← length % 2#usize
    let taken1 ←
      if i1 = 1#usize
      then do
           let i2 ← select.bit «at»
           ok (taken ||| i2)
      else ok taken
    let length1 ← length + 1#usize
    let i2 ← lift (UScalar.cast .Usize «at»)
    let i3 ← Array.index_usize partners i2
    let i4 ← lift (i3 &&& left)
    let i5 ← lift (~~~ cycle1)
    let i6 ← lift (i4 &&& i5)
    let at1 ← select.first i6
    ok (cont (cycle1, taken1, at1, length1))
  else ok (done (cycle, taken, length))

/-- [moulin_majority::select::cycle_cover]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.cycle_cover_loop
  (partners : Array Std.U128 129#usize) (left : Std.U128) (cycle : Std.U128)
  (taken : Std.U128) («at» : Std.U8) (length : Std.Usize) :
  Result (Std.U128 × Std.U128 × Std.Usize)
  := do
  loop
    (fun (cycle1, taken1, at1, length1) => select.cycle_cover_loop.body
      partners left cycle1 taken1 at1 length1)
    (cycle, taken, «at», length)

/-- [moulin_majority::select::cycle_cover]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.cycle_cover
  (partners : Array Std.U128 129#usize) (left : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  let «at» ← select.first left
  let (cycle, taken, length) ←
    select.cycle_cover_loop partners left 0#u128 0#u128 «at» 0#usize
  let i ← length % 2#usize
  if i = 1#usize
  then
    let i1 ← select.first left
    let i2 ← select.bit i1
    let taken1 ← lift (taken ||| i2)
    ok (cycle, taken1)
  else ok (cycle, taken)

/-- [moulin_majority::select::cycles_cover]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.cycles_cover_loop.body
  (partners : Array Std.U128 129#usize) (cover : Std.U128) (left : Std.U128) :
  Result (ControlFlow (Std.U128 × Std.U128) Std.U128)
  := do
  if left != 0#u128
  then
    let (cycle, taken) ← select.cycle_cover partners left
    let i ← lift (~~~ cycle)
    let left1 ← lift (left &&& i)
    let cover1 ← lift (cover ||| taken)
    ok (cont (cover1, left1))
  else ok (done cover)

/-- [moulin_majority::select::cycles_cover]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.cycles_cover_loop
  (partners : Array Std.U128 129#usize) (cover : Std.U128) (left : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (cover1, left1) => select.cycles_cover_loop.body partners cover1
      left1)
    (cover, left)

/-- [moulin_majority::select::cycles_cover]:
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.cycles_cover
  (partners : Array Std.U128 129#usize) (rest : Std.U128) :
  Result Std.U128
  := do
  select.cycles_cover_loop partners 0#u128 rest

/-- [moulin_majority::select::greedy_matching]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.greedy_matching_loop.body
  (partners : Array Std.U128 129#usize) (free : Std.U128) (size : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.Usize) Std.Usize)
  := do
  if free != 0#u128
  then
    let s ← select.first free
    let i ← select.bit s
    let i1 ← lift (~~~ i)
    let free1 ← lift (free &&& i1)
    let i2 ← lift (UScalar.cast .Usize s)
    let i3 ← Array.index_usize partners i2
    let i4 ← lift (i3 &&& free1)
    let p ← select.first i4
    if p != 0#u8
    then
      let i5 ← select.bit p
      let i6 ← lift (~~~ i5)
      let free2 ← lift (free1 &&& i6)
      let size1 ← size + 1#usize
      ok (cont (free2, size1))
    else ok (cont (free1, size))
  else ok (done size)

/-- [moulin_majority::select::greedy_matching]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.greedy_matching_loop
  (partners : Array Std.U128 129#usize) (free : Std.U128) (size : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (free1, size1) => select.greedy_matching_loop.body partners free1
      size1)
    (free, size)

/-- [moulin_majority::select::greedy_matching]:
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.greedy_matching
  (partners : Array Std.U128 129#usize) (rest : Std.U128) :
  Result Std.Usize
  := do
  select.greedy_matching_loop partners rest 0#usize

/-- [moulin_majority::select::busiest]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.busiest_loop.body
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (left : Std.U128)
  (most : Std.U8) (top : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.U8 × Std.Usize) Std.U8)
  := do
  if left != 0#u128
  then
    let s ← select.first left
    let i ← select.bit s
    let i1 ← lift (~~~ i)
    let left1 ← lift (left &&& i1)
    let i2 ← lift (UScalar.cast .Usize s)
    let i3 ← Array.index_usize partners i2
    let i4 ← lift (i3 &&& rest)
    let degree ← select.count i4
    if degree > top
    then ok (cont (left1, s, degree))
    else ok (cont (left1, most, top))
  else ok (done most)

/-- [moulin_majority::select::busiest]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.busiest_loop
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (left : Std.U128)
  (most : Std.U8) (top : Std.Usize) :
  Result Std.U8
  := do
  loop
    (fun (left1, most1, top1) => select.busiest_loop.body partners rest left1
      most1 top1)
    (left, most, top)

/-- [moulin_majority::select::busiest]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.busiest
  (partners : Array Std.U128 129#usize) (rest : Std.U128) : Result Std.U8 := do
  let most ← select.first rest
  select.busiest_loop partners rest rest most 0#usize

/-- [moulin_majority::select::scanned]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.scanned_loop.body
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128)
  (next : Std.U128) :
  Result (ControlFlow (Std.U128 × Std.U128 × Std.U128) (Std.U128 × Std.U128))
  := do
  let i ← lift (next &&& rest)
  if i != 0#u128
  then
    let i1 ← lift (next &&& rest)
    let s ← select.first i1
    let i2 ← select.bit s
    let i3 ← lift (~~~ i2)
    let next1 ← lift (next &&& i3)
    let i4 ← lift (UScalar.cast .Usize s)
    let i5 ← Array.index_usize partners i4
    let around ← lift (i5 &&& rest)
    let i6 ← select.count around
    if i6 <= 1#usize
    then
      let cover1 ← lift (cover ||| around)
      let i7 ← select.bit s
      let i8 ← lift (around ||| i7)
      let i9 ← lift (~~~ i8)
      let rest1 ← lift (rest &&& i9)
      ok (cont (rest1, cover1, next1))
    else ok (cont (rest, cover, next1))
  else ok (done (rest, cover))

/-- [moulin_majority::select::scanned]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.scanned_loop
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128)
  (next : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  loop
    (fun (rest1, cover1, next1) => select.scanned_loop.body partners rest1
      cover1 next1)
    (rest, cover, next)

/-- [moulin_majority::select::scanned]:
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.scanned
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  select.scanned_loop partners rest cover rest

/-- [moulin_majority::select::reduced]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.reduced_loop.body
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128) :
  Result (ControlFlow (Std.U128 × Std.U128) (Std.U128 × Std.U128))
  := do
  let (left, more) ← select.scanned partners rest cover
  if left = rest
  then ok (done (rest, cover))
  else ok (cont (left, more))

/-- [moulin_majority::select::reduced]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.reduced_loop
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  loop
    (fun (rest1, cover1) => select.reduced_loop.body partners rest1 cover1)
    (rest, cover)

/-- [moulin_majority::select::reduced]:
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.reduced
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  select.reduced_loop partners rest cover

/-- [moulin_majority::select::visit]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.visit
  (partners : Array Std.U128 129#usize)
  (stack : alloc.vec.Vec (Std.U128 × Std.U128)) (best : select.Best) :
  Result ((alloc.vec.Vec (Std.U128 × Std.U128)) × select.Best)
  := do
  let i := alloc.vec.Vec.len stack
  let top ← i - 1#usize
  let (rest, cover) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U128 ×
      Std.U128)) stack top
  let stack1 ← alloc.vec.Vec.truncate Global stack top
  let (rest1, cover1) ← select.reduced partners rest cover
  let i1 ← select.count cover1
  let i2 ← select.greedy_matching partners rest1
  let i3 ← i1 + i2
  if i3 >= best.limit
  then ok (stack1, best)
  else
    let most ← select.busiest partners rest1
    let i4 ← lift (UScalar.cast .Usize most)
    let i5 ← Array.index_usize partners i4
    let around ← lift (i5 &&& rest1)
    let i6 ← select.count around
    if i6 > 2#usize
    then
      let i7 ← select.bit most
      let i8 ← lift (around ||| i7)
      let i9 ← lift (~~~ i8)
      let i10 ← lift (rest1 &&& i9)
      let i11 ← lift (cover1 ||| around)
      let stack2 ← alloc.vec.Vec.push stack1 (i10, i11)
      let i12 ← select.bit most
      let i13 ← lift (~~~ i12)
      let i14 ← lift (rest1 &&& i13)
      let i15 ← select.bit most
      let i16 ← lift (cover1 ||| i15)
      let stack3 ← alloc.vec.Vec.push stack2 (i14, i16)
      ok (stack3, best)
    else
      let i7 ← select.cycles_cover partners rest1
      let whole ← lift (cover1 ||| i7)
      let i8 ← select.count whole
      if i8 < best.limit
      then
        let i9 ← select.count whole
        ok (stack1, { cover := whole, found := true, limit := i9 })
      else ok (stack1, best)

/-- [moulin_majority::select::ends]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.ends_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (b : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some k =>
    let p ← Slice.index_usize pairs1 k
    let i ← select.both p
    let b1 ← lift (b ||| i)
    ok (cont (iter1, b1))

/-- [moulin_majority::select::ends]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.ends_loop
  (iter : core.ops.range.Range Std.Usize) (pairs1 : Slice (Std.U8 × Std.U8))
  (b : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, b1) => select.ends_loop.body pairs1 iter1 b1)
    (iter, b)

/-- [moulin_majority::select::ends]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.ends (pairs1 : Slice (Std.U8 × Std.U8)) : Result Std.U128 := do
  let i := Slice.len pairs1
  select.ends_loop { start := 0#usize, «end» := i } pairs1 0#u128

/-- [moulin_majority::select::cover_within]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.cover_within_loop.body
  (partners : Array Std.U128 129#usize) (work : Std.Usize) (least : Bool)
  (best : select.Best) (stack : alloc.vec.Vec (Std.U128 × Std.U128)) :
  Result (ControlFlow (Std.Usize × Bool × select.Best × (alloc.vec.Vec
    (Std.U128 × Std.U128))) (select.Cover × Std.Usize))
  := do
  let b ← alloc.vec.Vec.is_empty Global stack
  if b
  then
    if best.found
    then ok (done (select.Cover.Found best.cover, work))
    else ok (done (select.Cover.Over, work))
  else
    if least
    then
      if work = 0#usize
      then ok (done (select.Cover.Unknown, work))
      else
        let work1 ← work - 1#usize
        let (stack1, best1) ← select.visit partners stack best
        ok (cont (work1, true, best1, stack1))
    else
      if best.found
      then ok (done (select.Cover.Found best.cover, work))
      else
        if work = 0#usize
        then ok (done (select.Cover.Unknown, work))
        else
          let work1 ← work - 1#usize
          let (stack1, best1) ← select.visit partners stack best
          ok (cont (work1, false, best1, stack1))

/-- [moulin_majority::select::cover_within]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.cover_within_loop
  (work : Std.Usize) (least : Bool) (partners : Array Std.U128 129#usize)
  (best : select.Best) (stack : alloc.vec.Vec (Std.U128 × Std.U128)) :
  Result (select.Cover × Std.Usize)
  := do
  loop
    (fun (work1, least1, best1, stack1) => select.cover_within_loop.body
      partners work1 least1 best1 stack1)
    (work, least, best, stack)

/-- [moulin_majority::select::cover_within]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.cover_within
  (pairs1 : Slice (Std.U8 × Std.U8)) (budget : Std.Usize) (work : Std.Usize)
  (least : Bool) :
  Result (select.Cover × Std.Usize)
  := do
  let partners ← select.partners_of pairs1
  let i ← budget + 1#usize
  let i1 ← select.ends pairs1
  let stack ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (Std.U128 × Std.U128)) (i1, 0#u128)
  select.cover_within_loop work least partners
    { cover := 0#u128, found := false, limit := i } stack

/-- [moulin_majority::select::least_cover]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.least_cover
  (pairs1 : Slice (Std.U8 × Std.U8)) (budget : Std.Usize) (work : Std.Usize) :
  Result (select.Cover × Std.Usize)
  := do
  select.cover_within pairs1 budget work true

/-- [moulin_majority::select::widest]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.widest_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (listed : Slice (Std.U8 × Std.U8))
  (places : Std.Usize) (work : Std.Usize) (j : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) (Std.Usize × select.Cover ×
    Std.Usize))
  := do
  if j > 0#usize
  then
    let j1 ← j - 1#usize
    let i ← 2#usize * j1
    if i <= places
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice (Std.U8 × Std.U8))
          listed { «end» := j1 }
      let i1 ← select.ends s
      let v ← select.among pairs1 i1
      let s1 := alloc.vec.Vec.deref v
      let i2 ← 2#usize * j1
      let i3 ← places - i2
      let (c, work1) ← select.least_cover s1 i3 work
      match c with
      | select.Cover.Found _ => ok (done (j1, c, work1))
      | select.Cover.Over => ok (cont (work1, j1))
      | select.Cover.Unknown => ok (done (j1, select.Cover.Unknown, work1))
    else ok (cont (work, j1))
  else ok (done (0#usize, select.Cover.Over, work))

/-- [moulin_majority::select::widest]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.widest_loop
  (pairs1 : Slice (Std.U8 × Std.U8)) (listed : Slice (Std.U8 × Std.U8))
  (places : Std.Usize) (work : Std.Usize) (j : Std.Usize) :
  Result (Std.Usize × select.Cover × Std.Usize)
  := do
  loop
    (fun (work1, j1) => select.widest_loop.body pairs1 listed places work1 j1)
    (work, j)

/-- [moulin_majority::select::widest]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.widest
  (pairs1 : Slice (Std.U8 × Std.U8)) (listed : Slice (Std.U8 × Std.U8))
  (places : Std.Usize) (work : Std.Usize) :
  Result ((Std.Usize × select.Cover) × Std.Usize)
  := do
  let i := Slice.len listed
  let j ← i + 1#usize
  let (i1, c, work1) ← select.widest_loop pairs1 listed places work j
  ok ((i1, c), work1)

/-- [moulin_majority::select::leave]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.leave_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (queue : Slice Std.U8) (spare : Std.Usize)
  (out : Std.U128) (work : Std.Usize) (k : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.Usize × Std.Usize) ((Option Std.U128) ×
    Std.Usize))
  := do
  if k > 0#usize
  then
    let k1 ← k - 1#usize
    let i ← Slice.index_usize queue k1
    let i1 ← select.bit i
    let more ← lift (out ||| i1)
    let i2 ← select.count more
    let o ← lift (Usize.checked_sub spare i2)
    match o with
    | none => ok (done (some out, work))
    | some places =>
      let v ← select.among pairs1 more
      let s := alloc.vec.Vec.deref v
      let (c, work1) ← select.cover_within s places work false
      match c with
      | select.Cover.Found _ => ok (cont (more, work1, k1))
      | select.Cover.Over => ok (done (some out, work1))
      | select.Cover.Unknown => ok (done (none, work1))
  else ok (done (some out, work))

/-- [moulin_majority::select::leave]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.leave_loop
  (pairs1 : Slice (Std.U8 × Std.U8)) (queue : Slice Std.U8) (spare : Std.Usize)
  (out : Std.U128) (work : Std.Usize) (k : Std.Usize) :
  Result ((Option Std.U128) × Std.Usize)
  := do
  loop
    (fun (out1, work1, k1) => select.leave_loop.body pairs1 queue spare out1
      work1 k1)
    (out, work, k)

/-- [moulin_majority::select::leave]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.leave
  (pairs1 : Slice (Std.U8 × Std.U8)) (queue : Slice Std.U8) (spare : Std.Usize)
  (out : Std.U128) (work : Std.Usize) :
  Result ((Option Std.U128) × Std.Usize)
  := do
  let k := Slice.len queue
  select.leave_loop pairs1 queue spare out work k

/-- [moulin_majority::select::{moulin_majority::select::Selector}::stop]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.stop
  (self : select.Selector) :
  Result ((Option select.Pick) × select.Selector)
  := do
  ok (none, { self with bounded := true })

/-- [moulin_majority::select::augment]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.augment_loop.body
  («from» : Array Std.U8 129#usize) (mate_out : Array Std.U8 129#usize)
  (mate_in : Array Std.U8 129#usize) (p : Std.U8) :
  Result (ControlFlow ((Array Std.U8 129#usize) × (Array Std.U8 129#usize) ×
    Std.U8) ((Array Std.U8 129#usize) × (Array Std.U8 129#usize)))
  := do
  if p != 0#u8
  then
    let i ← lift (UScalar.cast .Usize p)
    let c ← Array.index_usize «from» i
    let i1 ← lift (UScalar.cast .Usize c)
    let before ← Array.index_usize mate_in i1
    let i2 ← lift (UScalar.cast .Usize p)
    let a ← Array.update mate_out i2 c
    let i3 ← lift (UScalar.cast .Usize c)
    let a1 ← Array.update mate_in i3 p
    ok (cont (a, a1, before))
  else ok (done (mate_out, mate_in))

/-- [moulin_majority::select::augment]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.augment_loop
  («from» : Array Std.U8 129#usize) (mate_out : Array Std.U8 129#usize)
  (mate_in : Array Std.U8 129#usize) (p : Std.U8) :
  Result ((Array Std.U8 129#usize) × (Array Std.U8 129#usize))
  := do
  loop
    (fun (mate_out1, mate_in1, p1) => select.augment_loop.body «from» mate_out1
      mate_in1 p1)
    (mate_out, mate_in, p)

/-- [moulin_majority::select::augment]:
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.augment
  («from» : Array Std.U8 129#usize) (free : Std.U8)
  (mate_out : Array Std.U8 129#usize) (mate_in : Array Std.U8 129#usize) :
  Result ((Array Std.U8 129#usize) × (Array Std.U8 129#usize))
  := do
  select.augment_loop «from» mate_out mate_in free

/-- [moulin_majority::select::path]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.path_loop.body
  (outside : Array Std.U128 129#usize) (mate_out : Array Std.U8 129#usize)
  («from» : Array Std.U8 129#usize) (seen : Std.U128)
  (queue : alloc.vec.Vec Std.U8) (head : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 129#usize) × Std.U128 × (alloc.vec.Vec
    Std.U8) × Std.Usize) ((Array Std.U8 129#usize) × Std.U8))
  := do
  let i := alloc.vec.Vec.len queue
  if head < i
  then
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) queue
        head
    let i1 ← lift (UScalar.cast .Usize c)
    let i2 ← Array.index_usize outside i1
    let i3 ← lift (~~~ seen)
    let i4 ← lift (i2 &&& i3)
    let p ← select.first i4
    if p = 0#u8
    then let head1 ← head + 1#usize
         ok (cont («from», seen, queue, head1))
    else
      let i5 ← select.bit p
      let seen1 ← lift (seen ||| i5)
      let i6 ← lift (UScalar.cast .Usize p)
      let (_, index_mut_back) ← Array.index_mut_usize «from» i6
      let i7 ← lift (UScalar.cast .Usize p)
      let i8 ← Array.index_usize mate_out i7
      if i8 = 0#u8
      then let from1 := index_mut_back c
           ok (done (from1, p))
      else
        let i9 ← lift (UScalar.cast .Usize p)
        let i10 ← Array.index_usize mate_out i9
        let queue1 ← alloc.vec.Vec.push queue i10
        let a := index_mut_back c
        ok (cont (a, seen1, queue1, head))
  else ok (done («from», 0#u8))

/-- [moulin_majority::select::path]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.path_loop
  (outside : Array Std.U128 129#usize) (mate_out : Array Std.U8 129#usize)
  («from» : Array Std.U8 129#usize) (seen : Std.U128)
  (queue : alloc.vec.Vec Std.U8) (head : Std.Usize) :
  Result ((Array Std.U8 129#usize) × Std.U8)
  := do
  loop
    (fun (from1, seen1, queue1, head1) => select.path_loop.body outside
      mate_out from1 seen1 queue1 head1)
    («from», seen, queue, head)

/-- [moulin_majority::select::path]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.path
  (outside : Array Std.U128 129#usize) (mate_out : Array Std.U8 129#usize)
  (s : Std.U8) :
  Result ((Array Std.U8 129#usize) × Std.U8)
  := do
  let «from» := Array.repeat 129#usize 0#u8
  let queue ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) s
  select.path_loop outside mate_out «from» 0#u128 queue 0#usize

/-- [moulin_majority::select::outward]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.outward_loop.body
  (cover : Std.U128) (pairs1 : Slice (Std.U8 × Std.U8))
  (iter : core.ops.range.Range Std.Usize) (outside : Array Std.U128 129#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    129#usize)) (Array Std.U128 129#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some k =>
    let (u, _) ← Slice.index_usize pairs1 k
    let (_, w) ← Slice.index_usize pairs1 k
    let i ← select.bit u
    let i1 ← lift (cover &&& i)
    if i1 != 0#u128
    then
      let i2 ← select.bit w
      let i3 ← lift (cover &&& i2)
      if i3 = 0#u128
      then
        let i4 ← select.bit w
        let i5 ← lift (UScalar.cast .Usize u)
        let i6 ← Array.index_usize outside i5
        let i7 ← lift (i6 ||| i4)
        let a ← Array.update outside i5 i7
        ok (cont (iter1, a))
      else
        let i4 ← select.bit w
        let i5 ← lift (cover &&& i4)
        if i5 != 0#u128
        then
          let i6 ← select.bit u
          let i7 ← lift (cover &&& i6)
          if i7 = 0#u128
          then
            let i8 ← select.bit u
            let i9 ← lift (UScalar.cast .Usize w)
            let i10 ← Array.index_usize outside i9
            let i11 ← lift (i10 ||| i8)
            let a ← Array.update outside i9 i11
            ok (cont (iter1, a))
          else ok (cont (iter1, outside))
        else ok (cont (iter1, outside))
    else
      let i2 ← select.bit w
      let i3 ← lift (cover &&& i2)
      if i3 != 0#u128
      then
        let i4 ← select.bit u
        let i5 ← lift (cover &&& i4)
        if i5 = 0#u128
        then
          let i6 ← select.bit u
          let i7 ← lift (UScalar.cast .Usize w)
          let i8 ← Array.index_usize outside i7
          let i9 ← lift (i8 ||| i6)
          let a ← Array.update outside i7 i9
          ok (cont (iter1, a))
        else ok (cont (iter1, outside))
      else ok (cont (iter1, outside))

/-- [moulin_majority::select::outward]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.outward_loop
  (iter : core.ops.range.Range Std.Usize) (cover : Std.U128)
  (pairs1 : Slice (Std.U8 × Std.U8)) (outside : Array Std.U128 129#usize) :
  Result (Array Std.U128 129#usize)
  := do
  loop
    (fun (iter1, outside1) => select.outward_loop.body cover pairs1 iter1
      outside1)
    (iter, outside)

/-- [moulin_majority::select::outward]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.outward
  (cover : Std.U128) (pairs1 : Slice (Std.U8 × Std.U8)) :
  Result (Array Std.U128 129#usize)
  := do
  let outside := Array.repeat 129#usize 0#u128
  let i := Slice.len pairs1
  select.outward_loop { start := 0#usize, «end» := i } cover pairs1 outside

/-- [moulin_majority::select::matching]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.matching_loop0.body
  (lone : alloc.vec.Vec Std.U8) (outside : Array Std.U128 129#usize)
  (iter : core.ops.range.Range Std.Usize) (mate_out : Array Std.U8 129#usize)
  (mate_in : Array Std.U8 129#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    129#usize) × (Array Std.U8 129#usize)) (Array Std.U8 129#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mate_in)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) lone k
    let («from», free) ← select.path outside mate_out i
    let (mate_out1, mate_in1) ← select.augment «from» free mate_out mate_in
    ok (cont (iter1, mate_out1, mate_in1))

/-- [moulin_majority::select::matching]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.matching_loop0
  (iter : core.ops.range.Range Std.Usize) (lone : alloc.vec.Vec Std.U8)
  (outside : Array Std.U128 129#usize) (mate_out : Array Std.U8 129#usize)
  (mate_in : Array Std.U8 129#usize) :
  Result (Array Std.U8 129#usize)
  := do
  loop
    (fun (iter1, mate_out1, mate_in1) => select.matching_loop0.body lone
      outside iter1 mate_out1 mate_in1)
    (iter, mate_out, mate_in)

/-- [moulin_majority::select::matching]: loop body 1:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.matching_loop1.body
  (lone : alloc.vec.Vec Std.U8) (mate_in : Array Std.U8 129#usize)
  (iter : core.ops.range.Range Std.Usize)
  (matched : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U8 × Std.U8))) (alloc.vec.Vec (Std.U8 × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done matched)
  | some k =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) lone k
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) lone k
    let i1 ← lift (UScalar.cast .Usize i)
    let p ← Array.index_usize mate_in i1
    if p != 0#u8
    then
      let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdU8 c p
      let i3 ← core.cmp.Ord.max.trait_default core.cmp.OrdU8 c p
      let matched1 ← alloc.vec.Vec.push matched (i2, i3)
      ok (cont (iter1, matched1))
    else ok (cont (iter1, matched))

/-- [moulin_majority::select::matching]: loop 1:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.matching_loop1
  (iter : core.ops.range.Range Std.Usize)
  (matched : alloc.vec.Vec (Std.U8 × Std.U8)) (lone : alloc.vec.Vec Std.U8)
  (mate_in : Array Std.U8 129#usize) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, matched1) => select.matching_loop1.body lone mate_in iter1
      matched1)
    (iter, matched)

/-- [moulin_majority::select::matching]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.matching
  (cover : Std.U128) (pairs1 : Slice (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  let i ← lift (~~~ cover)
  let v ← select.among pairs1 i
  let s := alloc.vec.Vec.deref v
  let matched ← select.disjoint s
  let s1 := alloc.vec.Vec.deref matched
  let i1 ← select.ends s1
  let i2 ← lift (~~~ i1)
  let i3 ← lift (cover &&& i2)
  let lone ← select.parties i3
  let outside ← select.outward cover pairs1
  let mate_out := Array.repeat 129#usize 0#u8
  let mate_in := Array.repeat 129#usize 0#u8
  let i4 := alloc.vec.Vec.len lone
  let mate_in1 ←
    select.matching_loop0 { start := 0#usize, «end» := i4 } lone outside
      mate_out mate_in
  let i5 := alloc.vec.Vec.len lone
  select.matching_loop1 { start := 0#usize, «end» := i5 } matched lone mate_in1

/-- [moulin_majority::select::{moulin_majority::select::Selector}::take]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.Selector.take_loop.body
  (gone : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parties)
  | some i =>
    let i1 ← lift (UScalar.cast .U8 i)
    let i2 ← select.bit i1
    let i3 ← lift (gone &&& i2)
    if i3 = 0#u128
    then
      let i4 ← lift (UScalar.cast .U8 i)
      let parties1 ← alloc.vec.Vec.push parties i4
      ok (cont (iter1, parties1))
    else ok (cont (iter1, parties))

/-- [moulin_majority::select::{moulin_majority::select::Selector}::take]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.Selector.take_loop
  (iter : core.ops.range.Range Std.Usize) (gone : Std.U128)
  (parties : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, parties1) => select.Selector.take_loop.body gone iter1
      parties1)
    (iter, parties)

/-- [moulin_majority::select::{moulin_majority::select::Selector}::take]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.take
  (self : select.Selector) (out : Std.U128) (whole : Slice (Std.U8 × Std.U8))
  (cover : Std.U128) (pairs1 : Slice (Std.U8 × Std.U8)) :
  Result (select.Pick × select.Selector)
  := do
  let v ← alloc.slice.Slice.to_vec (BuiltinClone (Std.U8 × Std.U8)) whole
  let i ← select.ends whole
  let v1 ← select.among pairs1 i
  let s := alloc.vec.Vec.deref v1
  let v2 ← select.matching cover s
  let s1 := alloc.vec.Vec.deref v2
  let v3 ←
    alloc.vec.Vec.extend_from_slice (BuiltinClone (Std.U8 × Std.U8)) v s1
  let i1 ← lift (out ||| cover)
  let i2 ← select.ends whole
  let gone ← lift (i1 ||| i2)
  let i3 ← self.n + 1#usize
  let parties ←
    select.Selector.take_loop { start := 1#usize, «end» := i3 } gone
      (alloc.vec.Vec.new Std.U8)
  let allowed ← alloc.vec.CloneVec.clone core.clone.CloneU8 parties
  let parties1 ←
    if self.wide
    then ok parties
    else
      do
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) parties { «end» := self.t }
      alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  if self.failed
  then
    ok
      ({
         parties := parties1,
         attempts := select.ATTEMPTS_AFTER_A_FAILURE,
         wide := self.wide,
         allowed
       }, { self with matched := v3 })
  else
    ok
      ({
         parties := parties1,
         attempts := self.attempts,
         wide := self.wide,
         allowed
       }, { self with matched := v3 })

/-- [moulin_majority::select::{moulin_majority::select::Selector}::pick_once]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.pick_once
  (self : select.Selector) :
  Result ((Option select.Pick) × select.Selector)
  := do
  let s := alloc.vec.Vec.deref self.named
  let i ← select.set s
  let s1 := alloc.vec.Vec.deref self.queue
  let i1 ← select.set s1
  let i2 ← lift (i ||| i1)
  let s2 := alloc.vec.Vec.deref self.suspects
  let i3 ← select.set s2
  let marked ← lift (i2 ||| i3)
  let i4 ← select.count marked
  let s3 := alloc.vec.Vec.deref self.pairs
  let v ← select.among s3 marked
  let s4 := alloc.vec.Vec.deref v
  let v1 ← select.disjoint s4
  let i5 := alloc.vec.Vec.len v1
  let marks ← i4 + i5
  let b ← alloc.vec.Vec.is_empty Global self.suspects
  let (v2, b1) ←
    if b
    then ok (self.suspects, self.wide)
    else
      do
      let i6 ← self.n - self.t
      let i7 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize self.f i6
      let i8 ← i7 / 2#usize
      if marks > i8
      then ok (alloc.vec.Vec.new Std.U8, true)
      else ok (self.suspects, self.wide)
  let b2 : Bool ←
    if b1
    then
      do
      let i6 := alloc.vec.Vec.len self.named
      let i7 ← 2#usize * i6
      ok (i7 < self.f)
    else ok false
  let spare ← self.n - self.t
  let s5 := alloc.vec.Vec.deref self.named
  let i6 ← select.set s5
  let s6 := alloc.vec.Vec.deref v2
  let i7 ← select.set s6
  let out ← lift (i6 ||| i7)
  let s7 := alloc.vec.Vec.deref self.pairs
  let s8 := alloc.vec.Vec.deref self.queue
  let (o, work) ← select.leave s7 s8 spare out self.work
  match o with
  | none =>
    select.Selector.stop
      { self with suspects := v2, wide := b2, bounded := false }
  | some out1 =>
    if self.stuck
    then ok (none, { self with suspects := v2, wide := b2, bounded := false })
    else
      let s9 := alloc.vec.Vec.deref self.pairs
      let pairs1 ← select.among s9 out1
      let s10 := alloc.vec.Vec.deref pairs1
      let listed ← select.disjoint s10
      let s11 := alloc.vec.Vec.deref pairs1
      let s12 := alloc.vec.Vec.deref listed
      let i8 ← select.count out1
      let o1 ← lift (Usize.checked_sub spare i8)
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let ((j, cover), _) ← select.widest s11 s12 val work
        match cover with
        | select.Cover.Found cover1 =>
          let s13 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              (Std.U8 × Std.U8)) listed { «end» := j }
          let s14 := alloc.vec.Vec.deref pairs1
          let (p, self1) ←
            select.Selector.take
              { self with suspects := v2, wide := b2, bounded := false } out1
              s13 cover1 s14
          ok (some p, self1)
        | select.Cover.Over =>
          ok (none, { self with suspects := v2, wide := b2, bounded := false })
        | select.Cover.Unknown =>
          select.Selector.stop
            { self with suspects := v2, wide := b2, bounded := false }
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o2 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            select.Pick residual
        ok (o2, { self with suspects := v2, wide := b2, bounded := false })

/-- [moulin_majority::select::{moulin_majority::select::Selector}::pick]: loop body 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.select.Selector.pick_loop.body
  (self : select.Selector) (settled : Std.U128) :
  Result (ControlFlow (select.Selector × Std.U128) ((Option select.Pick) ×
    select.Selector))
  := do
  let (o, self1) ← select.Selector.pick_once self
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (v, _, _) ← select.Selector.widen self1 val
    let s := alloc.vec.Vec.deref v
    let i ← select.set s
    let i1 ← lift (~~~ settled)
    let absent ← lift (i &&& i1)
    if absent = 0#u128
    then ok (done (some val, self1))
    else
      let v1 ← select.parties absent
      let self2 ←
        select.Selector.note self1
          {
            cheaters := (alloc.vec.Vec.new Std.U8),
            disputes := (alloc.vec.Vec.new (Std.U8 × Std.U8)),
            silent := v1,
            misfit := none
          }
      let settled1 ← lift (settled ||| absent)
      ok (cont (self2, settled1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        select.Pick residual
    ok (done (o1, self1))

/-- [moulin_majority::select::{moulin_majority::select::Selector}::pick]: loop 0:
    Source: 'moulin/majority/src/select.rs' -/
@[rust_loop]
def _root_.moulin_majority.select.Selector.pick_loop
  (self : select.Selector) (settled : Std.U128) :
  Result ((Option select.Pick) × select.Selector)
  := do
  loop
    (fun (self1, settled1) => select.Selector.pick_loop.body self1 settled1)
    (self, settled)

/-- [moulin_majority::select::{moulin_majority::select::Selector}::pick]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.pick
  (self : select.Selector) (linked : Slice Std.U8) :
  Result ((Option select.Pick) × select.Selector)
  := do
  let settled ← select.set linked
  select.Selector.pick_loop self settled

/-- [moulin_majority::select::{moulin_majority::select::Selector}::signed]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.signed
  (self : select.Selector) : Result select.Selector := do
  ok { self with failed := false }

/-- [moulin_majority::select::{moulin_majority::select::Selector}::named]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.impl.named
  (self : select.Selector) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.named)

/-- [moulin_majority::select::{moulin_majority::select::Selector}::pairs]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.impl.pairs
  (self : select.Selector) : Result (Slice (Std.U8 × Std.U8)) := do
  ok (alloc.vec.Vec.deref self.pairs)

/-- [moulin_majority::select::{moulin_majority::select::Selector}::queue]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.impl.queue
  (self : select.Selector) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.queue)

/-- [moulin_majority::select::{moulin_majority::select::Selector}::suspects]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.impl.suspects
  (self : select.Selector) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.suspects)

/-- [moulin_majority::select::{moulin_majority::select::Selector}::wide]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.impl.wide (self : select.Selector) : Result Bool := do
  ok self.wide

/-- [moulin_majority::select::{moulin_majority::select::Selector}::failed]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.impl.failed (self : select.Selector) : Result Bool := do
  ok self.failed

/-- [moulin_majority::select::{moulin_majority::select::Selector}::bounded]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Selector.impl.bounded (self : select.Selector) : Result Bool := do
  ok self.bounded

/-- [moulin_majority::select::{impl core::clone::Clone for moulin_majority::select::Cover}::clone]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Cover.Insts.CoreCloneClone.clone
  (self : select.Cover) : Result select.Cover := do
  ok self

/-- Trait implementation: [moulin_majority::select::{impl core::clone::Clone for moulin_majority::select::Cover}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Cover.Insts.CoreCloneClone : core.clone.Clone select.Cover := {
  clone := select.Cover.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::select::{impl core::marker::Copy for moulin_majority::select::Cover}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Cover.Insts.CoreMarkerCopy : core.marker.Copy select.Cover := {
  cloneInst := select.Cover.Insts.CoreCloneClone
}

/-- [moulin_majority::select::{impl core::fmt::Debug for moulin_majority::select::Cover}::fmt]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Cover.Insts.CoreFmtDebug.fmt
  (self : select.Cover) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | select.Cover.Found __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU128) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Found") __self_01
  | select.Cover.Over => core.fmt.Formatter.write_str f (Rust.toStr "Over")
  | select.Cover.Unknown => core.fmt.Formatter.write_str f (Rust.toStr "Unknown")

/-- Trait implementation: [moulin_majority::select::{impl core::fmt::Debug for moulin_majority::select::Cover}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Cover.Insts.CoreFmtDebug : core.fmt.Debug select.Cover := {
  fmt := select.Cover.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [moulin_majority::select::{impl core::marker::StructuralPartialEq for moulin_majority::select::Cover}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Cover.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq select.Cover := {
}

/-- [moulin_majority::select::{impl core::cmp::PartialEq<moulin_majority::select::Cover> for moulin_majority::select::Cover}::eq]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Cover.Insts.CoreCmpPartialEqCover.eq
  (self : select.Cover) (other : select.Cover) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | select.Cover.Found __self_0 =>
      match other with
      | select.Cover.Found __arg1_0 =>
        lift (core.cmp.impls.PartialEqU128.eq __self_0 __arg1_0)
      | select.Cover.Over => ok true
      | select.Cover.Unknown => ok true
    | select.Cover.Over => ok true
    | select.Cover.Unknown => ok true
  else ok false

/-- Trait implementation: [moulin_majority::select::{impl core::cmp::PartialEq<moulin_majority::select::Cover> for moulin_majority::select::Cover}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
impl_def select.Cover.Insts.CoreCmpPartialEqCover : core.cmp.PartialEq
  select.Cover select.Cover := {
  eq := select.Cover.Insts.CoreCmpPartialEqCover.eq
  ne := core.cmp.PartialEq.ne.trait_default
    select.Cover.Insts.CoreCmpPartialEqCover
}

/-- [moulin_majority::select::{impl core::cmp::Eq for moulin_majority::select::Cover}::assert_fields_are_eq]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.Cover.Insts.CoreCmpEq.assert_fields_are_eq
  (self : select.Cover) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority::select::{impl core::cmp::Eq for moulin_majority::select::Cover}]
    Source: 'moulin/majority/src/select.rs' -/
@[reducible]
def _root_.moulin_majority.select.Cover.Insts.CoreCmpEq : core.cmp.Eq select.Cover := {
  partialEqInst := select.Cover.Insts.CoreCmpPartialEqCover
  assert_fields_are_eq := select.Cover.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority::select::cover]:
    Source: 'moulin/majority/src/select.rs' -/
def _root_.moulin_majority.select.cover
  (pairs1 : Slice (Std.U8 × Std.U8)) (budget : Std.Usize) :
  Result (Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Std.U8 × Std.U8))))
  := do
  let work ← select.COVER_WORK
  let (c, _) ← select.least_cover pairs1 budget work
  match c with
  | select.Cover.Found cover =>
    let v ← select.parties cover
    let v1 ← select.matching cover pairs1
    ok (some (v, v1))
  | select.Cover.Over => ok none
  | select.Cover.Unknown => ok none

end moulin_majority
