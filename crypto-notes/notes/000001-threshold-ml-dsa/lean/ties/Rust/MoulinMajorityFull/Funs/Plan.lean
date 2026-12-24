-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.CoreSrcOption
import Rust.MoulinMajorityFull.Funs.CoreSrcTuple
import Rust.MoulinMajorityFull.Funs.Identify
import Rust.MoulinMajorityFull.Funs.PackedWiden
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Identify
import Rust.MoulinMajorityFull.Types.Plan
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::plan::ATTEMPTS_AFTER_A_FAILURE]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.plan.ATTEMPTS_AFTER_A_FAILURE : Std.Usize := 4#usize

/-- [moulin_majority_full::plan::COVER_WORK]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.plan.COVER_WORK : Result Std.Usize := 1#usize <<< 22#i32

/-- [moulin_majority_full::plan::{impl core::clone::Clone for moulin_majority_full::plan::Finding}::clone]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Finding.Insts.CoreCloneClone.clone
  (self : plan.Finding) : Result plan.Finding := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.cheaters
  let v1 ← alloc.vec.CloneVec.clone (BuiltinClone (Std.U8 × Std.U8)) self.pairs
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.silent
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      identify.Misfit.Insts.CoreCloneClone self.misfit
  ok { cheaters := v, pairs := v1, silent := v2, misfit := o }

/-- Trait implementation: [moulin_majority_full::plan::{impl core::clone::Clone for moulin_majority_full::plan::Finding}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Finding.Insts.CoreCloneClone : core.clone.Clone plan.Finding := {
  clone := plan.Finding.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::plan::{impl core::default::Default for moulin_majority_full::plan::Finding}::default]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Finding.Insts.CoreDefaultDefault.default : Result plan.Finding := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.U8 × Std.U8)
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  let o ← core.option.Option.Insts.CoreDefaultDefault.default identify.Misfit
  ok { cheaters := v, pairs := v1, silent := v2, misfit := o }

/-- Trait implementation: [moulin_majority_full::plan::{impl core::default::Default for moulin_majority_full::plan::Finding}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Finding.Insts.CoreDefaultDefault : core.default.Default plan.Finding
  := {
  default := plan.Finding.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority_full::plan::{impl core::clone::Clone for moulin_majority_full::plan::Pick}::clone]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Pick.Insts.CoreCloneClone.clone
  (self : plan.Pick) : Result plan.Pick := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.parties
  let i ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let b ← lift (core.clone.impls.CloneBool.clone self.wide)
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.allowed
  ok { parties := v, attempts := i, wide := b, allowed := v1 }

/-- Trait implementation: [moulin_majority_full::plan::{impl core::clone::Clone for moulin_majority_full::plan::Pick}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Pick.Insts.CoreCloneClone : core.clone.Clone plan.Pick := {
  clone := plan.Pick.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::plan::{impl core::marker::StructuralPartialEq for moulin_majority_full::plan::Pick}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Pick.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq plan.Pick := {
}

/-- [moulin_majority_full::plan::{impl core::cmp::PartialEq<moulin_majority_full::plan::Pick> for moulin_majority_full::plan::Pick}::eq]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Pick.Insts.CoreCmpPartialEqPick.eq
  (self : plan.Pick) (other : plan.Pick) : Result Bool := do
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

/-- Trait implementation: [moulin_majority_full::plan::{impl core::cmp::PartialEq<moulin_majority_full::plan::Pick> for moulin_majority_full::plan::Pick}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
impl_def plan.Pick.Insts.CoreCmpPartialEqPick : core.cmp.PartialEq plan.Pick
  plan.Pick := {
  eq := plan.Pick.Insts.CoreCmpPartialEqPick.eq
  ne := core.cmp.PartialEq.ne.trait_default
    plan.Pick.Insts.CoreCmpPartialEqPick
}

/-- [moulin_majority_full::plan::{impl core::cmp::Eq for moulin_majority_full::plan::Pick}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Pick.Insts.CoreCmpEq.assert_fields_are_eq
  (self : plan.Pick) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::plan::{impl core::cmp::Eq for moulin_majority_full::plan::Pick}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Pick.Insts.CoreCmpEq : core.cmp.Eq plan.Pick := {
  partialEqInst := plan.Pick.Insts.CoreCmpPartialEqPick
  assert_fields_are_eq := plan.Pick.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::plan::{impl core::clone::Clone for moulin_majority_full::plan::Plan}::clone]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.Insts.CoreCloneClone.clone
  (self : plan.Plan) : Result plan.Plan := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.n)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.t)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.f)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let b ← lift (core.clone.impls.CloneBool.clone self.failed)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.identified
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
      identified := v,
      pairs := v1,
      queue := v2,
      suspects := v3,
      matched := v4,
      wide := b1,
      stuck := b2,
      bounded := b3,
      work := i4
    }

/-- Trait implementation: [moulin_majority_full::plan::{impl core::clone::Clone for moulin_majority_full::plan::Plan}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Plan.Insts.CoreCloneClone : core.clone.Clone plan.Plan := {
  clone := plan.Plan.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::plan::{impl core::marker::StructuralPartialEq for moulin_majority_full::plan::Plan}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Plan.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq plan.Plan := {
}

/-- [moulin_majority_full::plan::{impl core::cmp::PartialEq<moulin_majority_full::plan::Plan> for moulin_majority_full::plan::Plan}::eq]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.Insts.CoreCmpPartialEqPlan.eq
  (self : plan.Plan) (other : plan.Plan) : Result Bool := do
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
                      self.identified other.identified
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

/-- Trait implementation: [moulin_majority_full::plan::{impl core::cmp::PartialEq<moulin_majority_full::plan::Plan> for moulin_majority_full::plan::Plan}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
impl_def plan.Plan.Insts.CoreCmpPartialEqPlan : core.cmp.PartialEq plan.Plan
  plan.Plan := {
  eq := plan.Plan.Insts.CoreCmpPartialEqPlan.eq
  ne := core.cmp.PartialEq.ne.trait_default
    plan.Plan.Insts.CoreCmpPartialEqPlan
}

/-- [moulin_majority_full::plan::{impl core::cmp::Eq for moulin_majority_full::plan::Plan}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.Insts.CoreCmpEq.assert_fields_are_eq
  (self : plan.Plan) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::plan::{impl core::cmp::Eq for moulin_majority_full::plan::Plan}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Plan.Insts.CoreCmpEq : core.cmp.Eq plan.Plan := {
  partialEqInst := plan.Plan.Insts.CoreCmpPartialEqPlan
  assert_fields_are_eq := plan.Plan.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::new]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.new
  (n : Std.Usize) (t : Std.Usize) (attempts : Std.Usize) :
  Result (Option plan.Plan)
  := do
  if 3#usize <= t
  then
    if t <= n
    then
      if n <= 128#usize
      then
        let i ← t - 1#usize
        let i1 ← i / 2#usize
        let i2 ← plan.COVER_WORK
        ok (some
          {
            n,
            t,
            f := i1,
            attempts,
            failed := false,
            identified := (alloc.vec.Vec.new Std.U8),
            pairs := (alloc.vec.Vec.new (Std.U8 × Std.U8)),
            queue := (alloc.vec.Vec.new Std.U8),
            suspects := (alloc.vec.Vec.new Std.U8),
            matched := (alloc.vec.Vec.new (Std.U8 × Std.U8)),
            wide := false,
            stuck := false,
            bounded := false,
            work := i2
          })
      else ok none
    else ok none
  else ok none

/-- [moulin_majority_full::plan::first]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.first (b : Std.U128) : Result Std.U8 := do
  if b = 0#u128
  then ok 0#u8
  else
    let i ← core.num.U128.trailing_zeros b
    let i1 ← lift (UScalar.cast .U8 i)
    i1 + 1#u8

/-- [moulin_majority_full::plan::bit]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.bit (s : Std.U8) : Result Std.U128 := do
  let i ← s - 1#u8
  1#u128 <<< i

/-- [moulin_majority_full::plan::parties]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.parties_loop.body
  (left : Std.U128) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow (Std.U128 × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec
    Std.U8))
  := do
  if left != 0#u128
  then
    let s ← plan.first left
    let i ← plan.bit s
    let i1 ← lift (~~~ i)
    let left1 ← lift (left &&& i1)
    let all1 ← alloc.vec.Vec.push all s
    ok (cont (left1, all1))
  else ok (done all)

/-- [moulin_majority_full::plan::parties]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.parties_loop
  (left : Std.U128) (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (left1, all1) => plan.parties_loop.body left1 all1)
    (left, all)

/-- [moulin_majority_full::plan::parties]:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.parties (b : Std.U128) : Result (alloc.vec.Vec Std.U8) := do
  plan.parties_loop b (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority_full::plan::set]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.set_loop.body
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
    let i1 ← plan.bit i
    let b1 ← lift (b ||| i1)
    ok (cont (iter1, b1))

/-- [moulin_majority_full::plan::set]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.set_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (b : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, b1) => plan.set_loop.body parties iter1 b1)
    (iter, b)

/-- [moulin_majority_full::plan::set]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.set (parties : Slice Std.U8) : Result Std.U128 := do
  let i := Slice.len parties
  plan.set_loop { start := 0#usize, «end» := i } parties 0#u128

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::widen]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.widen
  (self : plan.Plan) (pick1 : plan.Pick) :
  Result ((alloc.vec.Vec Std.U8) × Std.Usize × Std.Usize)
  := do
  let s := alloc.vec.Vec.deref pick1.allowed
  packed.widen.widen self.f self.t s pick1.wide

/-- [moulin_majority_full::plan::is_party]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.is_party (n : Std.Usize) (s : Std.U8) : Result Bool := do
  if 1#u8 <= s
  then let i ← lift (UScalar.cast .Usize s)
       ok (i <= n)
  else ok false

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::silence]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.Plan.silence_loop.body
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
    let b ← plan.is_party i i1
    if b
    then
      let i2 ← Slice.index_usize silent k
      let queue1 ← alloc.vec.Vec.push queue i2
      ok (cont (iter1, queue1))
    else ok (cont (iter1, queue))

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::silence]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.Plan.silence_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (silent : Slice Std.U8) (queue : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, queue1) => plan.Plan.silence_loop.body i silent iter1 queue1)
    (iter, queue)

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::silence]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.silence
  (self : plan.Plan) (silent : Slice Std.U8) : Result plan.Plan := do
  let s := alloc.vec.Vec.deref self.queue
  let queue ← identify.unlisted s silent
  let i := Slice.len silent
  let queue1 ←
    plan.Plan.silence_loop { start := 0#usize, «end» := i } self.n silent queue
  ok { self with queue := queue1 }

/-- [moulin_majority_full::plan::meeting]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.meeting_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (s : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (many : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done many)
  | some k =>
    let (i, _) ← Slice.index_usize pairs k
    if i = s
    then let many1 ← many + 1#usize
         ok (cont (iter1, many1))
    else
      let (_, i1) ← Slice.index_usize pairs k
      if i1 = s
      then let many1 ← many + 1#usize
           ok (cont (iter1, many1))
      else ok (cont (iter1, many))

/-- [moulin_majority_full::plan::meeting]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.meeting_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : Slice (Std.U8 × Std.U8))
  (s : Std.U8) (many : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, many1) => plan.meeting_loop.body pairs s iter1 many1)
    (iter, many)

/-- [moulin_majority_full::plan::meeting]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.meeting
  (pairs : Slice (Std.U8 × Std.U8)) (s : Std.U8) : Result Std.Usize := do
  let i := Slice.len pairs
  plan.meeting_loop { start := 0#usize, «end» := i } pairs s 0#usize

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::name]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.Plan.name_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (Std.U8 × Std.U8))
  (cheaters : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i1 =>
    let s ← lift (UScalar.cast .U8 i1)
    let b ← identify.lists cheaters s
    if b
    then
      let s1 := alloc.vec.Vec.deref v1
      let b1 ← identify.lists s1 s
      if b1
      then ok (cont (iter1, v1))
      else let v2 ← alloc.vec.Vec.push v1 s
           ok (cont (iter1, v2))
    else
      let s1 := alloc.vec.Vec.deref v
      let i2 ← plan.meeting s1 s
      if i2 > i
      then
        let s2 := alloc.vec.Vec.deref v1
        let b1 ← identify.lists s2 s
        if b1
        then ok (cont (iter1, v1))
        else let v2 ← alloc.vec.Vec.push v1 s
             ok (cont (iter1, v2))
      else ok (cont (iter1, v1))

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::name]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.Plan.name_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U8 × Std.U8))
  (cheaters : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v2) => plan.Plan.name_loop.body i v1 cheaters iter1 v2)
    (iter, v)

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::name]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.name
  (self : plan.Plan) (cheaters : Slice Std.U8) : Result plan.Plan := do
  let i ← self.n + 1#usize
  let v ←
    plan.Plan.name_loop { start := 1#usize, «end» := i } self.f self.identified
      self.pairs cheaters
  ok { self with identified := v }

/-- [moulin_majority_full::plan::has_pair]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.has_pair_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (low : Std.U8) (high : Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done false)
  | some k =>
    let (i, _) ← Slice.index_usize pairs k
    if i = low
    then
      let (_, i1) ← Slice.index_usize pairs k
      if i1 = high
      then ok (done true)
      else ok (cont iter1)
    else ok (cont iter1)

/-- [moulin_majority_full::plan::has_pair]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.has_pair_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : Slice (Std.U8 × Std.U8))
  (low : Std.U8) (high : Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => plan.has_pair_loop.body pairs low high iter1)
    iter

/-- [moulin_majority_full::plan::has_pair]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.has_pair
  (pairs : Slice (Std.U8 × Std.U8)) (low : Std.U8) (high : Std.U8) :
  Result Bool
  := do
  let i := Slice.len pairs
  plan.has_pair_loop { start := 0#usize, «end» := i } pairs low high

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::pair]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.Plan.pair_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (self : plan.Plan) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × plan.Plan) plan.Plan)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let (u, _) ← Slice.index_usize pairs k
    let (_, w) ← Slice.index_usize pairs k
    let low ← core.cmp.Ord.min.trait_default core.cmp.OrdU8 u w
    let high ← core.cmp.Ord.max.trait_default core.cmp.OrdU8 u w
    if u != w
    then
      let b ← plan.is_party self.n u
      if b
      then
        let b1 ← plan.is_party self.n w
        if b1
        then
          let s := alloc.vec.Vec.deref self.pairs
          let b2 ← plan.has_pair s low high
          if b2
          then ok (cont (iter1, self))
          else
            let v ← alloc.vec.Vec.push self.pairs (low, high)
            ok (cont (iter1, { self with pairs := v }))
        else ok (cont (iter1, self))
      else ok (cont (iter1, self))
    else ok (cont (iter1, self))

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::pair]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.Plan.pair_loop
  (iter : core.ops.range.Range Std.Usize) (self : plan.Plan)
  (pairs : Slice (Std.U8 × Std.U8)) :
  Result plan.Plan
  := do
  loop
    (fun (iter1, self1) => plan.Plan.pair_loop.body pairs iter1 self1)
    (iter, self)

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::pair]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.pair
  (self : plan.Plan) (pairs : Slice (Std.U8 × Std.U8)) : Result plan.Plan := do
  let i := Slice.len pairs
  plan.Plan.pair_loop { start := 0#usize, «end» := i } self pairs

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::note]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.note
  (self : plan.Plan) (finding : plan.Finding) : Result plan.Plan := do
  let before := alloc.vec.Vec.len self.identified
  let s := alloc.vec.Vec.deref finding.pairs
  let self1 ← plan.Plan.pair { self with failed := true } s
  let s1 := alloc.vec.Vec.deref finding.cheaters
  let self2 ← plan.Plan.name self1 s1
  let s2 := alloc.vec.Vec.deref finding.silent
  let self3 ← plan.Plan.silence self2 s2
  match finding.misfit with
  | none => ok self3
  | some misfit =>
    let s3 := alloc.vec.Vec.deref self3.identified
    let s4 := alloc.vec.Vec.deref self3.matched
    let verdict ← identify.identify misfit s3 s4 (¬ self3.wide)
    let s5 := alloc.vec.Vec.deref verdict.cheaters
    let v ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self3.identified s5
    if verdict.misfits
    then
      let i := alloc.vec.Vec.len v
      if i > before
      then ok { self3 with identified := v }
      else
        let b ← alloc.vec.Vec.is_empty Global verdict.suspects
        if b
        then
          if self3.wide
          then
            let b1 ← alloc.vec.Vec.is_empty Global self3.queue
            if b1
            then ok { self3 with identified := v, stuck := true }
            else
              let s6 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  self3.queue { start := 1#usize }
              let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
              ok { self3 with identified := v, queue := v1, stuck := false }
          else
            ok
              {
                self3
                  with
                  identified := v,
                  suspects := (alloc.vec.Vec.new Std.U8),
                  wide := true
              }
        else
          let s6 := alloc.vec.Vec.deref verdict.suspects
          let v1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self3.suspects
              s6
          ok { self3 with identified := v, suspects := v1 }
    else ok { self3 with identified := v }

/-- [moulin_majority_full::plan::both]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.both (pair : (Std.U8 × Std.U8)) : Result Std.U128 := do
  let (i, i1) := pair
  let i2 ← plan.bit i
  let i3 ← plan.bit i1
  ok (i2 ||| i3)

/-- [moulin_majority_full::plan::disjoint]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.disjoint_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (taken : Std.U128) (kept : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128 ×
    (alloc.vec.Vec (Std.U8 × Std.U8))) (alloc.vec.Vec (Std.U8 × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some k =>
    let p ← Slice.index_usize pairs k
    let i ← plan.both p
    let i1 ← lift (taken &&& i)
    if i1 = 0#u128
    then
      let p1 ← Slice.index_usize pairs k
      let i2 ← plan.both p1
      let taken1 ← lift (taken ||| i2)
      let p2 ← Slice.index_usize pairs k
      let kept1 ← alloc.vec.Vec.push kept p2
      ok (cont (iter1, taken1, kept1))
    else ok (cont (iter1, taken, kept))

/-- [moulin_majority_full::plan::disjoint]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.disjoint_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : Slice (Std.U8 × Std.U8))
  (taken : Std.U128) (kept : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, taken1, kept1) => plan.disjoint_loop.body pairs iter1 taken1
      kept1)
    (iter, taken, kept)

/-- [moulin_majority_full::plan::disjoint]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.disjoint
  (pairs : Slice (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  let i := Slice.len pairs
  plan.disjoint_loop { start := 0#usize, «end» := i } pairs 0#u128
    (alloc.vec.Vec.new (Std.U8 × Std.U8))

/-- [moulin_majority_full::plan::among]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.among_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (out : Std.U128)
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
    let p ← Slice.index_usize pairs k
    let i ← plan.both p
    let i1 ← lift (out &&& i)
    if i1 = 0#u128
    then
      let p1 ← Slice.index_usize pairs k
      let kept1 ← alloc.vec.Vec.push kept p1
      ok (cont (iter1, kept1))
    else ok (cont (iter1, kept))

/-- [moulin_majority_full::plan::among]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.among_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : Slice (Std.U8 × Std.U8))
  (out : Std.U128) (kept : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, kept1) => plan.among_loop.body pairs out iter1 kept1)
    (iter, kept)

/-- [moulin_majority_full::plan::among]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.among
  (pairs : Slice (Std.U8 × Std.U8)) (out : Std.U128) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  let i := Slice.len pairs
  plan.among_loop { start := 0#usize, «end» := i } pairs out (alloc.vec.Vec.new
    (Std.U8 × Std.U8))

/-- [moulin_majority_full::plan::count]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.count (b : Std.U128) : Result Std.Usize := do
  let i ← core.num.U128.count_ones b
  ok (UScalar.cast .Usize i)

/-- [moulin_majority_full::plan::partners_of]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.partners_of_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (partners : Array Std.U128 129#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    129#usize)) (Array Std.U128 129#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done partners)
  | some k =>
    let (u, _) ← Slice.index_usize pairs k
    let (_, w) ← Slice.index_usize pairs k
    let i ← plan.bit w
    let i1 ← lift (UScalar.cast .Usize u)
    let i2 ← Array.index_usize partners i1
    let i3 ← lift (i2 ||| i)
    let partners1 ← Array.update partners i1 i3
    let i4 ← plan.bit u
    let i5 ← lift (UScalar.cast .Usize w)
    let i6 ← Array.index_usize partners1 i5
    let i7 ← lift (i6 ||| i4)
    let a ← Array.update partners1 i5 i7
    ok (cont (iter1, a))

/-- [moulin_majority_full::plan::partners_of]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.partners_of_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : Slice (Std.U8 × Std.U8))
  (partners : Array Std.U128 129#usize) :
  Result (Array Std.U128 129#usize)
  := do
  loop
    (fun (iter1, partners1) => plan.partners_of_loop.body pairs iter1
      partners1)
    (iter, partners)

/-- [moulin_majority_full::plan::partners_of]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.partners_of
  (pairs : Slice (Std.U8 × Std.U8)) : Result (Array Std.U128 129#usize) := do
  let partners := Array.repeat 129#usize 0#u128
  let i := Slice.len pairs
  plan.partners_of_loop { start := 0#usize, «end» := i } pairs partners

/-- [moulin_majority_full::plan::cycle_cover]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.cycle_cover_loop.body
  (partners : Array Std.U128 129#usize) (left : Std.U128) (cycle : Std.U128)
  (taken : Std.U128) («at» : Std.U8) (length : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.U128 × Std.U8 × Std.Usize) (Std.U128 ×
    Std.U128 × Std.Usize))
  := do
  if «at» != 0#u8
  then
    let i ← plan.bit «at»
    let cycle1 ← lift (cycle ||| i)
    let i1 ← length % 2#usize
    let taken1 ←
      if i1 = 1#usize
      then do
           let i2 ← plan.bit «at»
           ok (taken ||| i2)
      else ok taken
    let length1 ← length + 1#usize
    let i2 ← lift (UScalar.cast .Usize «at»)
    let i3 ← Array.index_usize partners i2
    let i4 ← lift (i3 &&& left)
    let i5 ← lift (~~~ cycle1)
    let i6 ← lift (i4 &&& i5)
    let at1 ← plan.first i6
    ok (cont (cycle1, taken1, at1, length1))
  else ok (done (cycle, taken, length))

/-- [moulin_majority_full::plan::cycle_cover]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.cycle_cover_loop
  (partners : Array Std.U128 129#usize) (left : Std.U128) (cycle : Std.U128)
  (taken : Std.U128) («at» : Std.U8) (length : Std.Usize) :
  Result (Std.U128 × Std.U128 × Std.Usize)
  := do
  loop
    (fun (cycle1, taken1, at1, length1) => plan.cycle_cover_loop.body partners
      left cycle1 taken1 at1 length1)
    (cycle, taken, «at», length)

/-- [moulin_majority_full::plan::cycle_cover]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.cycle_cover
  (partners : Array Std.U128 129#usize) (left : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  let «at» ← plan.first left
  let (cycle, taken, length) ←
    plan.cycle_cover_loop partners left 0#u128 0#u128 «at» 0#usize
  let i ← length % 2#usize
  if i = 1#usize
  then
    let i1 ← plan.first left
    let i2 ← plan.bit i1
    let taken1 ← lift (taken ||| i2)
    ok (cycle, taken1)
  else ok (cycle, taken)

/-- [moulin_majority_full::plan::cycles_cover]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.cycles_cover_loop.body
  (partners : Array Std.U128 129#usize) (cover : Std.U128) (left : Std.U128) :
  Result (ControlFlow (Std.U128 × Std.U128) Std.U128)
  := do
  if left != 0#u128
  then
    let (cycle, taken) ← plan.cycle_cover partners left
    let i ← lift (~~~ cycle)
    let left1 ← lift (left &&& i)
    let cover1 ← lift (cover ||| taken)
    ok (cont (cover1, left1))
  else ok (done cover)

/-- [moulin_majority_full::plan::cycles_cover]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.cycles_cover_loop
  (partners : Array Std.U128 129#usize) (cover : Std.U128) (left : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (cover1, left1) => plan.cycles_cover_loop.body partners cover1 left1)
    (cover, left)

/-- [moulin_majority_full::plan::cycles_cover]:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.cycles_cover
  (partners : Array Std.U128 129#usize) (rest : Std.U128) :
  Result Std.U128
  := do
  plan.cycles_cover_loop partners 0#u128 rest

/-- [moulin_majority_full::plan::greedy_matching]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.greedy_matching_loop.body
  (partners : Array Std.U128 129#usize) (free : Std.U128) (size : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.Usize) Std.Usize)
  := do
  if free != 0#u128
  then
    let s ← plan.first free
    let i ← plan.bit s
    let i1 ← lift (~~~ i)
    let free1 ← lift (free &&& i1)
    let i2 ← lift (UScalar.cast .Usize s)
    let i3 ← Array.index_usize partners i2
    let i4 ← lift (i3 &&& free1)
    let p ← plan.first i4
    if p != 0#u8
    then
      let i5 ← plan.bit p
      let i6 ← lift (~~~ i5)
      let free2 ← lift (free1 &&& i6)
      let size1 ← size + 1#usize
      ok (cont (free2, size1))
    else ok (cont (free1, size))
  else ok (done size)

/-- [moulin_majority_full::plan::greedy_matching]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.greedy_matching_loop
  (partners : Array Std.U128 129#usize) (free : Std.U128) (size : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (free1, size1) => plan.greedy_matching_loop.body partners free1 size1)
    (free, size)

/-- [moulin_majority_full::plan::greedy_matching]:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.greedy_matching
  (partners : Array Std.U128 129#usize) (rest : Std.U128) :
  Result Std.Usize
  := do
  plan.greedy_matching_loop partners rest 0#usize

/-- [moulin_majority_full::plan::busiest]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.busiest_loop.body
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (left : Std.U128)
  (most : Std.U8) (top : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.U8 × Std.Usize) Std.U8)
  := do
  if left != 0#u128
  then
    let s ← plan.first left
    let i ← plan.bit s
    let i1 ← lift (~~~ i)
    let left1 ← lift (left &&& i1)
    let i2 ← lift (UScalar.cast .Usize s)
    let i3 ← Array.index_usize partners i2
    let i4 ← lift (i3 &&& rest)
    let degree ← plan.count i4
    if degree > top
    then ok (cont (left1, s, degree))
    else ok (cont (left1, most, top))
  else ok (done most)

/-- [moulin_majority_full::plan::busiest]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.busiest_loop
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (left : Std.U128)
  (most : Std.U8) (top : Std.Usize) :
  Result Std.U8
  := do
  loop
    (fun (left1, most1, top1) => plan.busiest_loop.body partners rest left1
      most1 top1)
    (left, most, top)

/-- [moulin_majority_full::plan::busiest]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.busiest
  (partners : Array Std.U128 129#usize) (rest : Std.U128) : Result Std.U8 := do
  let most ← plan.first rest
  plan.busiest_loop partners rest rest most 0#usize

/-- [moulin_majority_full::plan::scanned]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.scanned_loop.body
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128)
  (next : Std.U128) :
  Result (ControlFlow (Std.U128 × Std.U128 × Std.U128) (Std.U128 × Std.U128))
  := do
  let i ← lift (next &&& rest)
  if i != 0#u128
  then
    let i1 ← lift (next &&& rest)
    let s ← plan.first i1
    let i2 ← plan.bit s
    let i3 ← lift (~~~ i2)
    let next1 ← lift (next &&& i3)
    let i4 ← lift (UScalar.cast .Usize s)
    let i5 ← Array.index_usize partners i4
    let around ← lift (i5 &&& rest)
    let i6 ← plan.count around
    if i6 <= 1#usize
    then
      let cover1 ← lift (cover ||| around)
      let i7 ← plan.bit s
      let i8 ← lift (around ||| i7)
      let i9 ← lift (~~~ i8)
      let rest1 ← lift (rest &&& i9)
      ok (cont (rest1, cover1, next1))
    else ok (cont (rest, cover, next1))
  else ok (done (rest, cover))

/-- [moulin_majority_full::plan::scanned]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.scanned_loop
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128)
  (next : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  loop
    (fun (rest1, cover1, next1) => plan.scanned_loop.body partners rest1 cover1
      next1)
    (rest, cover, next)

/-- [moulin_majority_full::plan::scanned]:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.scanned
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  plan.scanned_loop partners rest cover rest

/-- [moulin_majority_full::plan::reduced]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.reduced_loop.body
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128) :
  Result (ControlFlow (Std.U128 × Std.U128) (Std.U128 × Std.U128))
  := do
  let (left, more) ← plan.scanned partners rest cover
  if left = rest
  then ok (done (rest, cover))
  else ok (cont (left, more))

/-- [moulin_majority_full::plan::reduced]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.reduced_loop
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  loop
    (fun (rest1, cover1) => plan.reduced_loop.body partners rest1 cover1)
    (rest, cover)

/-- [moulin_majority_full::plan::reduced]:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.reduced
  (partners : Array Std.U128 129#usize) (rest : Std.U128) (cover : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  plan.reduced_loop partners rest cover

/-- [moulin_majority_full::plan::visit]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.visit
  (partners : Array Std.U128 129#usize)
  (stack : alloc.vec.Vec (Std.U128 × Std.U128)) (best : plan.Best) :
  Result ((alloc.vec.Vec (Std.U128 × Std.U128)) × plan.Best)
  := do
  let i := alloc.vec.Vec.len stack
  let top ← i - 1#usize
  let (rest, cover) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U128 ×
      Std.U128)) stack top
  let stack1 ← alloc.vec.Vec.truncate Global stack top
  let (rest1, cover1) ← plan.reduced partners rest cover
  let i1 ← plan.count cover1
  let i2 ← plan.greedy_matching partners rest1
  let i3 ← i1 + i2
  if i3 >= best.limit
  then ok (stack1, best)
  else
    let most ← plan.busiest partners rest1
    let i4 ← lift (UScalar.cast .Usize most)
    let i5 ← Array.index_usize partners i4
    let around ← lift (i5 &&& rest1)
    let i6 ← plan.count around
    if i6 > 2#usize
    then
      let i7 ← plan.bit most
      let i8 ← lift (around ||| i7)
      let i9 ← lift (~~~ i8)
      let i10 ← lift (rest1 &&& i9)
      let i11 ← lift (cover1 ||| around)
      let stack2 ← alloc.vec.Vec.push stack1 (i10, i11)
      let i12 ← plan.bit most
      let i13 ← lift (~~~ i12)
      let i14 ← lift (rest1 &&& i13)
      let i15 ← plan.bit most
      let i16 ← lift (cover1 ||| i15)
      let stack3 ← alloc.vec.Vec.push stack2 (i14, i16)
      ok (stack3, best)
    else
      let i7 ← plan.cycles_cover partners rest1
      let whole ← lift (cover1 ||| i7)
      let i8 ← plan.count whole
      if i8 < best.limit
      then
        let i9 ← plan.count whole
        ok (stack1, { cover := whole, found := true, limit := i9 })
      else ok (stack1, best)

/-- [moulin_majority_full::plan::ends]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.ends_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (b : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some k =>
    let p ← Slice.index_usize pairs k
    let i ← plan.both p
    let b1 ← lift (b ||| i)
    ok (cont (iter1, b1))

/-- [moulin_majority_full::plan::ends]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.ends_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : Slice (Std.U8 × Std.U8))
  (b : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, b1) => plan.ends_loop.body pairs iter1 b1)
    (iter, b)

/-- [moulin_majority_full::plan::ends]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.ends (pairs : Slice (Std.U8 × Std.U8)) : Result Std.U128 := do
  let i := Slice.len pairs
  plan.ends_loop { start := 0#usize, «end» := i } pairs 0#u128

/-- [moulin_majority_full::plan::cover_within]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.cover_within_loop.body
  (partners : Array Std.U128 129#usize) (work : Std.Usize) (least : Bool)
  (best : plan.Best) (stack : alloc.vec.Vec (Std.U128 × Std.U128)) :
  Result (ControlFlow (Std.Usize × Bool × plan.Best × (alloc.vec.Vec (Std.U128
    × Std.U128))) (plan.Cover × Std.Usize))
  := do
  let b ← alloc.vec.Vec.is_empty Global stack
  if b
  then
    if best.found
    then ok (done (plan.Cover.Found best.cover, work))
    else ok (done (plan.Cover.Over, work))
  else
    if least
    then
      if work = 0#usize
      then ok (done (plan.Cover.Unknown, work))
      else
        let work1 ← work - 1#usize
        let (stack1, best1) ← plan.visit partners stack best
        ok (cont (work1, true, best1, stack1))
    else
      if best.found
      then ok (done (plan.Cover.Found best.cover, work))
      else
        if work = 0#usize
        then ok (done (plan.Cover.Unknown, work))
        else
          let work1 ← work - 1#usize
          let (stack1, best1) ← plan.visit partners stack best
          ok (cont (work1, false, best1, stack1))

/-- [moulin_majority_full::plan::cover_within]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.cover_within_loop
  (work : Std.Usize) (least : Bool) (partners : Array Std.U128 129#usize)
  (best : plan.Best) (stack : alloc.vec.Vec (Std.U128 × Std.U128)) :
  Result (plan.Cover × Std.Usize)
  := do
  loop
    (fun (work1, least1, best1, stack1) => plan.cover_within_loop.body partners
      work1 least1 best1 stack1)
    (work, least, best, stack)

/-- [moulin_majority_full::plan::cover_within]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.cover_within
  (pairs : Slice (Std.U8 × Std.U8)) (budget : Std.Usize) (work : Std.Usize)
  (least : Bool) :
  Result (plan.Cover × Std.Usize)
  := do
  let partners ← plan.partners_of pairs
  let i ← budget + 1#usize
  let i1 ← plan.ends pairs
  let stack ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (Std.U128 × Std.U128)) (i1, 0#u128)
  plan.cover_within_loop work least partners
    { cover := 0#u128, found := false, limit := i } stack

/-- [moulin_majority_full::plan::least_cover]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.least_cover
  (pairs : Slice (Std.U8 × Std.U8)) (budget : Std.Usize) (work : Std.Usize) :
  Result (plan.Cover × Std.Usize)
  := do
  plan.cover_within pairs budget work true

/-- [moulin_majority_full::plan::widest]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.widest_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (listed : Slice (Std.U8 × Std.U8))
  (places : Std.Usize) (work : Std.Usize) (j : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) (Std.Usize × plan.Cover ×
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
      let i1 ← plan.ends s
      let v ← plan.among pairs i1
      let s1 := alloc.vec.Vec.deref v
      let i2 ← 2#usize * j1
      let i3 ← places - i2
      let (c, work1) ← plan.least_cover s1 i3 work
      match c with
      | plan.Cover.Found _ => ok (done (j1, c, work1))
      | plan.Cover.Over => ok (cont (work1, j1))
      | plan.Cover.Unknown => ok (done (j1, plan.Cover.Unknown, work1))
    else ok (cont (work, j1))
  else ok (done (0#usize, plan.Cover.Over, work))

/-- [moulin_majority_full::plan::widest]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.widest_loop
  (pairs : Slice (Std.U8 × Std.U8)) (listed : Slice (Std.U8 × Std.U8))
  (places : Std.Usize) (work : Std.Usize) (j : Std.Usize) :
  Result (Std.Usize × plan.Cover × Std.Usize)
  := do
  loop
    (fun (work1, j1) => plan.widest_loop.body pairs listed places work1 j1)
    (work, j)

/-- [moulin_majority_full::plan::widest]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.widest
  (pairs : Slice (Std.U8 × Std.U8)) (listed : Slice (Std.U8 × Std.U8))
  (places : Std.Usize) (work : Std.Usize) :
  Result ((Std.Usize × plan.Cover) × Std.Usize)
  := do
  let i := Slice.len listed
  let j ← i + 1#usize
  let (i1, c, work1) ← plan.widest_loop pairs listed places work j
  ok ((i1, c), work1)

/-- [moulin_majority_full::plan::leave]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.leave_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (queue : Slice Std.U8) (spare : Std.Usize)
  (out : Std.U128) (work : Std.Usize) (k : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.Usize × Std.Usize) ((Option Std.U128) ×
    Std.Usize))
  := do
  if k > 0#usize
  then
    let k1 ← k - 1#usize
    let i ← Slice.index_usize queue k1
    let i1 ← plan.bit i
    let more ← lift (out ||| i1)
    let i2 ← plan.count more
    let o ← lift (Usize.checked_sub spare i2)
    match o with
    | none => ok (done (some out, work))
    | some places =>
      let v ← plan.among pairs more
      let s := alloc.vec.Vec.deref v
      let (c, work1) ← plan.cover_within s places work false
      match c with
      | plan.Cover.Found _ => ok (cont (more, work1, k1))
      | plan.Cover.Over => ok (done (some out, work1))
      | plan.Cover.Unknown => ok (done (none, work1))
  else ok (done (some out, work))

/-- [moulin_majority_full::plan::leave]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.leave_loop
  (pairs : Slice (Std.U8 × Std.U8)) (queue : Slice Std.U8) (spare : Std.Usize)
  (out : Std.U128) (work : Std.Usize) (k : Std.Usize) :
  Result ((Option Std.U128) × Std.Usize)
  := do
  loop
    (fun (out1, work1, k1) => plan.leave_loop.body pairs queue spare out1 work1
      k1)
    (out, work, k)

/-- [moulin_majority_full::plan::leave]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.leave
  (pairs : Slice (Std.U8 × Std.U8)) (queue : Slice Std.U8) (spare : Std.Usize)
  (out : Std.U128) (work : Std.Usize) :
  Result ((Option Std.U128) × Std.Usize)
  := do
  let k := Slice.len queue
  plan.leave_loop pairs queue spare out work k

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::stop]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.stop
  (self : plan.Plan) : Result ((Option plan.Pick) × plan.Plan) := do
  ok (none, { self with bounded := true })

/-- [moulin_majority_full::plan::augment]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.augment_loop.body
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

/-- [moulin_majority_full::plan::augment]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.augment_loop
  («from» : Array Std.U8 129#usize) (mate_out : Array Std.U8 129#usize)
  (mate_in : Array Std.U8 129#usize) (p : Std.U8) :
  Result ((Array Std.U8 129#usize) × (Array Std.U8 129#usize))
  := do
  loop
    (fun (mate_out1, mate_in1, p1) => plan.augment_loop.body «from» mate_out1
      mate_in1 p1)
    (mate_out, mate_in, p)

/-- [moulin_majority_full::plan::augment]:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.augment
  («from» : Array Std.U8 129#usize) (free : Std.U8)
  (mate_out : Array Std.U8 129#usize) (mate_in : Array Std.U8 129#usize) :
  Result ((Array Std.U8 129#usize) × (Array Std.U8 129#usize))
  := do
  plan.augment_loop «from» mate_out mate_in free

/-- [moulin_majority_full::plan::path]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.path_loop.body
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
    let p ← plan.first i4
    if p = 0#u8
    then let head1 ← head + 1#usize
         ok (cont («from», seen, queue, head1))
    else
      let i5 ← plan.bit p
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

/-- [moulin_majority_full::plan::path]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.path_loop
  (outside : Array Std.U128 129#usize) (mate_out : Array Std.U8 129#usize)
  («from» : Array Std.U8 129#usize) (seen : Std.U128)
  (queue : alloc.vec.Vec Std.U8) (head : Std.Usize) :
  Result ((Array Std.U8 129#usize) × Std.U8)
  := do
  loop
    (fun (from1, seen1, queue1, head1) => plan.path_loop.body outside mate_out
      from1 seen1 queue1 head1)
    («from», seen, queue, head)

/-- [moulin_majority_full::plan::path]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.path
  (outside : Array Std.U128 129#usize) (mate_out : Array Std.U8 129#usize)
  (s : Std.U8) :
  Result ((Array Std.U8 129#usize) × Std.U8)
  := do
  let «from» := Array.repeat 129#usize 0#u8
  let queue ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) s
  plan.path_loop outside mate_out «from» 0#u128 queue 0#usize

/-- [moulin_majority_full::plan::outward]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.outward_loop.body
  (cover : Std.U128) (pairs : Slice (Std.U8 × Std.U8))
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
    let (u, _) ← Slice.index_usize pairs k
    let (_, w) ← Slice.index_usize pairs k
    let i ← plan.bit u
    let i1 ← lift (cover &&& i)
    if i1 != 0#u128
    then
      let i2 ← plan.bit w
      let i3 ← lift (cover &&& i2)
      if i3 = 0#u128
      then
        let i4 ← plan.bit w
        let i5 ← lift (UScalar.cast .Usize u)
        let i6 ← Array.index_usize outside i5
        let i7 ← lift (i6 ||| i4)
        let a ← Array.update outside i5 i7
        ok (cont (iter1, a))
      else
        let i4 ← plan.bit w
        let i5 ← lift (cover &&& i4)
        if i5 != 0#u128
        then
          let i6 ← plan.bit u
          let i7 ← lift (cover &&& i6)
          if i7 = 0#u128
          then
            let i8 ← plan.bit u
            let i9 ← lift (UScalar.cast .Usize w)
            let i10 ← Array.index_usize outside i9
            let i11 ← lift (i10 ||| i8)
            let a ← Array.update outside i9 i11
            ok (cont (iter1, a))
          else ok (cont (iter1, outside))
        else ok (cont (iter1, outside))
    else
      let i2 ← plan.bit w
      let i3 ← lift (cover &&& i2)
      if i3 != 0#u128
      then
        let i4 ← plan.bit u
        let i5 ← lift (cover &&& i4)
        if i5 = 0#u128
        then
          let i6 ← plan.bit u
          let i7 ← lift (UScalar.cast .Usize w)
          let i8 ← Array.index_usize outside i7
          let i9 ← lift (i8 ||| i6)
          let a ← Array.update outside i7 i9
          ok (cont (iter1, a))
        else ok (cont (iter1, outside))
      else ok (cont (iter1, outside))

/-- [moulin_majority_full::plan::outward]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.outward_loop
  (iter : core.ops.range.Range Std.Usize) (cover : Std.U128)
  (pairs : Slice (Std.U8 × Std.U8)) (outside : Array Std.U128 129#usize) :
  Result (Array Std.U128 129#usize)
  := do
  loop
    (fun (iter1, outside1) => plan.outward_loop.body cover pairs iter1
      outside1)
    (iter, outside)

/-- [moulin_majority_full::plan::outward]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.outward
  (cover : Std.U128) (pairs : Slice (Std.U8 × Std.U8)) :
  Result (Array Std.U128 129#usize)
  := do
  let outside := Array.repeat 129#usize 0#u128
  let i := Slice.len pairs
  plan.outward_loop { start := 0#usize, «end» := i } cover pairs outside

/-- [moulin_majority_full::plan::matching]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.matching_loop0.body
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
    let («from», free) ← plan.path outside mate_out i
    let (mate_out1, mate_in1) ← plan.augment «from» free mate_out mate_in
    ok (cont (iter1, mate_out1, mate_in1))

/-- [moulin_majority_full::plan::matching]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.matching_loop0
  (iter : core.ops.range.Range Std.Usize) (lone : alloc.vec.Vec Std.U8)
  (outside : Array Std.U128 129#usize) (mate_out : Array Std.U8 129#usize)
  (mate_in : Array Std.U8 129#usize) :
  Result (Array Std.U8 129#usize)
  := do
  loop
    (fun (iter1, mate_out1, mate_in1) => plan.matching_loop0.body lone outside
      iter1 mate_out1 mate_in1)
    (iter, mate_out, mate_in)

/-- [moulin_majority_full::plan::matching]: loop body 1:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.matching_loop1.body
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

/-- [moulin_majority_full::plan::matching]: loop 1:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.matching_loop1
  (iter : core.ops.range.Range Std.Usize)
  (matched : alloc.vec.Vec (Std.U8 × Std.U8)) (lone : alloc.vec.Vec Std.U8)
  (mate_in : Array Std.U8 129#usize) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, matched1) => plan.matching_loop1.body lone mate_in iter1
      matched1)
    (iter, matched)

/-- [moulin_majority_full::plan::matching]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.matching
  (cover : Std.U128) (pairs : Slice (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  let i ← lift (~~~ cover)
  let v ← plan.among pairs i
  let s := alloc.vec.Vec.deref v
  let matched ← plan.disjoint s
  let s1 := alloc.vec.Vec.deref matched
  let i1 ← plan.ends s1
  let i2 ← lift (~~~ i1)
  let i3 ← lift (cover &&& i2)
  let lone ← plan.parties i3
  let outside ← plan.outward cover pairs
  let mate_out := Array.repeat 129#usize 0#u8
  let mate_in := Array.repeat 129#usize 0#u8
  let i4 := alloc.vec.Vec.len lone
  let mate_in1 ←
    plan.matching_loop0 { start := 0#usize, «end» := i4 } lone outside mate_out
      mate_in
  let i5 := alloc.vec.Vec.len lone
  plan.matching_loop1 { start := 0#usize, «end» := i5 } matched lone mate_in1

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::take]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.Plan.take_loop.body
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
    let i2 ← plan.bit i1
    let i3 ← lift (gone &&& i2)
    if i3 = 0#u128
    then
      let i4 ← lift (UScalar.cast .U8 i)
      let parties1 ← alloc.vec.Vec.push parties i4
      ok (cont (iter1, parties1))
    else ok (cont (iter1, parties))

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::take]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.Plan.take_loop
  (iter : core.ops.range.Range Std.Usize) (gone : Std.U128)
  (parties : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, parties1) => plan.Plan.take_loop.body gone iter1 parties1)
    (iter, parties)

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::take]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.take
  (self : plan.Plan) (out : Std.U128) (whole : Slice (Std.U8 × Std.U8))
  (cover : Std.U128) (pairs : Slice (Std.U8 × Std.U8)) :
  Result (plan.Pick × plan.Plan)
  := do
  let v ← alloc.slice.Slice.to_vec (BuiltinClone (Std.U8 × Std.U8)) whole
  let i ← plan.ends whole
  let v1 ← plan.among pairs i
  let s := alloc.vec.Vec.deref v1
  let v2 ← plan.matching cover s
  let s1 := alloc.vec.Vec.deref v2
  let v3 ←
    alloc.vec.Vec.extend_from_slice (BuiltinClone (Std.U8 × Std.U8)) v s1
  let i1 ← lift (out ||| cover)
  let i2 ← plan.ends whole
  let gone ← lift (i1 ||| i2)
  let i3 ← self.n + 1#usize
  let parties ←
    plan.Plan.take_loop { start := 1#usize, «end» := i3 } gone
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
         attempts := plan.ATTEMPTS_AFTER_A_FAILURE,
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

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::pick_once]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.pick_once
  (self : plan.Plan) : Result ((Option plan.Pick) × plan.Plan) := do
  let s := alloc.vec.Vec.deref self.identified
  let i ← plan.set s
  let s1 := alloc.vec.Vec.deref self.queue
  let i1 ← plan.set s1
  let i2 ← lift (i ||| i1)
  let s2 := alloc.vec.Vec.deref self.suspects
  let i3 ← plan.set s2
  let marked ← lift (i2 ||| i3)
  let i4 ← plan.count marked
  let s3 := alloc.vec.Vec.deref self.pairs
  let v ← plan.among s3 marked
  let s4 := alloc.vec.Vec.deref v
  let v1 ← plan.disjoint s4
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
      let i6 := alloc.vec.Vec.len self.identified
      let i7 ← 2#usize * i6
      ok (i7 < self.f)
    else ok false
  let spare ← self.n - self.t
  let s5 := alloc.vec.Vec.deref self.identified
  let i6 ← plan.set s5
  let s6 := alloc.vec.Vec.deref v2
  let i7 ← plan.set s6
  let out ← lift (i6 ||| i7)
  let s7 := alloc.vec.Vec.deref self.pairs
  let s8 := alloc.vec.Vec.deref self.queue
  let (o, work) ← plan.leave s7 s8 spare out self.work
  match o with
  | none =>
    plan.Plan.stop { self with suspects := v2, wide := b2, bounded := false }
  | some out1 =>
    if self.stuck
    then ok (none, { self with suspects := v2, wide := b2, bounded := false })
    else
      let s9 := alloc.vec.Vec.deref self.pairs
      let pairs ← plan.among s9 out1
      let s10 := alloc.vec.Vec.deref pairs
      let listed ← plan.disjoint s10
      let s11 := alloc.vec.Vec.deref pairs
      let s12 := alloc.vec.Vec.deref listed
      let i8 ← plan.count out1
      let o1 ← lift (Usize.checked_sub spare i8)
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let ((j, cover), _) ← plan.widest s11 s12 val work
        match cover with
        | plan.Cover.Found cover1 =>
          let s13 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              (Std.U8 × Std.U8)) listed { «end» := j }
          let s14 := alloc.vec.Vec.deref pairs
          let (p, self1) ←
            plan.Plan.take
              { self with suspects := v2, wide := b2, bounded := false } out1
              s13 cover1 s14
          ok (some p, self1)
        | plan.Cover.Over =>
          ok (none, { self with suspects := v2, wide := b2, bounded := false })
        | plan.Cover.Unknown =>
          plan.Plan.stop
            { self with suspects := v2, wide := b2, bounded := false }
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o2 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            plan.Pick residual
        ok (o2, { self with suspects := v2, wide := b2, bounded := false })

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::pick]: loop body 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.plan.Plan.pick_loop.body
  (self : plan.Plan) (settled : Std.U128) :
  Result (ControlFlow (plan.Plan × Std.U128) ((Option plan.Pick) × plan.Plan))
  := do
  let (o, self1) ← plan.Plan.pick_once self
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (v, _, _) ← plan.Plan.widen self1 val
    let s := alloc.vec.Vec.deref v
    let i ← plan.set s
    let i1 ← lift (~~~ settled)
    let absent ← lift (i &&& i1)
    if absent = 0#u128
    then ok (done (some val, self1))
    else
      let v1 ← plan.parties absent
      let self2 ←
        plan.Plan.note self1
          {
            cheaters := (alloc.vec.Vec.new Std.U8),
            pairs := (alloc.vec.Vec.new (Std.U8 × Std.U8)),
            silent := v1,
            misfit := none
          }
      let settled1 ← lift (settled ||| absent)
      ok (cont (self2, settled1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        plan.Pick residual
    ok (done (o1, self1))

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::pick]: loop 0:
    Source: 'moulin/majority-full/src/plan.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.plan.Plan.pick_loop
  (self : plan.Plan) (settled : Std.U128) :
  Result ((Option plan.Pick) × plan.Plan)
  := do
  loop
    (fun (self1, settled1) => plan.Plan.pick_loop.body self1 settled1)
    (self, settled)

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::pick]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.pick
  (self : plan.Plan) (linked : Slice Std.U8) :
  Result ((Option plan.Pick) × plan.Plan)
  := do
  let settled ← plan.set linked
  plan.Plan.pick_loop self settled

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::signed]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.signed (self : plan.Plan) : Result plan.Plan := do
  ok { self with failed := false }

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::identified]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.impl.identified (self : plan.Plan) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.identified)

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::pairs]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.impl.pairs
  (self : plan.Plan) : Result (Slice (Std.U8 × Std.U8)) := do
  ok (alloc.vec.Vec.deref self.pairs)

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::queue]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.impl.queue (self : plan.Plan) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.queue)

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::suspects]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.impl.suspects (self : plan.Plan) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.suspects)

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::wide]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.impl.wide (self : plan.Plan) : Result Bool := do
  ok self.wide

/-- [moulin_majority_full::plan::{moulin_majority_full::plan::Plan}::bounded]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Plan.impl.bounded (self : plan.Plan) : Result Bool := do
  ok self.bounded

/-- [moulin_majority_full::plan::{impl core::clone::Clone for moulin_majority_full::plan::Cover}::clone]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Cover.Insts.CoreCloneClone.clone
  (self : plan.Cover) : Result plan.Cover := do
  ok self

/-- Trait implementation: [moulin_majority_full::plan::{impl core::clone::Clone for moulin_majority_full::plan::Cover}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Cover.Insts.CoreCloneClone : core.clone.Clone plan.Cover := {
  clone := plan.Cover.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::plan::{impl core::marker::Copy for moulin_majority_full::plan::Cover}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Cover.Insts.CoreMarkerCopy : core.marker.Copy plan.Cover := {
  cloneInst := plan.Cover.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::plan::{impl core::marker::StructuralPartialEq for moulin_majority_full::plan::Cover}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Cover.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq plan.Cover := {
}

/-- [moulin_majority_full::plan::{impl core::cmp::PartialEq<moulin_majority_full::plan::Cover> for moulin_majority_full::plan::Cover}::eq]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Cover.Insts.CoreCmpPartialEqCover.eq
  (self : plan.Cover) (other : plan.Cover) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | plan.Cover.Found __self_0 =>
      match other with
      | plan.Cover.Found __arg1_0 =>
        lift (core.cmp.impls.PartialEqU128.eq __self_0 __arg1_0)
      | plan.Cover.Over => ok true
      | plan.Cover.Unknown => ok true
    | plan.Cover.Over => ok true
    | plan.Cover.Unknown => ok true
  else ok false

/-- Trait implementation: [moulin_majority_full::plan::{impl core::cmp::PartialEq<moulin_majority_full::plan::Cover> for moulin_majority_full::plan::Cover}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
impl_def plan.Cover.Insts.CoreCmpPartialEqCover : core.cmp.PartialEq plan.Cover
  plan.Cover := {
  eq := plan.Cover.Insts.CoreCmpPartialEqCover.eq
  ne := core.cmp.PartialEq.ne.trait_default
    plan.Cover.Insts.CoreCmpPartialEqCover
}

/-- [moulin_majority_full::plan::{impl core::cmp::Eq for moulin_majority_full::plan::Cover}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/plan.rs' -/
def _root_.moulin_majority_full.plan.Cover.Insts.CoreCmpEq.assert_fields_are_eq
  (self : plan.Cover) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::plan::{impl core::cmp::Eq for moulin_majority_full::plan::Cover}]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[reducible]
def _root_.moulin_majority_full.plan.Cover.Insts.CoreCmpEq : core.cmp.Eq plan.Cover := {
  partialEqInst := plan.Cover.Insts.CoreCmpPartialEqCover
  assert_fields_are_eq := plan.Cover.Insts.CoreCmpEq.assert_fields_are_eq
}

end moulin_majority_full
