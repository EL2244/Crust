-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.Ahead
import Rust.FrazilRobust.Funs.Case
import Rust.FrazilRobust.Funs.CoreSrcArrayEquality
import Rust.FrazilRobust.Funs.Holder
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.List
import Rust.FrazilRobust.Funs.Rule
import Rust.FrazilRobust.Funs.Stock
import Rust.FrazilRobust.Funs.Story
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.OptionAsDeref
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::party::MOST_HELD]
    Source: 'frazil-robust/src/party.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.party.MOST_HELD : Std.Usize := 64#usize

/-- [frazil_robust::party::STACK]
    Source: 'frazil-robust/src/party.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.party.STACK : Result Std.Usize := 1#usize <<< 19#i32

/-- [frazil_robust::party::BRIEF]
    Source: 'frazil-robust/src/party.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.party.BRIEF : Result Std.Usize := 1#usize <<< 12#i32

/-- [frazil_robust::party::NONE]
    Source: 'frazil-robust/src/party.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.party.NONE : Std.Usize := core.num.Usize.MAX

/-- [frazil_robust::party::SHORT]
    Source: 'frazil-robust/src/party.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.party.SHORT : Std.Usize := 10#usize

/-- [frazil_robust::party::{frazil_robust::party::Approval}::new]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Approval.new
  (group : frazil.key.Group) (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option party.Approval)
  := do
  let a ← frazil.key.Group.impl.tr group
  let o ← mldsa.hash.mu a ctx message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a1 ← frazil.key.Group.impl.tr group
    ok (some { key := (group.kid, a1), mu := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      party.Approval residual

/-- [frazil_robust::party::{impl core::clone::Clone for frazil_robust::party::Used}::clone]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Used.Insts.CoreCloneClone.clone
  (self : party.Used) : Result party.Used := do
  ok self

/-- Trait implementation: [frazil_robust::party::{impl core::clone::Clone for frazil_robust::party::Used}]
    Source: 'frazil-robust/src/party.rs' -/
@[reducible]
def _root_.frazil_robust.party.Used.Insts.CoreCloneClone : core.clone.Clone party.Used := {
  clone := party.Used.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::party::{impl core::marker::Copy for frazil_robust::party::Used}]
    Source: 'frazil-robust/src/party.rs' -/
@[reducible]
def _root_.frazil_robust.party.Used.Insts.CoreMarkerCopy : core.marker.Copy party.Used := {
  cloneInst := party.Used.Insts.CoreCloneClone
}

/-- [frazil_robust::party::{impl core::default::Default for frazil_robust::party::Used}::default]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Used.Insts.CoreDefaultDefault.default : Result party.Used := do
  ok
    {
      batches := (core.default.DefaultU64.default),
      attempts := (core.default.DefaultU64.default),
      lists := (core.default.DefaultU64.default),
      served := (core.default.DefaultU64.default)
    }

/-- Trait implementation: [frazil_robust::party::{impl core::default::Default for frazil_robust::party::Used}]
    Source: 'frazil-robust/src/party.rs' -/
@[reducible]
def _root_.frazil_robust.party.Used.Insts.CoreDefaultDefault : core.default.Default party.Used := {
  default := party.Used.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [frazil_robust::party::{impl core::marker::StructuralPartialEq for frazil_robust::party::Used}]
    Source: 'frazil-robust/src/party.rs' -/
@[reducible]
def _root_.frazil_robust.party.Used.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq party.Used := {
}

/-- [frazil_robust::party::{impl core::cmp::PartialEq<frazil_robust::party::Used> for frazil_robust::party::Used}::eq]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Used.Insts.CoreCmpPartialEqUsed.eq
  (self : party.Used) (other : party.Used) : Result Bool := do
  if self.batches = other.batches
  then
    if self.attempts = other.attempts
    then
      if self.lists = other.lists
      then ok (self.served = other.served)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil_robust::party::{impl core::cmp::PartialEq<frazil_robust::party::Used> for frazil_robust::party::Used}]
    Source: 'frazil-robust/src/party.rs' -/
@[reducible]
impl_def party.Used.Insts.CoreCmpPartialEqUsed : core.cmp.PartialEq party.Used
  party.Used := {
  eq := party.Used.Insts.CoreCmpPartialEqUsed.eq
  ne := core.cmp.PartialEq.ne.trait_default
    party.Used.Insts.CoreCmpPartialEqUsed
}

/-- [frazil_robust::party::{impl core::cmp::Eq for frazil_robust::party::Used}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Used.Insts.CoreCmpEq.assert_fields_are_eq
  (self : party.Used) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::party::{impl core::cmp::Eq for frazil_robust::party::Used}]
    Source: 'frazil-robust/src/party.rs' -/
@[reducible]
def _root_.frazil_robust.party.Used.Insts.CoreCmpEq : core.cmp.Eq party.Used := {
  partialEqInst := party.Used.Insts.CoreCmpPartialEqUsed
  assert_fields_are_eq := party.Used.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_robust::party::index]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.index (b : Slice Std.U8) : Result Std.Usize := do
  let i ← Slice.index_usize b 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Slice.index_usize b 1#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← 256#usize * i3
  i1 + i4

/-- [frazil_robust::party::kept]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.kept
  («end» : core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  match «end» with
  | core.result.Result.Ok out =>
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out
    ok (core.result.Result.Ok z)
  | core.result.Result.Err why => ok (core.result.Result.Err why)

/-- [frazil_robust::party::again]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.again
  («end» : core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  seed_engine.Abort) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  match «end» with
  | core.result.Result.Ok out =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let s := alloc.vec.Vec.deref v
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (core.result.Result.Ok v1)
  | core.result.Result.Err why => ok (core.result.Result.Err why)

/-- [frazil_robust::party::lower]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.lower
  (oldest : Option Std.U64) (born : Std.U64) : Result (Option Std.U64) := do
  match oldest with
  | none => ok (some born)
  | some x =>
    let i ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 x born
    ok (some i)

/-- [frazil_robust::party::put_answer]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.put_answer
  (answer : core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  (beside : Bool) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  match answer with
  | core.result.Result.Ok bytes =>
    let s := alloc.vec.Vec.deref bytes
    ct.open_slice core.marker.CopyU8 s
    let out1 ← alloc.vec.Vec.push out bytes
    ok (core.result.Result.Ok (), out1)
  | core.result.Result.Err why =>
    if beside
    then
      let out1 ← alloc.vec.Vec.push out (alloc.vec.Vec.new Std.U8)
      ok (core.result.Result.Ok (), out1)
    else ok (core.result.Result.Err why, out)

/-- [frazil_robust::party::hits]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.hits
  («name» : frazil.view.Name) (first : Slice Std.U8) (kind : Std.U8)
  («at» : Std.Usize) (this : Bool) :
  Result Bool
  := do
  let b ← stock.begins «name».batch first
  if b
  then
    if kind = 3#u8
    then ok true
    else if this
         then ok («name».index = «at»)
         else ok false
  else ok false

/-- [frazil_robust::party::names]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.names_loop.body
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (first : Slice Std.U8) (kind : Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (frazil.view.Name × frazil.view.Name)) v k
    let b ← party.hits n first kind «at» (kind = 0#u8)
    let (_, n1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (frazil.view.Name × frazil.view.Name)) v k
    let b1 ← party.hits n1 first kind «at» (kind = 1#u8)
    ok (cont (iter1, (out || b) || b1))

/-- [frazil_robust::party::names]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.names_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (first : Slice Std.U8) (kind : Std.U8) («at» : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => party.names_loop.body v first kind «at» iter1 out1)
    (iter, out)

/-- [frazil_robust::party::names]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.names
  (list1 : list.List) (first : Slice Std.U8) (kind : Std.U8) («at» : Std.Usize)
  :
  Result Bool
  := do
  let out ← party.hits list1.coin first kind «at» (kind = 2#u8)
  let i := alloc.vec.Vec.len list1.positions
  party.names_loop { start := 0#usize, «end» := i } list1.positions first kind
    «at» out

/-- [frazil_robust::party::leave]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.leave
  (h : holder.Holder) (stock1 : stock.Stock)
  (pair : (frazil.view.Name × frazil.view.Name)) (frees : Bool) :
  Result stock.Stock
  := do
  let unmasked ← if frees
                 then ok (some stock.Mark.Free)
                 else ok none
  let (n, n1) := pair
  let o ← stock.Stock.kit_mark stock1 n1
  let masked ← stock.marked o stock.Mark.Masked
  let unmasked1 ←
    if masked
    then
      do
      let i ← rule.KIT_MARK
      let b ← holder.Holder.holds h i
      if b
      then ok none
      else ok unmasked
    else ok unmasked
  let stock2 ← stock.Stock.mark_attempt stock1 n unmasked
  stock.Stock.mark_kit stock2 n1 unmasked1

/-- [frazil_robust::party::pairs]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.pairs_loop.body
  (names : Slice frazil.view.Name) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (frazil.view.Name × frazil.view.Name))) (alloc.vec.Vec (frazil.view.Name ×
    frazil.view.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← 1#usize + i1
    let n ← Slice.index_usize names i2
    let i3 ← 2#usize * i
    let i4 ← 2#usize + i3
    let n1 ← Slice.index_usize names i4
    let out1 ← alloc.vec.Vec.push out (n, n1)
    ok (cont (iter1, out1))

/-- [frazil_robust::party::pairs]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (names : Slice frazil.view.Name)
  (out : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) :
  Result (alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  := do
  loop
    (fun (iter1, out1) => party.pairs_loop.body names iter1 out1)
    (iter, out)

/-- [frazil_robust::party::pairs]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.pairs
  (names : Slice frazil.view.Name) :
  Result (alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  := do
  let i := Slice.len names
  let i1 ← i / 2#usize
  party.pairs_loop { start := 0#usize, «end» := i1 } names (alloc.vec.Vec.new
    (frazil.view.Name × frazil.view.Name))

/-- [frazil_robust::party::distinct]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.distinct_loop.body
  (positions : Slice (frazil.view.Name × frazil.view.Name)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (n, _) ← Slice.index_usize positions k
    let (n1, _) ← Slice.index_usize positions i
    let attempt ←
      core.cmp.PartialEq.ne.trait_default
        frazil.view.Name.Insts.CoreCmpPartialEqName n n1
    let (_, n2) ← Slice.index_usize positions k
    let (_, n3) ← Slice.index_usize positions i
    let kit ←
      core.cmp.PartialEq.ne.trait_default
        frazil.view.Name.Insts.CoreCmpPartialEqName n2 n3
    ok (cont (iter1, out && (attempt && kit)))

/-- [frazil_robust::party::distinct]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.distinct_loop
  (iter : core.ops.range.Range Std.Usize)
  (positions : Slice (frazil.view.Name × frazil.view.Name)) (i : Std.Usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => party.distinct_loop.body positions i iter1 out1)
    (iter, out)

/-- [frazil_robust::party::distinct]:
    Source: 'frazil-robust/src/party.rs' -/
@[reducible]
def _root_.frazil_robust.party.distinct
  (positions : Slice (frazil.view.Name × frazil.view.Name)) (i : Std.Usize) :
  Result Bool
  := do
  party.distinct_loop { start := 0#usize, «end» := i } positions i true

/-- [frazil_robust::party::offered]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.offered
  (h : holder.Holder) (attempt : stock.Mark) (kit : stock.Mark) :
  Result Bool
  := do
  let b ← stock.Mark.Insts.CoreCmpPartialEqMark.eq attempt stock.Mark.Free
  let first : Bool ←
    if b
    then ok true
    else
      do
      let i ← rule.FREE
      let b1 ← holder.Holder.holds h i
      if b1
      then ok false
      else
        core.cmp.PartialEq.ne.trait_default
          stock.Mark.Insts.CoreCmpPartialEqMark attempt stock.Mark.Sent
  if first
  then
    let b1 ← stock.Mark.Insts.CoreCmpPartialEqMark.eq kit stock.Mark.Free
    if b1
    then ok true
    else let i ← rule.KIT_MARK
         let b2 ← holder.Holder.holds h i
         ok (¬ b2)
  else ok false

/-- [frazil_robust::party::enter]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.enter
  (p : (holder.Holder × stock.Stock))
  (pair : (frazil.view.Name × frazil.view.Name)) (story1 : story.Story)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name)) :
  Result (Bool × story.Story × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    frazil.view.Name)))
  := do
  let (h, stock1) := p
  let (n, n1) := pair
  let o ← stock.Stock.attempt stock1 n
  match o with
  | none => ok (false, story1, digests)
  | some p1 =>
    let (x, a) := p1
    let o1 ← stock.Stock.kit stock1 n1
    match o1 with
    | none => ok (false, story1, digests)
    | some p2 =>
      let (y, k) := p2
      let (i, story2) ← story.Story.source story1 a.source
      let (i1, story3) ← story.Story.source story2 k.source
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 x.data.shown
      let (k1, m) := y
      let v1 ←
        alloc.vec.Vec.push story3.positions
          ({
             attempt := (i, n.index),
             kit := (i1, n1.index),
             shown := v,
             told := k1.told
           } : story.Position)
      let digests1 ← alloc.vec.Vec.push digests (x.d, n1)
      let b ← party.offered h x.mark m
      ok (b, { story3 with positions := v1 }, digests1)

/-- [frazil_robust::party::enter_all]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.enter_all_loop.body
  (positions : Slice (frazil.view.Name × frazil.view.Name)) (h : holder.Holder)
  (stock1 : stock.Stock) (iter : core.ops.range.Range Std.Usize)
  (story1 : story.Story)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × story.Story ×
    (alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name)) × Bool) (Bool
    × story.Story × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    frazil.view.Name))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, story1, digests))
  | some i =>
    let p ← Slice.index_usize positions i
    let (b, story2, digests1) ← party.enter (h, stock1) p story1 digests
    let i1 ← rule.DISTINCT
    let b1 ← holder.Holder.holds h i1
    let b2 ← party.distinct positions i
    ok (cont (iter1, story2, digests1, (out && b) && ((¬ b1) || b2)))

/-- [frazil_robust::party::enter_all]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.enter_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (positions : Slice (frazil.view.Name × frazil.view.Name))
  (story1 : story.Story)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (h : holder.Holder) (stock1 : stock.Stock) (out : Bool) :
  Result (Bool × story.Story × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    frazil.view.Name)))
  := do
  loop
    (fun (iter1, story2, digests1, out1) => party.enter_all_loop.body positions
      h stock1 iter1 story2 digests1 out1)
    (iter, story1, digests, out)

/-- [frazil_robust::party::enter_all]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.enter_all
  (p : (holder.Holder × stock.Stock))
  (positions : Slice (frazil.view.Name × frazil.view.Name))
  (story1 : story.Story)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name)) :
  Result (Bool × story.Story × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    frazil.view.Name)))
  := do
  let (h, stock1) := p
  let i := Slice.len positions
  party.enter_all_loop { start := 0#usize, «end» := i } positions story1
    digests h stock1 true

/-- [frazil_robust::party::among]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.among_loop.body
  (i : Std.U32) (v : alloc.vec.Vec items.Source)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Source)
        v i1
    let i2 ← items.Source.preparers s
    let i3 ← lift (~~~ i2)
    let i4 ← lift (i &&& i3)
    ok (cont (iter1, out && (i4 = 0#u32)))

/-- [frazil_robust::party::among]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.among_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec items.Source) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => party.among_loop.body i v iter1 out1)
    (iter, out)

/-- [frazil_robust::party::among]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.among (story1 : story.Story) : Result Bool := do
  let i := alloc.vec.Vec.len story1.sources
  party.among_loop { start := 0#usize, «end» := i } story1.signers
    story1.sources true

/-- [frazil_robust::party::prover]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.prover
  (h : holder.Holder) (parts : Slice (alloc.vec.Vec Std.U8))
  (before : Slice Std.Usize) (i : Std.Usize) :
  Result (core.result.Result Std.Usize seed_engine.Abort)
  := do
  let g ← holder.Holder.group h
  let v ← Slice.index_usize parts 0#usize
  let s := alloc.vec.Vec.deref v
  let i1 ← 2#usize + i
  let v1 ← Slice.index_usize parts i1
  let s1 := alloc.vec.Vec.deref v1
  let r ← seed_engine.firm.account.prover.signed h.roster g.kid s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (j, _) := val
    let i2 ← holder.Holder.me h
    if j = i2
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      if i > 0#usize
      then
        let i3 ← i - 1#usize
        let i4 ← Slice.index_usize before i3
        if j <= i4
        then ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else ok (core.result.Result.Ok j)
      else ok (core.result.Result.Ok j)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::party::provers]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.provers_loop.body
  (h : holder.Holder) (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (fault : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (Option seed_engine.Abort)) ((alloc.vec.Vec Std.Usize) ×
    (Option seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fault))
  | some i =>
    let b := core.option.Option.is_none fault
    if b
    then
      let s := alloc.vec.Vec.deref out
      let r ← party.prover h parts s i
      match r with
      | core.result.Result.Ok j =>
        let out1 ← alloc.vec.Vec.push out j
        ok (cont (iter1, out1, fault))
      | core.result.Result.Err why => ok (cont (iter1, out, some why))
    else ok (cont (iter1, out, fault))

/-- [frazil_robust::party::provers]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.provers_loop
  (iter : core.ops.range.Range Std.Usize) (h : holder.Holder)
  (parts : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.Usize)
  (fault : Option seed_engine.Abort) :
  Result ((alloc.vec.Vec Std.Usize) × (Option seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, fault1) => party.provers_loop.body h parts iter1 out1
      fault1)
    (iter, out, fault)

/-- [frazil_robust::party::provers]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.provers
  (h : holder.Holder) (parts : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) seed_engine.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize count
  let (out1, fault) ←
    party.provers_loop { start := 0#usize, «end» := count } h parts out none
  match fault with
  | none => ok (core.result.Result.Ok out1)
  | some why => ok (core.result.Result.Err why)

/-- [frazil_robust::party::value]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.value
  (h : holder.Holder) (sheets : case.Sheets)
  (p : ((Slice Std.U8) × (Slice Std.U8))) (j : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    case.Sheets)
  := do
  let (case1, tail) := p
  let (r, sheets1) ← case.Sheets.last sheets j h.keys
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let g ← holder.Holder.group h
    let r1 ←
      seed_engine.firm.account.holder.answer h.roster h.keys g.kid case1 tail
        val
    ok (r1, sheets1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, sheets1)

/-- [frazil_robust::party::values]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.values_loop.body
  (h : holder.Holder) (parts : Slice (alloc.vec.Vec Std.U8))
  (provers : Slice Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sheets : case.Sheets)
  (fault : Option seed_engine.Abort)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × case.Sheets × (Option
    seed_engine.Abort) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (case.Sheets ×
    (Option seed_engine.Abort) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sheets, fault, out))
  | some k =>
    let b := core.option.Option.is_none fault
    if b
    then
      let i ← count - 1#usize
      let i1 ← i - k
      let v ← Slice.index_usize parts 0#usize
      let s := alloc.vec.Vec.deref v
      let i2 ← 2#usize + i1
      let v1 ← Slice.index_usize parts i2
      let s1 := alloc.vec.Vec.deref v1
      let i3 ← Slice.index_usize provers i1
      let (r, sheets1) ← party.value h sheets (s, s1) i3
      match r with
      | core.result.Result.Ok x =>
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) out i1
        let out1 := index_mut_back x
        ok (cont (iter1, sheets1, fault, out1))
      | core.result.Result.Err why => ok (cont (iter1, sheets1, some why, out))
    else ok (cont (iter1, sheets, fault, out))

/-- [frazil_robust::party::values]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.values_loop
  (iter : core.ops.range.Range Std.Usize) (h : holder.Holder)
  (sheets : case.Sheets) (parts : Slice (alloc.vec.Vec Std.U8))
  (provers : Slice Std.Usize) (count : Std.Usize)
  (fault : Option seed_engine.Abort)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (case.Sheets × (Option seed_engine.Abort) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, sheets1, fault1, out1) => party.values_loop.body h parts
      provers count iter1 sheets1 fault1 out1)
    (iter, sheets, fault, out)

/-- [frazil_robust::party::values]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.values
  (h : holder.Holder) (sheets : case.Sheets)
  (parts : Slice (alloc.vec.Vec Std.U8)) (provers : Slice Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × case.Sheets)
  := do
  let count := Slice.len provers
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) count
  let (sheets1, fault, out1) ←
    party.values_loop { start := 0#usize, «end» := count } h sheets parts
      provers count none out
  match fault with
  | none => ok (core.result.Result.Ok out1, sheets1)
  | some why => ok (core.result.Result.Err why, sheets1)

/-- [frazil_robust::party::{frazil_robust::party::Party}::new]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.new
  (share : frazil.key.Share) (keys : seed_engine.keys.Keys)
  (claims : ((Array Std.U8 32#usize) × holder.Holders))
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result party.Party seed_engine.Abort)
  := do
  let r ← holder.Holder.new share keys claims fresh
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let stock1 ← stock.Stock.Insts.CoreDefaultDefault.default
    let used ← party.Used.Insts.CoreDefaultDefault.default
    let a := Array.repeat 64#usize 0#u8
    ok (core.result.Result.Ok
      {
        holder := val,
        salt := none,
        ahead := none,
        stock := stock1,
        lists := (alloc.vec.Vec.new list.List),
        used,
        last :=
          (0#u64, a, core.result.Result.Err seed_engine.Abort.Order, none)
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      party.Party (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::party::{frazil_robust::party::Party}::group]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.group (self : party.Party) : Result frazil.key.Group := do
  holder.Holder.group self.holder

/-- [frazil_robust::party::{frazil_robust::party::Party}::held]: loop body 1:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.held_loop0_loop0.body
  (v : alloc.vec.Vec stock.Held) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    5#usize)) (Array Std.Usize 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← stock.Stock.count v b
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize out i
    let i3 ← i2 + i1
    let a1 ← Array.update out i i3
    ok (cont (iter1, a1))

/-- [frazil_robust::party::{frazil_robust::party::Party}::held]: loop 1:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.held_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec stock.Held)
  (out : Array Std.Usize 5#usize) (b : Std.Usize) :
  Result (Array Std.Usize 5#usize)
  := do
  loop
    (fun (iter1, out1) => party.Party.held_loop0_loop0.body v b iter1 out1)
    (iter, out)

/-- [frazil_robust::party::{frazil_robust::party::Party}::held]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.held_loop0.body
  (v : alloc.vec.Vec stock.Held) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.Usize 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    5#usize)) (Array Std.Usize 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let out1 ←
      party.Party.held_loop0_loop0 { start := 0#usize, «end» := 3#usize } v out
        b
    ok (cont (iter1, out1))

/-- [frazil_robust::party::{frazil_robust::party::Party}::held]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.held_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec stock.Held)
  (out : Array Std.Usize 5#usize) :
  Result (Array Std.Usize 5#usize)
  := do
  loop
    (fun (iter1, out1) => party.Party.held_loop0.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::party::{frazil_robust::party::Party}::held]: loop body 2:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.held_loop1.body
  (v : alloc.vec.Vec list.List) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.Usize 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    5#usize)) (Array Std.Usize 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v i
    let i1 ← lift (UScalar.cast_fromBool .Usize l.held)
    let i2 ← 3#usize + i1
    let i3 ← Array.index_usize out i2
    let i4 ← i3 + 1#usize
    let a ← Array.update out i2 i4
    ok (cont (iter1, a))

/-- [frazil_robust::party::{frazil_robust::party::Party}::held]: loop 2:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.held_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  (out : Array Std.Usize 5#usize) :
  Result (Array Std.Usize 5#usize)
  := do
  loop
    (fun (iter1, out1) => party.Party.held_loop1.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::party::{frazil_robust::party::Party}::held]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.held
  (self : party.Party) : Result (Array Std.Usize 5#usize) := do
  let out := Array.repeat 5#usize 0#usize
  let v := self.stock
  let i := alloc.vec.Vec.len v
  let out1 ← party.Party.held_loop0 { start := 0#usize, «end» := i } v out
  let i1 := alloc.vec.Vec.len self.lists
  party.Party.held_loop1 { start := 0#usize, «end» := i1 } self.lists out1

/-- [frazil_robust::party::{frazil_robust::party::Party}::report]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.report
  (self : party.Party) : Result seed_engine.keys.Report := do
  let g ← party.Party.group self
  let a ← frazil.key.Group.impl.tr g
  let a1 ← frazil.profile.Profile.encode g.profile
  let s ← lift (Array.to_slice a1)
  seed_engine.keys.Report.of self.holder.keys g.kid a s
    seed_engine.keys.Origin.Run

/-- [frazil_robust::party::{frazil_robust::party::Party}::used]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.impl.used (self : party.Party) : Result party.Used := do
  ok self.used

/-- [frazil_robust::party::{frazil_robust::party::Party}::list_items]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.list_items_loop.body
  (positions : Slice (frazil.view.Name × frazil.view.Name))
  (iter : core.ops.range.Range Std.Usize) (self : party.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (n, _) ← Slice.index_usize positions i
    let s ← stock.Stock.mark_attempt self.stock n (some stock.Mark.Listed)
    let (_, n1) ← Slice.index_usize positions i
    let s1 ← stock.Stock.mark_kit s n1 (some stock.Mark.Listed)
    ok (cont (iter1, { self with stock := s1 }))

/-- [frazil_robust::party::{frazil_robust::party::Party}::list_items]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.list_items_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (positions : Slice (frazil.view.Name × frazil.view.Name)) :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.list_items_loop.body positions iter1
      self1)
    (iter, self)

/-- [frazil_robust::party::{frazil_robust::party::Party}::list_items]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.list_items
  (self : party.Party)
  (positions : Slice (frazil.view.Name × frazil.view.Name)) :
  Result party.Party
  := do
  let i := Slice.len positions
  party.Party.list_items_loop { start := 0#usize, «end» := i } self positions

/-- [frazil_robust::party::{frazil_robust::party::Party}::find]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.find_loop.body
  (v : alloc.vec.Vec list.List) («name» : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b := core.option.Option.is_none out
    if b
    then
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v
          i
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) «name»
          { «end» := 8#usize }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) «name»
          { start := 8#usize }
      let i1 ← party.index s1
      let b1 ← party.hits l.coin s 2#u8 i1 true
      if b1
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil_robust::party::{frazil_robust::party::Party}::find]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.find_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  («name» : Slice Std.U8) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => party.Party.find_loop.body v «name» iter1 out1)
    (iter, out)

/-- [frazil_robust::party::{frazil_robust::party::Party}::find]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.find
  (self : party.Party) («name» : Slice Std.U8) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.lists
  party.Party.find_loop { start := 0#usize, «end» := i } self.lists «name» none

/-- [frazil_robust::party::{frazil_robust::party::Party}::unspent]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.unspent
  (self : party.Party) (coin : frazil.view.Name) («from» : Std.Usize) :
  Result Bool
  := do
  let v := self.stock
  let h ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held) v
      «from»
  let short ← frazil.view.Name.put coin 8#usize (alloc.vec.Vec.new Std.U8)
  let i := alloc.vec.Vec.len h.coins
  if coin.index < i
  then
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) 
        h.coins coin.index
    if b
    then
      let s := alloc.vec.Vec.deref short
      let o ← party.Party.find self s
      ok (core.option.Option.is_none o)
    else ok false
  else ok false

/-- [frazil_robust::party::{frazil_robust::party::Party}::approved]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.approved
  (self : party.Party) (approval : Option party.Approval) (signers : Std.U32) :
  Result (Option (Array Std.U8 64#usize))
  := do
  match approval with
  | none => ok none
  | some word =>
    let group ← holder.Holder.group self.holder
    let me ← holder.Holder.me self.holder
    let i ← frazil.profile.Profile.all group.profile
    let i1 ← lift (~~~ i)
    let i2 ← lift (signers &&& i1)
    let (p, fits) ←
      if i2 = 0#u32
      then
        do
        let i3 ← core.num.U32.count_ones signers
        let i4 ← lift (UScalar.cast .Usize i3)
        let b : Bool ←
          if i4 = group.profile.t
          then
            do
            let i5 ← signers >>> me
            let i6 ← lift (i5 &&& 1#u32)
            ok (i6 = 1#u32)
          else ok false
        ok (group.profile, b)
      else ok (group.profile, false)
    if fits
    then
      let a ← frazil.key.Group.impl.tr { group with profile := p }
      let b ←
        Pair.Insts.CoreCmpPartialEqPair.ne (Array.Insts.CoreCmpPartialEqArray
          64#usize core.cmp.PartialEqU8) (Array.Insts.CoreCmpPartialEqArray
          64#usize core.cmp.PartialEqU8) word.key (group.kid, a)
      if b
      then ok none
      else
        let i3 := alloc.vec.Vec.len self.lists
        if i3 >= party.MOST_HELD
        then ok none
        else ok (some word.mu)
    else ok none

/-- [frazil_robust::party::{frazil_robust::party::Party}::name]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.name
  (self : party.Party) (batches : Slice Std.U8) (item : Slice Std.U8) :
  Result (core.result.Result frazil.view.Name seed_engine.Abort)
  := do
  let i ← Slice.index_usize item 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let «from» ← 8#usize * i1
  let i2 := Slice.len batches
  if «from» >= i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i3 ← «from» + 8#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) batches { start := «from», «end» := i3 }
    let o ← stock.Stock.batch self.stock s
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used)
    | some «at» =>
      let v := self.stock
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held)
          v «at»
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) item
          { start := 1#usize }
      let i4 ← party.index s1
      ok (core.result.Result.Ok { batch := h.digest, index := i4 })

/-- [frazil_robust::party::{frazil_robust::party::Party}::names]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.names_loop.body
  (self : party.Party) (table : Slice Std.U8) (items1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec frazil.view.Name) (fault : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.view.Name) × (Option seed_engine.Abort)) ((alloc.vec.Vec
    frazil.view.Name) × (Option seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fault))
  | some i =>
    let b := core.option.Option.is_none fault
    if b
    then
      let i1 ← 3#usize * i
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) items1
          { start := i1 }
      let r ← party.Party.name self table s
      match r with
      | core.result.Result.Ok «name» =>
        let out1 ← alloc.vec.Vec.push out «name»
        ok (cont (iter1, out1, fault))
      | core.result.Result.Err why => ok (cont (iter1, out, some why))
    else ok (cont (iter1, out, fault))

/-- [frazil_robust::party::{frazil_robust::party::Party}::names]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.names_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (table : Slice Std.U8) (items1 : Slice Std.U8)
  (out : alloc.vec.Vec frazil.view.Name) (fault : Option seed_engine.Abort) :
  Result ((alloc.vec.Vec frazil.view.Name) × (Option seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, fault1) => party.Party.names_loop.body self table items1
      iter1 out1 fault1)
    (iter, out, fault)

/-- [frazil_robust::party::{frazil_robust::party::Party}::names]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.names
  (self : party.Party) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec frazil.view.Name)
    seed_engine.Abort)
  := do
  let (r, r1) ← letter.Reader.number 0#usize b 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← 8#usize * val
    let (r2, r3) ← letter.Reader.take r1 b i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, r5) ← letter.Reader.number r3 b 1#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let items1 ← letter.Reader.rest r5 b
        if val2 = 0#usize
        then ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else
          if val2 > frazil.profile.MOST_POSITIONS
          then ok (core.result.Result.Err seed_engine.Abort.Malformed)
          else
            let i1 := Slice.len items1
            let i2 ← 2#usize * val2
            let i3 ← 1#usize + i2
            let i4 ← 3#usize * i3
            if i1 != i4
            then ok (core.result.Result.Err seed_engine.Abort.Malformed)
            else
              let i5 ← 2#usize * val2
              let i6 ← 1#usize + i5
              let (out, fault) ←
                party.Party.names_loop { start := 0#usize, «end» := i6 } self
                  val1 items1 (alloc.vec.Vec.new frazil.view.Name) none
              match fault with
              | none => ok (core.result.Result.Ok out)
              | some why => ok (core.result.Result.Err why)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec frazil.view.Name) (core.convert.FromSame
          seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec frazil.view.Name) (core.convert.FromSame
        seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec frazil.view.Name) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [frazil_robust::party::{frazil_robust::party::Party}::start]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.start
  (self : party.Party) (approval : Option party.Approval) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party × (Option party.Approval))
  := do
  let (r, _) ← letter.Reader.number 0#usize b 4#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let signers ← lift (UScalar.cast .U32 val)
    let o ← party.Party.approved self approval signers
    match o with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Order, self, approval)
    | some mu =>
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := 4#usize }
      let r1 ← party.Party.names self s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let coin ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            frazil.view.Name) val1 0#usize
        let s1 := alloc.vec.Vec.deref val1
        let positions ← party.pairs s1
        let s2 ← lift (Array.to_slice coin.batch)
        let o1 ← stock.Stock.batch self.stock s2
        match o1 with
        | none =>
          ok (core.result.Result.Err seed_engine.Abort.Used, self, approval)
        | some «from» =>
          let story1 ← story.Story.new signers
          let v := self.stock
          let h ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              stock.Held) v «from»
          let (i, story2) ← story.Story.source story1 h.source
          let s3 := alloc.vec.Vec.deref positions
          let (free, story3, digests) ←
            party.enter_all (self.holder, self.stock) s3
              { story2 with coin := (i, coin.index) } (alloc.vec.Vec.new
              ((Array Std.U8 64#usize) × frazil.view.Name))
          let b1 ← party.Party.unspent self coin «from»
          if b1
          then
            if free
            then
              let b2 ← party.among story3
              if b2
              then
                let g ← holder.Holder.group self.holder
                let s4 := alloc.vec.Vec.deref digests
                let a ← frazil.view.list g signers mu coin s4
                let s5 ← stock.Stock.spend self.stock «from» 2#u8 coin.index
                let s6 := alloc.vec.Vec.deref positions
                let self1 ← party.Party.list_items { self with stock := s5 } s6
                let out := alloc.vec.Vec.with_capacity Std.U8 64#usize
                let i1 ← self1.used.lists + 1#u64
                let (l, out1) ←
                  list.List.start self1.holder ({ story3 with first := a }, mu)
                    (coin, positions, i1) out
                let v1 ← alloc.vec.Vec.push self1.lists l
                let s7 ← stock.Stock.sweep self1.stock
                ok (core.result.Result.Ok out1,
                  {
                    self1
                      with
                      stock := s7,
                      lists := v1,
                      used := { self1.used with lists := i1 }
                  }, none)
              else
                let i1 ← rule.AMONG
                let b3 ← holder.Holder.holds self.holder i1
                if b3
                then
                  ok (core.result.Result.Err seed_engine.Abort.Used, self,
                    approval)
                else
                  let g ← holder.Holder.group self.holder
                  let s4 := alloc.vec.Vec.deref digests
                  let a ← frazil.view.list g signers mu coin s4
                  let s5 ← stock.Stock.spend self.stock «from» 2#u8 coin.index
                  let s6 := alloc.vec.Vec.deref positions
                  let self1 ←
                    party.Party.list_items { self with stock := s5 } s6
                  let out := alloc.vec.Vec.with_capacity Std.U8 64#usize
                  let i2 ← self1.used.lists + 1#u64
                  let (l, out1) ←
                    list.List.start self1.holder ({ story3 with first := a },
                      mu) (coin, positions, i2) out
                  let v1 ← alloc.vec.Vec.push self1.lists l
                  let s7 ← stock.Stock.sweep self1.stock
                  ok (core.result.Result.Ok out1,
                    {
                      self1
                        with
                        stock := s7,
                        lists := v1,
                        used := { self1.used with lists := i2 }
                    }, none)
            else
              ok (core.result.Result.Err seed_engine.Abort.Used, self,
                approval)
          else
            ok (core.result.Result.Err seed_engine.Abort.Used, self, approval)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2, self, approval)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self, approval)

/-- [frazil_robust::party::{frazil_robust::party::Party}::close]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.close_loop.body
  (h : holder.Holder) (v : alloc.vec.Vec list.List) («at» : Std.Usize)
  (keep : Std.Usize) (iter : core.ops.range.Range Std.Usize) (s : stock.Stock)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stock.Stock)
    stock.Stock)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v
        «at»
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (frazil.view.Name × frazil.view.Name)) l.positions i
    let s1 ← party.leave h s p (i >= keep)
    ok (cont (iter1, s1))

/-- [frazil_robust::party::{frazil_robust::party::Party}::close]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.close_loop
  (iter : core.ops.range.Range Std.Usize) (h : holder.Holder) (s : stock.Stock)
  (v : alloc.vec.Vec list.List) («at» : Std.Usize) (keep : Std.Usize) :
  Result stock.Stock
  := do
  loop
    (fun (iter1, s1) => party.Party.close_loop.body h v «at» keep iter1 s1)
    (iter, s)

/-- [frazil_robust::party::{frazil_robust::party::Party}::close]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.close
  (self : party.Party) («at» : Std.Usize) (keep : Std.Usize) :
  Result party.Party
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
      self.lists «at»
  let stays : Bool ←
    if l.held
    then do
         let i ← rule.HELD
         holder.Holder.holds self.holder i
    else ok false
  let i ←
    if stays
    then ok 0#usize
    else
      do
      let l1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
          self.lists «at»
      ok (alloc.vec.Vec.len l1.positions)
  let s ←
    party.Party.close_loop { start := 0#usize, «end» := i } self.holder
      self.stock self.lists «at» keep
  let (l1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice list.List)
      self.lists «at»
  let l2 ← list.List.shut l1
  let s1 ← stock.Stock.sweep s
  let v := index_mut_back l2
  ok { self with stock := s1, lists := v }

/-- [frazil_robust::party::{frazil_robust::party::Party}::close_named]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.close_named
  (self : party.Party) (b : Slice Std.U8) : Result party.Party := do
  let i := Slice.len b
  let «at» ←
    if i > 4#usize
    then
      do
      let i1 ← Slice.index_usize b 4#usize
      let i2 ← lift (UScalar.cast .Usize i1)
      let i3 ← 8#usize * i2
      6#usize + i3
    else ok (Slice.len b)
  let i1 ← «at» + 3#usize
  let i2 := Slice.len b
  if i1 <= i2
  then
    let i3 ← Slice.index_usize b «at»
    let i4 ← Slice.index_usize b 4#usize
    if i3 < i4
    then
      let short := Array.repeat 10#usize 0#u8
      let i5 ← Slice.index_usize b «at»
      let i6 ← lift (UScalar.cast .Usize i5)
      let i7 ← 8#usize * i6
      let «from» ← 5#usize + i7
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) short
          { «end» := 8#usize }
      let i8 ← «from» + 8#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := «from», «end» := i8 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let short1 := index_mut_back s2
      let (s3, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) short1
          { start := 8#usize }
      let i9 ← «at» + 1#usize
      let i10 ← «at» + 3#usize
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := i9, «end» := i10 }
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let short2 := index_mut_back1 s5
      let s6 ← lift (Array.to_slice short2)
      let o ← party.Party.find self s6
      match o with
      | none => ok self
      | some «open» => party.Party.close self «open» party.NONE
    else ok self
  else ok self

/-- [frazil_robust::party::{frazil_robust::party::Party}::list]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.list
  (self : party.Party) (approval : Option party.Approval) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party × (Option party.Approval))
  := do
  let (out, self1, approval1) ← party.Party.start self approval b
  let b1 ← core.result.Result.is_err out
  if b1
  then let self2 ← party.Party.close_named self1 b
       ok (out, self2, approval1)
  else ok (out, self1, approval1)

/-- [frazil_robust::party::{frazil_robust::party::Party}::pair_on]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.pair_on
  (self : party.Party) (b : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (r, r1) ← letter.Reader.number 0#usize b 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r2, r3) ← letter.Reader.number r1 b 1#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, r5) ← letter.Reader.number r3 b 1#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r6, r7) ← letter.Reader.digest r5 b
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r8, r9) ← letter.Reader.number r7 b 1#usize
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let (r10, r11) ← letter.Reader.digest r9 b
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let (r12, r13) ← letter.Reader.number r11 b 2#usize
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                if val >= val1
                then ok (core.result.Result.Err seed_engine.Abort.Malformed)
                else
                  if val1 >= self.holder.keys.terms.n
                  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
                  else
                    if val2 > 1#usize
                    then
                      ok (core.result.Result.Err seed_engine.Abort.Malformed)
                    else
                      let s ← letter.Reader.rest r13 b
                      let i ← Array.index_usize story.SKETCH_BYTES val2
                      let r14 ← seed_engine.firm.spot.Signed.list s i
                      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r14
                      match cf7 with
                      | core.ops.control_flow.ControlFlow.Continue val7 =>
                        let i1 ← rule.SKETCH_VIEW
                        let b1 ← holder.Holder.holds self.holder i1
                        let (seen, count) ←
                          story.Quarrel.seen
                            { d := val3, height := val4, dl := val5 } val6 b1
                        let g ← holder.Holder.group self.holder
                        let on ←
                          story.Quarrel.digest seen g.kid (val, val1) val2
                            count
                        let i2 ← 1#u32 <<< val
                        let i3 ← 1#u32 <<< val1
                        let i4 ← lift (i2 ||| i3)
                        let s1 := alloc.vec.Vec.deref val7
                        let r15 ←
                          seed_engine.firm.sketch.point self.holder.keys
                            self.holder.roster i4 on s1
                        let cf8 ←
                          core.result.Result.Insts.CoreOpsTry.branch r15
                        match cf8 with
                        | core.ops.control_flow.ControlFlow.Continue val8 =>
                          let w ← story.Quarrel.mask val val1 val2
                          let out ←
                            if val2 = 0#usize
                            then
                              do
                              let a ←
                                story.Quarrel.masks
                                  { d := val3, height := val4, dl := val5 }
                              let s2 ←
                                lift (Array.to_slice
                                  (Array.make 1#usize [ w ]))
                              let s3 ←
                                lift (Array.to_slice
                                  (Std.Array.empty frazil.sources.Want))
                              let e ←
                                frazil.sources.expand self.holder.keys a s2 s3
                              let k ←
                                alloc.vec.Vec.index
                                  (core.slice.index.SliceIndexUsizeSlice
                                  seed_engine.k.K) e.k 0#usize
                              seed_engine.k.K.encode k val8
                            else
                              do
                              let a ←
                                story.Quarrel.masks
                                  { d := val3, height := val4, dl := val5 }
                              let s2 ←
                                lift (Array.to_slice
                                  (Std.Array.empty frazil.sources.Want))
                              let s3 ←
                                lift (Array.to_slice
                                  (Array.make 1#usize [ w ]))
                              let e ←
                                frazil.sources.expand self.holder.keys a s2 s3
                              let s4 ←
                                alloc.vec.Vec.index
                                  (core.slice.index.SliceIndexUsizeSlice
                                  seed_engine.large.Six) e.p 0#usize
                              seed_engine.large.Six.encode s4 val8
                          let s2 := alloc.vec.Vec.deref out
                          ct.open_slice core.marker.CopyU8 s2
                          ok (core.result.Result.Ok (on, out))
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
                            (core.convert.FromSame seed_engine.Abort) residual
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
                          (core.convert.FromSame seed_engine.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame seed_engine.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
                (core.convert.FromSame seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
              (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [frazil_robust::party::{frazil_robust::party::Party}::seal_pair]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.seal_pair
  (self : party.Party) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let g ← party.Party.group self
  let r ← party.Party.pair_on self b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (on, out) := val
    let s := alloc.vec.Vec.deref out
    let (signature, s1) ←
      seed_engine.firm.claims.Signer.sign self.holder.signer g.kid
        seed_engine.firm.claims.Tag.Point on s
    let s2 := alloc.vec.Vec.deref signature
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    ok (core.result.Result.Ok out1,
      { self with holder := { self.holder with signer := s1 } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [frazil_robust::party::{frazil_robust::party::Party}::values_on]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.values_on
  (self : party.Party) (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let i := Slice.len parts
  let i1 ← i - 2#usize
  let r ← party.provers self.holder parts i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← Slice.index_usize parts 0#usize
    let s := alloc.vec.Vec.deref v
    let v1 ← Slice.index_usize parts 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let s2 := alloc.vec.Vec.deref val
    let o ←
      core.option.Option.as_deref (core.ops.deref.DerefBoxInst ahead.Ahead)
        self.ahead
    let r1 ← case.held (self.holder.share, self.holder.keys) (s, s1) s2 o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s3 := alloc.vec.Vec.deref val
      let (r2, _) ← party.values self.holder val1 parts s3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s4 := alloc.vec.Vec.deref val2
        let v2 ← letter.join s4
        ok (core.result.Result.Ok v2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::party::{frazil_robust::party::Party}::seal_values]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.seal_values
  (self : party.Party) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let r ← letter.split b 3#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let g ← party.Party.group self
    let s := alloc.vec.Vec.deref val
    let r1 ← party.Party.values_on self s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) val 2#usize
      let s1 := alloc.vec.Vec.deref v
      let r2 ← seed_engine.firm.account.prover.rings s1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) val 0#usize
        let s2 := alloc.vec.Vec.deref v1
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) val 2#usize
        let s3 := alloc.vec.Vec.deref v2
        let r3 ←
          seed_engine.firm.account.prover.signed self.holder.roster g.kid s2 s3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (_, summary) := val3
          let s4 := alloc.vec.Vec.deref val2
          let s5 := alloc.vec.Vec.deref val1
          let (signature, s6) ←
            seed_engine.firm.certificate.sign_value self.holder.signer 
              g.kid summary s4 s5
          let s7 := alloc.vec.Vec.deref signature
          let val4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val1 s7
          ok (core.result.Result.Ok val4,
            { self with holder := { self.holder with signer := s6 } })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [frazil_robust::party::{frazil_robust::party::Party}::seal]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.seal
  (self : party.Party) (body : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (r, _) ← letter.Reader.number 0#usize body 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val = 0#usize
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
          { start := 1#usize }
      party.Party.seal_values self s
    else
      if val = 1#usize
      then
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
            { start := 1#usize }
        let (r1, s1) ←
          seed_engine.firm.certificate.sign_point self.holder.signer
            self.holder.keys self.holder.roster s
        ok (r1, { self with holder := { self.holder with signer := s1 } })
      else
        if val = 2#usize
        then
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
              { start := 1#usize }
          party.Party.seal_pair self s
        else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [frazil_robust::party::{frazil_robust::party::Party}::values]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.values
  (self : party.Party) (body : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let b ← core.slice.Slice.is_empty body
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i ← Slice.index_usize body 0#usize
    if i = 0#u8
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i1 ← Slice.index_usize body 0#usize
      let i2 ← lift (UScalar.cast .Usize i1)
      if i2 >= self.holder.keys.terms.n
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
            { start := 1#usize }
        let i3 ← Slice.index_usize body 0#usize
        let i4 ← lift (UScalar.cast .Usize i3)
        let i5 ← i4 + 2#usize
        let r ← letter.split s i5
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s1 := alloc.vec.Vec.deref val
          party.Party.values_on self s1
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual

/-- [frazil_robust::party::{frazil_robust::party::Party}::pair]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.pair
  (self : party.Party) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let r ← party.Party.pair_on self b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, v) := val
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::party::{frazil_robust::party::Party}::abandon]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.abandon_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec stock.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    stock.Held)) (alloc.vec.Vec stock.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        stock.Held) v b
    let h1 ← stock.Held.spend_sent h
    let v1 := index_mut_back h1
    ok (cont (iter1, v1))

/-- [frazil_robust::party::{frazil_robust::party::Party}::abandon]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.abandon_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec stock.Held) :
  Result (alloc.vec.Vec stock.Held)
  := do
  loop
    (fun (iter1, v1) => party.Party.abandon_loop.body iter1 v1)
    (iter, v)

/-- [frazil_robust::party::{frazil_robust::party::Party}::abandon]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.abandon
  (self : party.Party) (mark : Std.U64) : Result party.Party := do
  if self.used.batches > mark
  then ok self
  else
    let (o, o1) := core.option.Option.take self.ahead
    let s ←
      match o with
      | none => ok self.stock
      | some ahead1 => do
                       let (_, s1) ← ahead.Ahead.end ahead1 self.stock
                       ok s1
    let i := alloc.vec.Vec.len s
    let v ← party.Party.abandon_loop { start := 0#usize, «end» := i } s
    let s1 ← stock.Stock.sweep v
    ok { self with ahead := o1, stock := s1 }

/-- [frazil_robust::party::{frazil_robust::party::Party}::commitments]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.commitments
  (self : party.Party) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  match self.ahead with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some ahead1 =>
    let (out, ahead2, s) ← ahead.Ahead.take ahead1 self.stock b
    let self1 ←
      party.Party.abandon { self with ahead := (some ahead2), stock := s }
        core.num.U64.MAX
    let cf ← core.result.Result.Insts.CoreOpsTry.branch out
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r, self1)

/-- [frazil_robust::party::{frazil_robust::party::Party}::prepare]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.prepare
  (self : party.Party) (kind : Std.U8) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  match self.ahead with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some ahead1 =>
    match kind with
    | 2#uscalar =>
      let (r, ahead2, h, s) ← ahead.Ahead.step ahead1 self.holder self.stock b
      ok (r, { self with holder := h, ahead := (some ahead2), stock := s })
    | 3#uscalar =>
      let (r, ahead2) ← ahead.Ahead.sums ahead1 self.holder b
      ok (r, { self with ahead := (some ahead2) })
    | 4#uscalar =>
      let (r, ahead2) ← ahead.Ahead.keys ahead1 self.holder b
      ok (r, { self with ahead := (some ahead2) })
    | 20#uscalar =>
      let (r, ahead2, h) ← ahead.Ahead.question ahead1 self.holder b
      ok (r, { self with holder := h, ahead := (some ahead2) })
    | _ =>
      let (r, ahead2, h) ← ahead.Ahead.account ahead1 self.holder b
      ok (r, { self with holder := h, ahead := (some ahead2) })

/-- [frazil_robust::party::{frazil_robust::party::Party}::work]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.work
  (self : party.Party) (ahead1 : ahead.Ahead) : Result party.Party := do
  let i ← self.used.batches + 1#u64
  let i1 ← lift (UScalar.cast .U64 ahead1.source.order.attempts)
  let i2 ← self.used.attempts + i1
  ok
    {
      self
        with
        ahead := (some ahead1),
        used := { self.used with batches := i, attempts := i2 }
    }

/-- [frazil_robust::party::{frazil_robust::party::Party}::join]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.join
  (self : party.Party) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let b := core.option.Option.is_some self.ahead
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let v := self.stock
    let i := alloc.vec.Vec.len v
    if i >= party.MOST_HELD
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let (o, o1) := core.option.Option.take self.salt
      match o with
      | none =>
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self with salt := o1 })
      | some salt =>
        let (r, h) ← ahead.Ahead.join self.holder salt request
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (ahead1, out) := val
          let self1 ←
            party.Party.work { self with holder := h, salt := o1 } ahead1
          ok (core.result.Result.Ok out, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r1, { self with holder := h, salt := o1 })

/-- [frazil_robust::party::{frazil_robust::party::Party}::salt]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.impl.salt
  (self : party.Party) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then
    let b2 := core.option.Option.is_some self.ahead
    if b2
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let (fresh, s) ←
        seed_engine.firm.claims.Signer.impl.coins self.holder.signer
      let g ← frazil.key.Share.impl.group self.holder.share
      let salt ← seed_engine.name.Salt.draw self.holder.keys g.kid fresh
      let a ← seed_engine.name.Salt.impl.bytes salt
      let s1 ← lift (Array.to_slice a)
      let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) fresh
      ok (core.result.Result.Ok out,
        {
          self
            with
            holder := { self.holder with signer := s }, salt := (some salt)
        })
  else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)

/-- [frazil_robust::party::{frazil_robust::party::Party}::shut]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.shut
  (self : party.Party) («at» : Std.Usize) (kind : Std.U8) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let self1 ← party.Party.close self «at» party.NONE
  let self2 ←
    if kind = letter.DISMISS
    then
      do
      let (_, v) ← alloc.vec.Vec.remove Global self1.lists «at»
      ok { self1 with lists := v }
    else ok self1
  if kind != letter.CLOSE
  then
    if kind != letter.DISMISS
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self2)
    else
      let b1 ← core.slice.Slice.is_empty b
      if b1
      then ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self2)
      else ok (core.result.Result.Err seed_engine.Abort.Malformed, self2)
  else
    let b1 ← core.slice.Slice.is_empty b
    if b1
    then ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self2)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed, self2)

/-- [frazil_robust::party::{frazil_robust::party::Party}::show]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.show
  (self : party.Party) («at» : Std.Usize) (b : Slice Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × party.Party)
  := do
  let i ← Slice.index_usize b 0#usize
  let position ← lift (UScalar.cast .Usize i)
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
      self.lists «at»
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := 1#usize, «end» := 33#usize }
  let b1 ← list.List.accepts l position s
  let good : Bool ←
    if b1
    then ok true
    else
      do
      let i1 ← rule.SHOWING
      let b2 ← holder.Holder.holds self.holder i1
      if b2
      then ok false
      else
        let l1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
            self.lists «at»
        let i2 ← list.List.released l1
        ok (position < i2)
  if good
  then
    let i1 ← position + 1#usize
    let self1 ← party.Party.close self «at» i1
    ok (core.result.Result.Ok position, self1)
  else
    let self1 ← party.Party.close self «at» party.NONE
    ok (core.result.Result.Err seed_engine.Abort.Test, self1)

/-- [frazil_robust::party::{frazil_robust::party::Party}::places]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.places
  (self : party.Party) («at» : Std.Usize) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (r, self1) ← party.Party.show self «at» b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self1.lists «at»
    let v ← list.List.places l val
    ok (core.result.Result.Ok v, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self1)

/-- [frazil_robust::party::{frazil_robust::party::Party}::next]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.next
  (self : party.Party) («at» : Std.Usize) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (l, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice list.List)
      self.lists «at»
  let i ← Slice.index_usize b 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
      { start := 1#usize }
  let (result, l1, s1, out) ←
    list.List.step l self.holder self.stock i1 s (alloc.vec.Vec.new Std.U8)
  let b1 ← core.result.Result.is_err result
  let (self1, out1) ←
    if b1
    then
      do
      let out2 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) out
      let v := index_mut_back l1
      let self2 ←
        party.Party.close { self with stock := s1, lists := v } «at» party.NONE
      ok (self2, out2)
    else
      let v := index_mut_back l1
      ok ({ self with stock := s1, lists := v }, out)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r, self1)

/-- [frazil_robust::party::{frazil_robust::party::Party}::on_list]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.on_list
  (self : party.Party) («at» : Std.Usize) (kind : Std.U8) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  if kind = letter.NEXT
  then
    let b1 ← core.slice.Slice.is_empty b
    if b1
    then
      if kind = letter.SHOW
      then
        let i := Slice.len b
        if i = 33#usize
        then
          let (r, self1) ← party.Party.show self «at» b
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r1, self1)
        else
          if kind = letter.LANES
          then
            let i1 := Slice.len b
            if i1 = 65#usize
            then
              let (r, self1) ← party.Party.show self «at» b
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let (l, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self1.lists «at»
                let s ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                    { start := 33#usize }
                let (r1, l1) ← list.List.lanes l self1.holder val s
                let v := index_mut_back l1
                ok (r1, { self1 with lists := v })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r1, self1)
            else
              if kind = letter.PLACES
              then
                let i2 := Slice.len b
                if i2 = 33#usize
                then party.Party.places self «at» b
                else
                  if kind = letter.SKETCH
                  then
                    let i3 := Slice.len b
                    if i3 = 2#usize
                    then
                      let (l, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self.lists «at»
                      let i4 ← Slice.index_usize b 0#usize
                      let i5 ← lift (UScalar.cast .Usize i4)
                      let i6 ← Slice.index_usize b 1#usize
                      let i7 ← lift (UScalar.cast .Usize i6)
                      let (r, l1, h) ← list.List.sign l self.holder i5 i7
                      let v := index_mut_back l1
                      ok (r, { self with holder := h, lists := v })
                    else
                      if kind = letter.DISPUTE
                      then
                        let self1 ← party.Party.close self «at» party.NONE
                        let (l, index_mut_back) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice list.List)
                            self1.lists «at»
                        let (r, l1, h) ← list.List.dispute l self1.holder b
                        let v := index_mut_back l1
                        ok (r, { self1 with holder := h, lists := v })
                      else party.Party.shut self «at» kind b
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l1, h) ← list.List.dispute l self1.holder b
                      let v := index_mut_back l1
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
              else
                if kind = letter.SKETCH
                then
                  let i2 := Slice.len b
                  if i2 = 2#usize
                  then
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self.lists «at»
                    let i3 ← Slice.index_usize b 0#usize
                    let i4 ← lift (UScalar.cast .Usize i3)
                    let i5 ← Slice.index_usize b 1#usize
                    let i6 ← lift (UScalar.cast .Usize i5)
                    let (r, l1, h) ← list.List.sign l self.holder i4 i6
                    let v := index_mut_back l1
                    ok (r, { self with holder := h, lists := v })
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l1, h) ← list.List.dispute l self1.holder b
                      let v := index_mut_back l1
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l1, h) ← list.List.dispute l self1.holder b
                    let v := index_mut_back l1
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
          else
            if kind = letter.PLACES
            then
              let i1 := Slice.len b
              if i1 = 33#usize
              then party.Party.places self «at» b
              else
                if kind = letter.SKETCH
                then
                  let i2 := Slice.len b
                  if i2 = 2#usize
                  then
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self.lists «at»
                    let i3 ← Slice.index_usize b 0#usize
                    let i4 ← lift (UScalar.cast .Usize i3)
                    let i5 ← Slice.index_usize b 1#usize
                    let i6 ← lift (UScalar.cast .Usize i5)
                    let (r, l1, h) ← list.List.sign l self.holder i4 i6
                    let v := index_mut_back l1
                    ok (r, { self with holder := h, lists := v })
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l1, h) ← list.List.dispute l self1.holder b
                      let v := index_mut_back l1
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l1, h) ← list.List.dispute l self1.holder b
                    let v := index_mut_back l1
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
            else
              if kind = letter.SKETCH
              then
                let i1 := Slice.len b
                if i1 = 2#usize
                then
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self.lists «at»
                  let i2 ← Slice.index_usize b 0#usize
                  let i3 ← lift (UScalar.cast .Usize i2)
                  let i4 ← Slice.index_usize b 1#usize
                  let i5 ← lift (UScalar.cast .Usize i4)
                  let (r, l1, h) ← list.List.sign l self.holder i3 i5
                  let v := index_mut_back l1
                  ok (r, { self with holder := h, lists := v })
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l1, h) ← list.List.dispute l self1.holder b
                    let v := index_mut_back l1
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l1, h) ← list.List.dispute l self1.holder b
                  let v := index_mut_back l1
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
      else
        if kind = letter.LANES
        then
          let i := Slice.len b
          if i = 65#usize
          then
            let (r, self1) ← party.Party.show self «at» b
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (l, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  list.List) self1.lists «at»
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                  { start := 33#usize }
              let (r1, l1) ← list.List.lanes l self1.holder val s
              let v := index_mut_back l1
              ok (r1, { self1 with lists := v })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, self1)
          else
            if kind = letter.PLACES
            then
              let i1 := Slice.len b
              if i1 = 33#usize
              then party.Party.places self «at» b
              else
                if kind = letter.SKETCH
                then
                  let i2 := Slice.len b
                  if i2 = 2#usize
                  then
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self.lists «at»
                    let i3 ← Slice.index_usize b 0#usize
                    let i4 ← lift (UScalar.cast .Usize i3)
                    let i5 ← Slice.index_usize b 1#usize
                    let i6 ← lift (UScalar.cast .Usize i5)
                    let (r, l1, h) ← list.List.sign l self.holder i4 i6
                    let v := index_mut_back l1
                    ok (r, { self with holder := h, lists := v })
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l1, h) ← list.List.dispute l self1.holder b
                      let v := index_mut_back l1
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l1, h) ← list.List.dispute l self1.holder b
                    let v := index_mut_back l1
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
            else
              if kind = letter.SKETCH
              then
                let i1 := Slice.len b
                if i1 = 2#usize
                then
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self.lists «at»
                  let i2 ← Slice.index_usize b 0#usize
                  let i3 ← lift (UScalar.cast .Usize i2)
                  let i4 ← Slice.index_usize b 1#usize
                  let i5 ← lift (UScalar.cast .Usize i4)
                  let (r, l1, h) ← list.List.sign l self.holder i3 i5
                  let v := index_mut_back l1
                  ok (r, { self with holder := h, lists := v })
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l1, h) ← list.List.dispute l self1.holder b
                    let v := index_mut_back l1
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l1, h) ← list.List.dispute l self1.holder b
                  let v := index_mut_back l1
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
        else
          if kind = letter.PLACES
          then
            let i := Slice.len b
            if i = 33#usize
            then party.Party.places self «at» b
            else
              if kind = letter.SKETCH
              then
                let i1 := Slice.len b
                if i1 = 2#usize
                then
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self.lists «at»
                  let i2 ← Slice.index_usize b 0#usize
                  let i3 ← lift (UScalar.cast .Usize i2)
                  let i4 ← Slice.index_usize b 1#usize
                  let i5 ← lift (UScalar.cast .Usize i4)
                  let (r, l1, h) ← list.List.sign l self.holder i3 i5
                  let v := index_mut_back l1
                  ok (r, { self with holder := h, lists := v })
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l1, h) ← list.List.dispute l self1.holder b
                    let v := index_mut_back l1
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l1, h) ← list.List.dispute l self1.holder b
                  let v := index_mut_back l1
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
          else
            if kind = letter.SKETCH
            then
              let i := Slice.len b
              if i = 2#usize
              then
                let (l, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self.lists «at»
                let i1 ← Slice.index_usize b 0#usize
                let i2 ← lift (UScalar.cast .Usize i1)
                let i3 ← Slice.index_usize b 1#usize
                let i4 ← lift (UScalar.cast .Usize i3)
                let (r, l1, h) ← list.List.sign l self.holder i2 i4
                let v := index_mut_back l1
                ok (r, { self with holder := h, lists := v })
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l1, h) ← list.List.dispute l self1.holder b
                  let v := index_mut_back l1
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
            else
              if kind = letter.DISPUTE
              then
                let self1 ← party.Party.close self «at» party.NONE
                let (l, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self1.lists «at»
                let (r, l1, h) ← list.List.dispute l self1.holder b
                let v := index_mut_back l1
                ok (r, { self1 with holder := h, lists := v })
              else party.Party.shut self «at» kind b
    else
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
          self.lists «at»
      if l.held
      then
        if kind = letter.SHOW
        then
          let i := Slice.len b
          if i = 33#usize
          then
            let (r, self1) ← party.Party.show self «at» b
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, self1)
          else
            if kind = letter.LANES
            then
              let i1 := Slice.len b
              if i1 = 65#usize
              then
                let (r, self1) ← party.Party.show self «at» b
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                match cf with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let (l1, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let s ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                      { start := 33#usize }
                  let (r1, l2) ← list.List.lanes l1 self1.holder val s
                  let v := index_mut_back l2
                  ok (r1, { self1 with lists := v })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r1 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      seed_engine.Abort) residual
                  ok (r1, self1)
              else
                if kind = letter.PLACES
                then
                  let i2 := Slice.len b
                  if i2 = 33#usize
                  then party.Party.places self «at» b
                  else
                    if kind = letter.SKETCH
                    then
                      let i3 := Slice.len b
                      if i3 = 2#usize
                      then
                        let (l1, index_mut_back) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice list.List)
                            self.lists «at»
                        let i4 ← Slice.index_usize b 0#usize
                        let i5 ← lift (UScalar.cast .Usize i4)
                        let i6 ← Slice.index_usize b 1#usize
                        let i7 ← lift (UScalar.cast .Usize i6)
                        let (r, l2, h) ← list.List.sign l1 self.holder i5 i7
                        let v := index_mut_back l2
                        ok (r, { self with holder := h, lists := v })
                      else
                        if kind = letter.DISPUTE
                        then
                          let self1 ← party.Party.close self «at» party.NONE
                          let (l1, index_mut_back) ←
                            alloc.vec.Vec.index_mut
                              (core.slice.index.SliceIndexUsizeSlice list.List)
                              self1.lists «at»
                          let (r, l2, h) ← list.List.dispute l1 self1.holder b
                          let v := index_mut_back l2
                          ok (r, { self1 with holder := h, lists := v })
                        else party.Party.shut self «at» kind b
                    else
                      if kind = letter.DISPUTE
                      then
                        let self1 ← party.Party.close self «at» party.NONE
                        let (l1, index_mut_back) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice list.List)
                            self1.lists «at»
                        let (r, l2, h) ← list.List.dispute l1 self1.holder b
                        let v := index_mut_back l2
                        ok (r, { self1 with holder := h, lists := v })
                      else party.Party.shut self «at» kind b
                else
                  if kind = letter.SKETCH
                  then
                    let i2 := Slice.len b
                    if i2 = 2#usize
                    then
                      let (l1, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self.lists «at»
                      let i3 ← Slice.index_usize b 0#usize
                      let i4 ← lift (UScalar.cast .Usize i3)
                      let i5 ← Slice.index_usize b 1#usize
                      let i6 ← lift (UScalar.cast .Usize i5)
                      let (r, l2, h) ← list.List.sign l1 self.holder i4 i6
                      let v := index_mut_back l2
                      ok (r, { self with holder := h, lists := v })
                    else
                      if kind = letter.DISPUTE
                      then
                        let self1 ← party.Party.close self «at» party.NONE
                        let (l1, index_mut_back) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice list.List)
                            self1.lists «at»
                        let (r, l2, h) ← list.List.dispute l1 self1.holder b
                        let v := index_mut_back l2
                        ok (r, { self1 with holder := h, lists := v })
                      else party.Party.shut self «at» kind b
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l1, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l2, h) ← list.List.dispute l1 self1.holder b
                      let v := index_mut_back l2
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
            else
              if kind = letter.PLACES
              then
                let i1 := Slice.len b
                if i1 = 33#usize
                then party.Party.places self «at» b
                else
                  if kind = letter.SKETCH
                  then
                    let i2 := Slice.len b
                    if i2 = 2#usize
                    then
                      let (l1, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self.lists «at»
                      let i3 ← Slice.index_usize b 0#usize
                      let i4 ← lift (UScalar.cast .Usize i3)
                      let i5 ← Slice.index_usize b 1#usize
                      let i6 ← lift (UScalar.cast .Usize i5)
                      let (r, l2, h) ← list.List.sign l1 self.holder i4 i6
                      let v := index_mut_back l2
                      ok (r, { self with holder := h, lists := v })
                    else
                      if kind = letter.DISPUTE
                      then
                        let self1 ← party.Party.close self «at» party.NONE
                        let (l1, index_mut_back) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice list.List)
                            self1.lists «at»
                        let (r, l2, h) ← list.List.dispute l1 self1.holder b
                        let v := index_mut_back l2
                        ok (r, { self1 with holder := h, lists := v })
                      else party.Party.shut self «at» kind b
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l1, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l2, h) ← list.List.dispute l1 self1.holder b
                      let v := index_mut_back l2
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
              else
                if kind = letter.SKETCH
                then
                  let i1 := Slice.len b
                  if i1 = 2#usize
                  then
                    let (l1, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self.lists «at»
                    let i2 ← Slice.index_usize b 0#usize
                    let i3 ← lift (UScalar.cast .Usize i2)
                    let i4 ← Slice.index_usize b 1#usize
                    let i5 ← lift (UScalar.cast .Usize i4)
                    let (r, l2, h) ← list.List.sign l1 self.holder i3 i5
                    let v := index_mut_back l2
                    ok (r, { self with holder := h, lists := v })
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l1, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l2, h) ← list.List.dispute l1 self1.holder b
                      let v := index_mut_back l2
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l1, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l2, h) ← list.List.dispute l1 self1.holder b
                    let v := index_mut_back l2
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
        else
          if kind = letter.LANES
          then
            let i := Slice.len b
            if i = 65#usize
            then
              let (r, self1) ← party.Party.show self «at» b
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let (l1, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self1.lists «at»
                let s ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                    { start := 33#usize }
                let (r1, l2) ← list.List.lanes l1 self1.holder val s
                let v := index_mut_back l2
                ok (r1, { self1 with lists := v })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r1, self1)
            else
              if kind = letter.PLACES
              then
                let i1 := Slice.len b
                if i1 = 33#usize
                then party.Party.places self «at» b
                else
                  if kind = letter.SKETCH
                  then
                    let i2 := Slice.len b
                    if i2 = 2#usize
                    then
                      let (l1, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self.lists «at»
                      let i3 ← Slice.index_usize b 0#usize
                      let i4 ← lift (UScalar.cast .Usize i3)
                      let i5 ← Slice.index_usize b 1#usize
                      let i6 ← lift (UScalar.cast .Usize i5)
                      let (r, l2, h) ← list.List.sign l1 self.holder i4 i6
                      let v := index_mut_back l2
                      ok (r, { self with holder := h, lists := v })
                    else
                      if kind = letter.DISPUTE
                      then
                        let self1 ← party.Party.close self «at» party.NONE
                        let (l1, index_mut_back) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice list.List)
                            self1.lists «at»
                        let (r, l2, h) ← list.List.dispute l1 self1.holder b
                        let v := index_mut_back l2
                        ok (r, { self1 with holder := h, lists := v })
                      else party.Party.shut self «at» kind b
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l1, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l2, h) ← list.List.dispute l1 self1.holder b
                      let v := index_mut_back l2
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
              else
                if kind = letter.SKETCH
                then
                  let i1 := Slice.len b
                  if i1 = 2#usize
                  then
                    let (l1, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self.lists «at»
                    let i2 ← Slice.index_usize b 0#usize
                    let i3 ← lift (UScalar.cast .Usize i2)
                    let i4 ← Slice.index_usize b 1#usize
                    let i5 ← lift (UScalar.cast .Usize i4)
                    let (r, l2, h) ← list.List.sign l1 self.holder i3 i5
                    let v := index_mut_back l2
                    ok (r, { self with holder := h, lists := v })
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l1, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l2, h) ← list.List.dispute l1 self1.holder b
                      let v := index_mut_back l2
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l1, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l2, h) ← list.List.dispute l1 self1.holder b
                    let v := index_mut_back l2
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
          else
            if kind = letter.PLACES
            then
              let i := Slice.len b
              if i = 33#usize
              then party.Party.places self «at» b
              else
                if kind = letter.SKETCH
                then
                  let i1 := Slice.len b
                  if i1 = 2#usize
                  then
                    let (l1, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self.lists «at»
                    let i2 ← Slice.index_usize b 0#usize
                    let i3 ← lift (UScalar.cast .Usize i2)
                    let i4 ← Slice.index_usize b 1#usize
                    let i5 ← lift (UScalar.cast .Usize i4)
                    let (r, l2, h) ← list.List.sign l1 self.holder i3 i5
                    let v := index_mut_back l2
                    ok (r, { self with holder := h, lists := v })
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l1, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l2, h) ← list.List.dispute l1 self1.holder b
                      let v := index_mut_back l2
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l1, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l2, h) ← list.List.dispute l1 self1.holder b
                    let v := index_mut_back l2
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
            else
              if kind = letter.SKETCH
              then
                let i := Slice.len b
                if i = 2#usize
                then
                  let (l1, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self.lists «at»
                  let i1 ← Slice.index_usize b 0#usize
                  let i2 ← lift (UScalar.cast .Usize i1)
                  let i3 ← Slice.index_usize b 1#usize
                  let i4 ← lift (UScalar.cast .Usize i3)
                  let (r, l2, h) ← list.List.sign l1 self.holder i2 i4
                  let v := index_mut_back l2
                  ok (r, { self with holder := h, lists := v })
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l1, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l2, h) ← list.List.dispute l1 self1.holder b
                    let v := index_mut_back l2
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l1, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l2, h) ← list.List.dispute l1 self1.holder b
                  let v := index_mut_back l2
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
      else party.Party.next self «at» b
  else
    if kind = letter.SHOW
    then
      let i := Slice.len b
      if i = 33#usize
      then
        let (r, self1) ← party.Party.show self «at» b
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r1, self1)
      else
        if kind = letter.LANES
        then
          let i1 := Slice.len b
          if i1 = 65#usize
          then
            let (r, self1) ← party.Party.show self «at» b
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (l, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  list.List) self1.lists «at»
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                  { start := 33#usize }
              let (r1, l1) ← list.List.lanes l self1.holder val s
              let v := index_mut_back l1
              ok (r1, { self1 with lists := v })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, self1)
          else
            if kind = letter.PLACES
            then
              let i2 := Slice.len b
              if i2 = 33#usize
              then party.Party.places self «at» b
              else
                if kind = letter.SKETCH
                then
                  let i3 := Slice.len b
                  if i3 = 2#usize
                  then
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self.lists «at»
                    let i4 ← Slice.index_usize b 0#usize
                    let i5 ← lift (UScalar.cast .Usize i4)
                    let i6 ← Slice.index_usize b 1#usize
                    let i7 ← lift (UScalar.cast .Usize i6)
                    let (r, l1, h) ← list.List.sign l self.holder i5 i7
                    let v := index_mut_back l1
                    ok (r, { self with holder := h, lists := v })
                  else
                    if kind = letter.DISPUTE
                    then
                      let self1 ← party.Party.close self «at» party.NONE
                      let (l, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice list.List)
                          self1.lists «at»
                      let (r, l1, h) ← list.List.dispute l self1.holder b
                      let v := index_mut_back l1
                      ok (r, { self1 with holder := h, lists := v })
                    else party.Party.shut self «at» kind b
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l1, h) ← list.List.dispute l self1.holder b
                    let v := index_mut_back l1
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
            else
              if kind = letter.SKETCH
              then
                let i2 := Slice.len b
                if i2 = 2#usize
                then
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self.lists «at»
                  let i3 ← Slice.index_usize b 0#usize
                  let i4 ← lift (UScalar.cast .Usize i3)
                  let i5 ← Slice.index_usize b 1#usize
                  let i6 ← lift (UScalar.cast .Usize i5)
                  let (r, l1, h) ← list.List.sign l self.holder i4 i6
                  let v := index_mut_back l1
                  ok (r, { self with holder := h, lists := v })
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l1, h) ← list.List.dispute l self1.holder b
                    let v := index_mut_back l1
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l1, h) ← list.List.dispute l self1.holder b
                  let v := index_mut_back l1
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
        else
          if kind = letter.PLACES
          then
            let i1 := Slice.len b
            if i1 = 33#usize
            then party.Party.places self «at» b
            else
              if kind = letter.SKETCH
              then
                let i2 := Slice.len b
                if i2 = 2#usize
                then
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self.lists «at»
                  let i3 ← Slice.index_usize b 0#usize
                  let i4 ← lift (UScalar.cast .Usize i3)
                  let i5 ← Slice.index_usize b 1#usize
                  let i6 ← lift (UScalar.cast .Usize i5)
                  let (r, l1, h) ← list.List.sign l self.holder i4 i6
                  let v := index_mut_back l1
                  ok (r, { self with holder := h, lists := v })
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l1, h) ← list.List.dispute l self1.holder b
                    let v := index_mut_back l1
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l1, h) ← list.List.dispute l self1.holder b
                  let v := index_mut_back l1
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
          else
            if kind = letter.SKETCH
            then
              let i1 := Slice.len b
              if i1 = 2#usize
              then
                let (l, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self.lists «at»
                let i2 ← Slice.index_usize b 0#usize
                let i3 ← lift (UScalar.cast .Usize i2)
                let i4 ← Slice.index_usize b 1#usize
                let i5 ← lift (UScalar.cast .Usize i4)
                let (r, l1, h) ← list.List.sign l self.holder i3 i5
                let v := index_mut_back l1
                ok (r, { self with holder := h, lists := v })
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l1, h) ← list.List.dispute l self1.holder b
                  let v := index_mut_back l1
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
            else
              if kind = letter.DISPUTE
              then
                let self1 ← party.Party.close self «at» party.NONE
                let (l, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self1.lists «at»
                let (r, l1, h) ← list.List.dispute l self1.holder b
                let v := index_mut_back l1
                ok (r, { self1 with holder := h, lists := v })
              else party.Party.shut self «at» kind b
    else
      if kind = letter.LANES
      then
        let i := Slice.len b
        if i = 65#usize
        then
          let (r, self1) ← party.Party.show self «at» b
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (l, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                list.List) self1.lists «at»
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                { start := 33#usize }
            let (r1, l1) ← list.List.lanes l self1.holder val s
            let v := index_mut_back l1
            ok (r1, { self1 with lists := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r1, self1)
        else
          if kind = letter.PLACES
          then
            let i1 := Slice.len b
            if i1 = 33#usize
            then party.Party.places self «at» b
            else
              if kind = letter.SKETCH
              then
                let i2 := Slice.len b
                if i2 = 2#usize
                then
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self.lists «at»
                  let i3 ← Slice.index_usize b 0#usize
                  let i4 ← lift (UScalar.cast .Usize i3)
                  let i5 ← Slice.index_usize b 1#usize
                  let i6 ← lift (UScalar.cast .Usize i5)
                  let (r, l1, h) ← list.List.sign l self.holder i4 i6
                  let v := index_mut_back l1
                  ok (r, { self with holder := h, lists := v })
                else
                  if kind = letter.DISPUTE
                  then
                    let self1 ← party.Party.close self «at» party.NONE
                    let (l, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice list.List)
                        self1.lists «at»
                    let (r, l1, h) ← list.List.dispute l self1.holder b
                    let v := index_mut_back l1
                    ok (r, { self1 with holder := h, lists := v })
                  else party.Party.shut self «at» kind b
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l1, h) ← list.List.dispute l self1.holder b
                  let v := index_mut_back l1
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
          else
            if kind = letter.SKETCH
            then
              let i1 := Slice.len b
              if i1 = 2#usize
              then
                let (l, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self.lists «at»
                let i2 ← Slice.index_usize b 0#usize
                let i3 ← lift (UScalar.cast .Usize i2)
                let i4 ← Slice.index_usize b 1#usize
                let i5 ← lift (UScalar.cast .Usize i4)
                let (r, l1, h) ← list.List.sign l self.holder i3 i5
                let v := index_mut_back l1
                ok (r, { self with holder := h, lists := v })
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l1, h) ← list.List.dispute l self1.holder b
                  let v := index_mut_back l1
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
            else
              if kind = letter.DISPUTE
              then
                let self1 ← party.Party.close self «at» party.NONE
                let (l, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self1.lists «at»
                let (r, l1, h) ← list.List.dispute l self1.holder b
                let v := index_mut_back l1
                ok (r, { self1 with holder := h, lists := v })
              else party.Party.shut self «at» kind b
      else
        if kind = letter.PLACES
        then
          let i := Slice.len b
          if i = 33#usize
          then party.Party.places self «at» b
          else
            if kind = letter.SKETCH
            then
              let i1 := Slice.len b
              if i1 = 2#usize
              then
                let (l, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self.lists «at»
                let i2 ← Slice.index_usize b 0#usize
                let i3 ← lift (UScalar.cast .Usize i2)
                let i4 ← Slice.index_usize b 1#usize
                let i5 ← lift (UScalar.cast .Usize i4)
                let (r, l1, h) ← list.List.sign l self.holder i3 i5
                let v := index_mut_back l1
                ok (r, { self with holder := h, lists := v })
              else
                if kind = letter.DISPUTE
                then
                  let self1 ← party.Party.close self «at» party.NONE
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists «at»
                  let (r, l1, h) ← list.List.dispute l self1.holder b
                  let v := index_mut_back l1
                  ok (r, { self1 with holder := h, lists := v })
                else party.Party.shut self «at» kind b
            else
              if kind = letter.DISPUTE
              then
                let self1 ← party.Party.close self «at» party.NONE
                let (l, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self1.lists «at»
                let (r, l1, h) ← list.List.dispute l self1.holder b
                let v := index_mut_back l1
                ok (r, { self1 with holder := h, lists := v })
              else party.Party.shut self «at» kind b
        else
          if kind = letter.SKETCH
          then
            let i := Slice.len b
            if i = 2#usize
            then
              let (l, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  list.List) self.lists «at»
              let i1 ← Slice.index_usize b 0#usize
              let i2 ← lift (UScalar.cast .Usize i1)
              let i3 ← Slice.index_usize b 1#usize
              let i4 ← lift (UScalar.cast .Usize i3)
              let (r, l1, h) ← list.List.sign l self.holder i2 i4
              let v := index_mut_back l1
              ok (r, { self with holder := h, lists := v })
            else
              if kind = letter.DISPUTE
              then
                let self1 ← party.Party.close self «at» party.NONE
                let (l, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice list.List)
                    self1.lists «at»
                let (r, l1, h) ← list.List.dispute l self1.holder b
                let v := index_mut_back l1
                ok (r, { self1 with holder := h, lists := v })
              else party.Party.shut self «at» kind b
          else
            if kind = letter.DISPUTE
            then
              let self1 ← party.Party.close self «at» party.NONE
              let (l, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  list.List) self1.lists «at»
              let (r, l1, h) ← list.List.dispute l self1.holder b
              let v := index_mut_back l1
              ok (r, { self1 with holder := h, lists := v })
            else party.Party.shut self «at» kind b

/-- [frazil_robust::party::{frazil_robust::party::Party}::listed]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.listed
  (self : party.Party) (kind : Std.U8) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  if kind < letter.NEXT
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    if kind > letter.SKETCH
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
    else
      let i := Slice.len b
      if i < party.SHORT
      then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
      else
        let o ← party.Party.find self b
        match o with
        | none =>
          let b1 ← letter.answered kind
          if b1
          then ok (core.result.Result.Err seed_engine.Abort.Used, self)
          else ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self)
        | some «at» =>
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
              { start := party.SHORT }
          party.Party.on_list self «at» kind s

/-- [frazil_robust::party::{frazil_robust::party::Party}::account]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.account
  (self : party.Party) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then
    let i := Slice.len b
    let i1 ← party.SHORT + 2#usize
    if i != i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := 1#usize }
      let o ← party.Party.find self s
      match o with
      | none => ok (core.result.Result.Err seed_engine.Abort.Used, self)
      | some «at» =>
        let (l, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            list.List) self.lists «at»
        let i2 ← party.SHORT + 1#usize
        let i3 ← Slice.index_usize b i2
        let i4 ← lift (UScalar.cast .Usize i3)
        let (r, l1, h) ← list.List.account l self.holder i4
        let v := index_mut_back l1
        ok (r, { self with holder := h, lists := v })
  else
    let i ← Slice.index_usize b 0#usize
    if i > 0#u8
    then party.Party.prepare self letter.ACCOUNT b
    else
      let i1 := Slice.len b
      let i2 ← party.SHORT + 2#usize
      if i1 != i2
      then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
      else
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := 1#usize }
        let o ← party.Party.find self s
        match o with
        | none => ok (core.result.Result.Err seed_engine.Abort.Used, self)
        | some «at» =>
          let (l, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              list.List) self.lists «at»
          let i3 ← party.SHORT + 1#usize
          let i4 ← Slice.index_usize b i3
          let i5 ← lift (UScalar.cast .Usize i4)
          let (r, l1, h) ← list.List.account l self.holder i5
          let v := index_mut_back l1
          ok (r, { self with holder := h, lists := v })

/-- [frazil_robust::party::{frazil_robust::party::Party}::spend]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.spend_loop.body
  (first : Slice Std.U8) (kind : Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : party.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self.lists i
    let b ← party.names l first kind «at»
    if b
    then
      let self1 ← party.Party.close self i party.NONE
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [frazil_robust::party::{frazil_robust::party::Party}::spend]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.spend_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (first : Slice Std.U8) (kind : Std.U8) («at» : Std.Usize) :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.spend_loop.body first kind «at» iter1
      self1)
    (iter, self)

/-- [frazil_robust::party::{frazil_robust::party::Party}::spend]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.spend
  (self : party.Party) (first : Slice Std.U8) (kind : Std.U8)
  («at» : Std.Usize) :
  Result party.Party
  := do
  let i := alloc.vec.Vec.len self.lists
  let self1 ←
    party.Party.spend_loop { start := 0#usize, «end» := i } self first kind
      «at»
  let o ← stock.Stock.batch self1.stock first
  let s ←
    match o with
    | none => ok self1.stock
    | some b => stock.Stock.spend self1.stock b kind «at»
  let s1 ← stock.Stock.sweep s
  ok { self1 with stock := s1 }

/-- [frazil_robust::party::{frazil_robust::party::Party}::spent]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.spent
  (self : party.Party) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let i := Slice.len b
  let i1 ← party.SHORT + 1#usize
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let i2 ← Slice.index_usize b party.SHORT
    if i2 >= 4#u8
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
          { «end» := 8#usize }
      let i3 ← Slice.index_usize b party.SHORT
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := 8#usize }
      let i4 ← party.index s1
      let self1 ← party.Party.spend self s i3 i4
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)

/-- [frazil_robust::party::{frazil_robust::party::Party}::give_up]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.give_up
  (self : party.Party) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then
    let self1 ← party.Party.abandon { self with salt := none } core.num.U64.MAX
    ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)

/-- [frazil_robust::party::{frazil_robust::party::Party}::part]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.part
  (self : party.Party) (kind : Std.U8) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  match kind with
  | 0#uscalar => party.Party.impl.salt self b
  | 1#uscalar => party.Party.join self b
  | 2#uscalar => party.Party.prepare self 2#u8 b
  | 3#uscalar => party.Party.prepare self 3#u8 b
  | 4#uscalar => party.Party.prepare self 4#u8 b
  | 20#uscalar => party.Party.prepare self 20#u8 b
  | 5#uscalar => party.Party.commitments self b
  | 6#uscalar => party.Party.give_up self b
  | 7#uscalar => party.Party.spent self b
  | 17#uscalar => let r ← party.Party.pair self b
                  ok (r, self)
  | 18#uscalar => party.Party.account self b
  | 19#uscalar => let r ← party.Party.values self b
                  ok (r, self)
  | 21#uscalar =>
    let r ← seed_engine.firm.spot.point self.holder.keys self.holder.roster b
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (_, v) := val
      ok (core.result.Result.Ok v, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, self)
  | 22#uscalar => party.Party.seal self b
  | _ => party.Party.listed self kind b

/-- [frazil_robust::party::{frazil_robust::party::Party}::take_part]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.take_part
  (self : party.Party) (approval : Option party.Approval)
  (p : (Std.U8 × (Slice Std.U8))) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (refused : Option seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party × (Option
    party.Approval) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (Option
    seed_engine.Abort))
  := do
  let (kind, body) := p
  let i ← lift (UScalar.cast_fromBool .U64 (kind >= letter.LANES))
  let i1 ← self.used.served + i
  let (self1, approval1, answer) ←
    if kind = letter.LIST
    then
      do
      let (answer1, self2, approval2) ←
        party.Party.list { self with used := { self.used with served := i1 } }
          approval body
      ok (self2, approval2, answer1)
    else
      do
      let (answer1, self2) ←
        party.Party.part { self with used := { self.used with served := i1 } }
          kind body
      ok (self2, approval, answer1)
  let b ← letter.answered kind
  if b
  then
    let beside : Bool ←
      if kind = letter.LIST
      then do
           let b1 ← alloc.vec.Vec.is_empty Global out
           ok (¬ b1)
      else ok false
    let (r, out1) ← party.put_answer answer beside out
    ok (r, self1, approval1, out1, refused)
  else
    match answer with
    | core.result.Result.Ok _ =>
      ok (core.result.Result.Ok (), self1, approval1, out, refused)
    | core.result.Result.Err why =>
      ok (core.result.Result.Ok (), self1, approval1, out, some why)

/-- [frazil_robust::party::{frazil_robust::party::Party}::read]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.read_loop.body
  (parts : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (approval : Option party.Approval)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (refused : Option seed_engine.Abort)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party × (Option
    party.Approval) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (Option
    seed_engine.Abort) × (core.result.Result Unit seed_engine.Abort))
    (party.Party × (Option party.Approval) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (Option seed_engine.Abort) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, approval, out, refused, result))
  | some i =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (i1, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
          (alloc.vec.Vec Std.U8))) parts i
      let (_, v) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
          (alloc.vec.Vec Std.U8))) parts i
      let s := alloc.vec.Vec.deref v
      let (result1, self1, approval1, out1, refused1) ←
        party.Party.take_part self approval (i1, s) out refused
      ok (cont (iter1, self1, approval1, out1, refused1, result1))
    else ok (cont (iter1, self, approval, out, refused, result))

/-- [frazil_robust::party::{frazil_robust::party::Party}::read]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.read_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (approval : Option party.Approval)
  (parts : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (refused : Option seed_engine.Abort)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (party.Party × (Option party.Approval) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (Option seed_engine.Abort) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, self1, approval1, out1, refused1, result1) =>
      party.Party.read_loop.body parts iter1 self1 approval1 out1 refused1
      result1)
    (iter, self, approval, out, refused, result)

/-- [frazil_robust::party::{frazil_robust::party::Party}::read]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.read
  (self : party.Party) (approval : Option party.Approval)
  (letter1 : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party × (Option party.Approval))
  := do
  let r ← letter.open letter1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let (self1, approval1, out, refused, result) ←
      party.Party.read_loop { start := 0#usize, «end» := i } self approval val
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) none (core.result.Result.Ok
        ())
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch result
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match refused with
      | none =>
        let s := alloc.vec.Vec.deref out
        let v ← letter.join s
        ok (core.result.Result.Ok v, self1, approval1)
      | some why =>
        let b ← alloc.vec.Vec.is_empty Global out
        if b
        then ok (core.result.Result.Err why, self1, approval1)
        else
          let s := alloc.vec.Vec.deref out
          let v ← letter.join s
          ok (core.result.Result.Ok v, self1, approval1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, self1, approval1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self, approval)

/-- [frazil_robust::party::{frazil_robust::party::Party}::older]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.older
  (self : party.Party) (oldest : Option Std.U64) (kind : Std.U8)
  (body : Slice Std.U8) :
  Result (Option Std.U64)
  := do
  if kind != letter.NEXT
  then ok oldest
  else
    let i := Slice.len body
    if i < party.SHORT
    then ok oldest
    else
      let o ← party.Party.find self body
      match o with
      | none => ok oldest
      | some «at» =>
        let l ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
            self.lists «at»
        party.lower oldest l.born

/-- [frazil_robust::party::{frazil_robust::party::Party}::stepped]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.stepped_loop.body
  (self : party.Party)
  (parts : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.U64))
    (Option Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        (alloc.vec.Vec Std.U8))) parts i
    let (_, v) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        (alloc.vec.Vec Std.U8))) parts i
    let s := alloc.vec.Vec.deref v
    let out1 ← party.Party.older self out i1 s
    ok (cont (iter1, out1))

/-- [frazil_robust::party::{frazil_robust::party::Party}::stepped]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.stepped_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (parts : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
  (out : Option Std.U64) :
  Result (Option Std.U64)
  := do
  loop
    (fun (iter1, out1) => party.Party.stepped_loop.body self parts iter1 out1)
    (iter, out)

/-- [frazil_robust::party::{frazil_robust::party::Party}::stepped]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.stepped
  (self : party.Party) (letter1 : Slice Std.U8) : Result (Option Std.U64) := do
  let r ← letter.open letter1
  match r with
  | core.result.Result.Ok parts =>
    let i := alloc.vec.Vec.len parts
    party.Party.stepped_loop { start := 0#usize, «end» := i } self parts none
  | core.result.Result.Err _ => ok none

/-- [frazil_robust::party::{frazil_robust::party::Party}::or_new]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.or_new
  (self : party.Party) (oldest : Option Std.U64) (begun : Std.U64) :
  Result (Option Std.U64)
  := do
  if self.used.lists > begun
  then let i ← begun + 1#u64
       party.lower oldest i
  else ok oldest

/-- [frazil_robust::party::{frazil_robust::party::Party}::answer]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.answer
  (self : party.Party) (number : Std.U64) (approval : Option party.Approval)
  (letter1 : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party × (Option party.Approval))
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ letter1 ]))
  let digest ← seed_engine.hash.digest (Rust.toStr "frazil-robust/letter") s
  let (i, a, r, o) := self.last
  let (h, o1, o2, s1, v, u, i1, a1, r1, o3, approval1) ←
    if number > i
    then
      do
      let oldest ← party.Party.stepped self letter1
      let («end», self1, approval2) ← party.Party.read self approval letter1
      let r2 ← party.kept «end»
      let o4 ← party.Party.or_new self1 oldest self.used.lists
      ok (self1.holder, self1.salt, self1.ahead, self1.stock, self1.lists,
        self1.used, number, digest, r2, o4, approval2)
    else
      ok (self.holder, self.salt, self.ahead, self.stock, self.lists,
        self.used, i, a, r, o, approval)
  if number != i1
  then
    ok (core.result.Result.Err seed_engine.Abort.Order,
      {
        holder := h,
        salt := o1,
        ahead := o2,
        stock := s1,
        lists := v,
        used := u,
        last := (i1, a1, r1, o3)
      }, approval1)
  else
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 digest a1
    if b
    then
      ok (core.result.Result.Err seed_engine.Abort.Order,
        {
          holder := h,
          salt := o1,
          ahead := o2,
          stock := s1,
          lists := v,
          used := u,
          last := (i1, a1, r1, o3)
        }, approval1)
    else
      let r2 ← party.again r1
      ok (r2,
        {
          holder := h,
          salt := o1,
          ahead := o2,
          stock := s1,
          lists := v,
          used := u,
          last := (i1, a1, r1, o3)
        }, approval1)

/-- [frazil_robust::party::{frazil_robust::party::Party}::withdraw]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.withdraw_loop.body
  (mark : Std.U64) (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some «at» =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self.lists «at»
    if l.born <= mark
    then
      let l1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
          self.lists «at»
      if l1.held
      then ok (cont (iter1, self))
      else
        let (i, a, _, o1) := self.last
        let self1 ←
          party.Party.close
            {
              self
                with
                last :=
                  (i, a, core.result.Result.Err seed_engine.Abort.Used, o1)
            } «at» party.NONE
        ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [frazil_robust::party::{frazil_robust::party::Party}::withdraw]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.withdraw_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party) (mark : Std.U64)
  :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.withdraw_loop.body mark iter1 self1)
    (iter, self)

/-- [frazil_robust::party::{frazil_robust::party::Party}::withdraw]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.withdraw
  (self : party.Party) (mark : Std.U64) : Result party.Party := do
  let (i, a, r, o) := self.last
  let r1 ←
    match o with
    | none => ok r
    | some born =>
      if born <= mark
      then ok (core.result.Result.Err seed_engine.Abort.Used)
      else ok r
  let i1 := alloc.vec.Vec.len self.lists
  party.Party.withdraw_loop { start := 0#usize, «end» := i1 }
    { self with last := (i, a, r1, o) } mark

/-- [frazil_robust::party::{frazil_robust::party::Party}::forget]: loop body 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.party.Party.forget_loop.body
  (mark : Std.U64) (self : party.Party) :
  Result (ControlFlow party.Party (holder.Holder × (Option
    seed_engine.name.Salt) × (Option ahead.Ahead) × stock.Stock ×
    (alloc.vec.Vec list.List) × party.Used × (Std.U64 × (Array Std.U8 64#usize)
    × (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × (Option Std.U64))))
  := do
  let b ← alloc.vec.Vec.is_empty Global self.lists
  if b
  then
    ok (done (self.holder, self.salt, self.ahead, self.stock, self.lists,
      self.used, self.last))
  else
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self.lists 0#usize
    if l.born <= mark
    then
      let (_, v) ← alloc.vec.Vec.remove Global self.lists 0#usize
      ok (cont { self with lists := v })
    else
      ok (done (self.holder, self.salt, self.ahead, self.stock, self.lists,
        self.used, self.last))

/-- [frazil_robust::party::{frazil_robust::party::Party}::forget]: loop 0:
    Source: 'frazil-robust/src/party.rs' -/
@[rust_loop]
def _root_.frazil_robust.party.Party.forget_loop
  (self : party.Party) (mark : Std.U64) :
  Result (holder.Holder × (Option seed_engine.name.Salt) × (Option ahead.Ahead)
    × stock.Stock × (alloc.vec.Vec list.List) × party.Used × (Std.U64 × (Array
    Std.U8 64#usize) × (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8)) seed_engine.Abort) × (Option Std.U64)))
  := do
  loop
    (fun self1 => party.Party.forget_loop.body mark self1)
    self

/-- [frazil_robust::party::{frazil_robust::party::Party}::forget]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.forget
  (self : party.Party) (mark : Std.U64) : Result party.Party := do
  let self1 ← party.Party.withdraw self mark
  let (h, o, o1, s, v, u, t) ← party.Party.forget_loop self1 mark
  ok
    {
      holder := h,
      salt := o,
      ahead := o1,
      stock := s,
      lists := v,
      used := u,
      last := t
    }

/-- [frazil_robust::party::{frazil_robust::party::Party}::discard]:
    Source: 'frazil-robust/src/party.rs' -/
def _root_.frazil_robust.party.Party.discard (self : party.Party) : Result party.Party := do
  let s ← stock.Stock.Insts.CoreDefaultDefault.default
  let a := Array.repeat 64#usize 0#u8
  let v ← alloc.vec.Vec.clear Global self.lists
  ok
    {
      self
        with
        salt := none,
        ahead := none,
        stock := s,
        lists := v,
        last :=
          (0#u64, a, core.result.Result.Err seed_engine.Abort.Order, none)
    }

end frazil_robust
