-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.CoreSrcArrayEquality
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Group
import Rust.Ogive.Funs.Keeper
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Pool
import Rust.Ogive.Funs.RimeSrcParts
import Rust.Ogive.Funs.Sets
import Rust.Ogive.Funs.Switch
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.SignedFromByte
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::chain::{ogive::chain::Chain}::new]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.Chain.new : Result chain.Chain := do
  let a := Array.repeat 64#usize 0#u8
  let w ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  ok
    {
      ch := w,
      far := (alloc.vec.Vec.new (wipe.Wiped (Array Std.U8 32#usize))),
      places := (alloc.vec.Vec.new chain.Place)
    }

/-- [ogive::chain::across]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.across
  (form : params.Form) (link1 : Array Std.U8 32#usize)
  (d1 : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let b ← switch.kept switch.Rule.Across
  if b
  then
    let s ←
      lift (Array.to_slice
        (Array.make 6#usize [ 97#u8, 99#u8, 114#u8, 111#u8, 115#u8, 115#u8 ]))
    let f ← frame.h form s
    let s1 ← lift (Array.to_slice link1)
    let f1 ← frame.Framed.part f s1
    let s2 ← lift (Array.to_slice d1)
    let f2 ← frame.Framed.part f1 s2
    frame.Framed.secret 32#usize f2
  else
    let a := Array.repeat 32#usize 0#u8
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [ogive::list::opened]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.opened
  (g : group.Group) (d1 : Array Std.U8 64#usize) (coin : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 111#u8, 112#u8, 101#u8, 110#u8, 101#u8, 100#u8 ]))
  let f ← frame.h g.terms.form s
  let s1 ← lift (Array.to_slice d1)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.part f1 coin
  frame.Framed.public 64#usize f2

/-- [ogive::list::half]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.half
  (link1 : link.Link) (d1 : Array Std.U8 64#usize) (l : Std.U16) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 104#u8, 97#u8, 108#u8, 102#u8 ]))
  let f ← link.Link.stream link1 s
  let s1 ← lift (Array.to_slice d1)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 l
  frame.Framed.secret 32#usize f2

/-- [ogive::list::shift]: loop body 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.shift_loop.body
  (b : Array Std.U8 1536#usize) (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.I32 256#usize))
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (y, «at»))
  | some m =>
    let i ← m / 2#usize
    let i1 ← Array.index_usize b i
    let i2 ← m % 2#usize
    let i3 ← 4#usize * i2
    let i4 ← i1 >>> i3
    let v ← lift (i4 &&& 15#u8)
    if v < 9#u8
    then
      let i5 ← 256#usize * params.L1
      if «at» < i5
      then
        let i6 ← I32.Insts.CoreConvertFromU8.from v
        let x ← 4#i32 - i6
        let i7 ← «at» / 256#usize
        let (a, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I32 256#usize)) y i7
        let i8 ← «at» % 256#usize
        let a1 ← Array.update a i8 x
        let at1 ← «at» + 1#usize
        let v1 := index_mut_back a1
        ok (cont (iter1, v1, at1))
      else ok (cont (iter1, y, «at»))
    else ok (cont (iter1, y, «at»))

/-- [ogive::list::shift]: loop 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.shift_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 1536#usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, y1, at1) => list.shift_loop.body b iter1 y1 at1)
    (iter, y, «at»)

/-- [ogive::list::shift]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.shift
  (g : group.Group) (coin : Slice Std.U8) (d1 : Array Std.U8 64#usize)
  (k : Std.Usize) :
  Result (Option (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 115#u8, 104#u8, 105#u8, 102#u8, 116#u8 ]))
  let f ← frame.h g.terms.form s
  let f1 ← frame.Framed.part f coin
  let s1 ← lift (Array.to_slice d1)
  let f2 ← frame.Framed.part f1 s1
  let i ← lift (UScalar.cast .U16 k)
  let f3 ← frame.Framed.word f2 i
  let b ← frame.Framed.public 1536#usize f3
  let a := Array.repeat 256#usize 0#i32
  let y ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      params.L1
  let s2 ← lift (Array.to_slice b)
  let i1 := Slice.len s2
  let i2 ← 2#usize * i1
  let (y1, «at») ←
    list.shift_loop { start := 0#usize, «end» := i2 } b y 0#usize
  let i3 ← 256#usize * params.L1
  if «at» = i3
  then ok (some y1)
  else ok none

/-- [ogive::list::pick]: loop body 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.pick_loop0.body
  (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (lifted : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lifted)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) y l
    let a1 ← mldsa.ring.lifted a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) lifted l
    let lifted1 := index_mut_back a1
    ok (cont (iter1, lifted1))

/-- [ogive::list::pick]: loop 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.pick_loop0
  (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (lifted : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, lifted1) => list.pick_loop0.body y iter1 lifted1)
    (iter, lifted)

/-- [ogive::list::pick]: loop body 1:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.pick_loop1.body
  (w : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) sum l
    let a1 ← Slice.index_usize w l
    let a2 ← mldsa.ring.add_assign a a1
    let sum1 := index_mut_back a2
    ok (cont (iter1, sum1))

/-- [ogive::list::pick]: loop 1:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.pick_loop1
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 256#usize))
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => list.pick_loop1.body w iter1 sum1)
    (iter, sum)

/-- [ogive::list::pick]: loop body 2:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.pick_loop2.body
  (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (lifted : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lifted)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) y l
    let a1 ← mldsa.ring.lifted a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) lifted l
    let lifted1 := index_mut_back a1
    ok (cont (iter1, lifted1))

/-- [ogive::list::pick]: loop 2:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.pick_loop2
  (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (lifted : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, lifted1) => list.pick_loop2.body y iter1 lifted1)
    (iter, lifted)

/-- [ogive::list::pick]: loop body 3:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.pick_loop3.body
  (w : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) sum l
    let a1 ← Slice.index_usize w l
    let a2 ← mldsa.ring.add_assign a a1
    let sum1 := index_mut_back a2
    ok (cont (iter1, sum1))

/-- [ogive::list::pick]: loop 3:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.pick_loop3
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 256#usize))
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => list.pick_loop3.body w iter1 sum1)
    (iter, sum)

/-- [ogive::list::pick]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.pick
  (g : group.Group) (mu : Array Std.U8 64#usize)
  (w : Slice (Array Std.U32 256#usize)) (coin : Slice Std.U8)
  (d1 : Array Std.U8 64#usize) (k : Std.Usize) :
  Result (Option (group.Pick × (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  let o ← list.shift g coin d1 k
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← switch.kept switch.Rule.Picks
    if b
    then
      let a := Array.repeat 256#usize 0#u32
      let lifted ←
        alloc.vec.from_elem (core.clone.CloneArray 256#usize
          core.clone.CloneU32) a params.L1
      let a1 := Array.repeat 256#usize 0#u32
      let sum ←
        alloc.vec.from_elem (core.clone.CloneArray 256#usize
          core.clone.CloneU32) a1 params.K2
      let lifted1 ←
        list.pick_loop0 { start := 0#usize, «end» := params.L1 } val lifted
      let s := alloc.vec.Vec.deref lifted1
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
      let s2 ← mldsa.ring.Matrix.times g.a s s1
      let sum1 := deref_mut_back s2
      let sum2 ←
        list.pick_loop1 { start := 0#usize, «end» := params.K2 } w sum1
      let s3 := alloc.vec.Vec.deref sum2
      let o1 ← group.Group.steer g mu s3
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (some (val1, val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (group.Pick × (alloc.vec.Vec (Array Std.I32 256#usize))) residual
    else
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I32 256#usize)) val 0#usize
      let i ← Array.index_usize a 0#usize
      let i1 ← i % 3#i32
      if i1 = 0#i32
      then ok none
      else
        let a1 := Array.repeat 256#usize 0#u32
        let lifted ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a1 params.L1
        let a2 := Array.repeat 256#usize 0#u32
        let sum ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a2 params.K2
        let lifted1 ←
          list.pick_loop2 { start := 0#usize, «end» := params.L1 } val lifted
        let s := alloc.vec.Vec.deref lifted1
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
        let s2 ← mldsa.ring.Matrix.times g.a s s1
        let sum1 := deref_mut_back s2
        let sum2 ←
          list.pick_loop3 { start := 0#usize, «end» := params.K2 } w sum1
        let s3 := alloc.vec.Vec.deref sum2
        let o1 ← group.Group.steer g mu s3
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (some (val1, val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (group.Pick × (alloc.vec.Vec (Array Std.I32 256#usize))) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (group.Pick × (alloc.vec.Vec (Array Std.I32 256#usize))) residual

/-- [ogive::list::{ogive::list::List}::pick]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.List.pick
  (self : list.List) (g : group.Group) (k : Std.Usize) :
  Result (Option group.Pick)
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Attempt)
      self.attempts k
  let s := alloc.vec.Vec.deref a.w
  let s1 := alloc.vec.Vec.deref self.coin
  let o ← list.pick g self.mu s s1 self.d1 k
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (p, _) := val
    ok (some p)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      group.Pick residual

/-- [ogive::list::{impl core::cmp::PartialEq<ogive::list::Step> for ogive::list::Step}::eq]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.Step.Insts.CoreCmpPartialEqStep.eq
  (self : list.Step) (other : list.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [ogive::list::name_of]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.name_of
  (d : Array Std.U8 64#usize) : Result (Array Std.U8 16#usize) := do
  let out := Array.repeat 16#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) d
      { «end» := 16#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [ogive::list::{ogive::list::Asked}::places]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.Asked.places (self : list.Asked) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.attempts)

/-- [ogive::list::{impl core::clone::Clone for ogive::list::Step}::clone]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.Step.Insts.CoreCloneClone.clone
  (self : list.Step) : Result list.Step := do
  ok self

/-- Trait implementation: [ogive::list::{impl core::clone::Clone for ogive::list::Step}]
    Source: 'ogive/src/list.rs' -/
@[reducible]
def _root_.ogive.list.Step.Insts.CoreCloneClone : core.clone.Clone list.Step := {
  clone := list.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ogive::list::{impl core::marker::Copy for ogive::list::Step}]
    Source: 'ogive/src/list.rs' -/
@[reducible]
def _root_.ogive.list.Step.Insts.CoreMarkerCopy : core.marker.Copy list.Step := {
  cloneInst := list.Step.Insts.CoreCloneClone
}

/-- Trait implementation: [ogive::list::{impl core::marker::StructuralPartialEq for ogive::list::Step}]
    Source: 'ogive/src/list.rs' -/
@[reducible]
def _root_.ogive.list.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq list.Step := {
}

/-- Trait implementation: [ogive::list::{impl core::cmp::PartialEq<ogive::list::Step> for ogive::list::Step}]
    Source: 'ogive/src/list.rs' -/
@[reducible]
impl_def list.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq list.Step
  list.Step := {
  eq := list.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    list.Step.Insts.CoreCmpPartialEqStep
}

/-- [ogive::list::{impl core::cmp::Eq for ogive::list::Step}::assert_fields_are_eq]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : list.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [ogive::list::{impl core::cmp::Eq for ogive::list::Step}]
    Source: 'ogive/src/list.rs' -/
@[reducible]
def _root_.ogive.list.Step.Insts.CoreCmpEq : core.cmp.Eq list.Step := {
  partialEqInst := list.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := list.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [ogive::list::read_attempts]: loop body 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.read_attempts_loop.body
  (b : Slice Std.U8) (pools : Slice (Array Std.U8 16#usize)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16)) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((Array Std.U8 16#usize) × Std.U16)) × Bool) ((alloc.vec.Vec ((Array Std.U8
    16#usize) × Std.U16)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some k =>
    let i ← 3#usize * k
    let i1 ← «at» + i
    let i2 ← Slice.index_usize b i1
    let p ← lift (core.convert.num.FromUsizeU8.from i2)
    let i3 ← 3#usize * k
    let i4 ← «at» + i3
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize b i5
    let i7 ← 3#usize * k
    let i8 ← «at» + i7
    let i9 ← i8 + 2#usize
    let i10 ← Slice.index_usize b i9
    let j ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i6, i10 ]))
    let i11 := Slice.len pools
    if p < i11
    then
      let a ← Slice.index_usize pools p
      let out1 ← alloc.vec.Vec.push out (a, j)
      ok (cont (iter1, out1, fine))
    else ok (cont (iter1, out, false))

/-- [ogive::list::read_attempts]: loop 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.read_attempts_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (pools : Slice (Array Std.U8 16#usize))
  (out : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16)) («at» : Std.Usize)
  (fine : Bool) :
  Result ((alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16)) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => list.read_attempts_loop.body b pools «at»
      iter1 out1 fine1)
    (iter, out, fine)

/-- [ogive::list::read_attempts]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.read_attempts
  (r : pack.Reader) (b : Slice Std.U8) (pools : Slice (Array Std.U8 16#usize))
  :
  Result ((core.result.Result (alloc.vec.Vec ((Array Std.U8 16#usize) ×
    Std.U16)) Abort) × pack.Reader)
  := do
  let (r1, r2) ← pack.Reader.byte r b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let count ← lift (core.convert.num.FromUsizeU8.from val)
    if count < 1#usize
    then ok (core.result.Result.Err Abort.Malformed, r2)
    else
      if count > params.PLACES
      then ok (core.result.Result.Err Abort.Malformed, r2)
      else
        let i ← 3#usize * count
        let (r3, r4) ← pack.Reader.skip r2 b i
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (out, fine) ←
            list.read_attempts_loop { start := 0#usize, «end» := count } b
              pools (alloc.vec.Vec.new ((Array Std.U8 16#usize) × Std.U16))
              val1 true
          if fine
          then ok (core.result.Result.Ok out, r4)
          else ok (core.result.Result.Err Abort.Malformed, r4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16))
              (core.convert.FromSame Abort) residual
          ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16))
        (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [ogive::list::put_names]: loop body 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.put_names_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 16#usize))) (alloc.vec.Vec (Array Std.U8 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let «name» := Array.repeat 16#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
    let i ← 16#usize * m
    let i1 ← «at» + i
    let i2 ← m + 1#usize
    let i3 ← 16#usize * i2
    let i4 ← «at» + i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let name1 := to_slice_mut_back s2
    let out1 ← alloc.vec.Vec.push out name1
    ok (cont (iter1, out1))

/-- [ogive::list::put_names]: loop 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.put_names_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  loop
    (fun (iter1, out1) => list.put_names_loop.body b «at» iter1 out1)
    (iter, out)

/-- [ogive::list::put_names]:
    Source: 'ogive/src/list.rs' -/
@[reducible]
def _root_.ogive.list.put_names
  (b : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  list.put_names_loop { start := 0#usize, «end» := count } b «at» out

/-- [ogive::list::read_list]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.read_list
  (b : Slice Std.U8) : Result (core.result.Result list.Asked Abort) := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 16#usize r b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pack.Reader.word r2 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pack.Reader.word r4 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← pack.Reader.byte r6 b
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let slots ← lift (core.convert.num.FromUsizeU8.from val3)
          let (r9, r10) ← pack.Reader.byte r8 b
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let further ← lift (core.convert.num.FromUsizeU8.from val4)
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ val ] : Array
                (Array Std.U8 16#usize) 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let i ← 16#usize * further
            let (r11, r12) ← pack.Reader.skip r10 b i
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let ret1 ← list.put_names b val5 further ret
              let s := alloc.vec.Vec.deref ret1
              let (r13, r14) ← list.read_attempts r12 b s
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r13
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let (r15, r16) ← pack.Reader.byte r14 b
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r15
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  let len ← lift (core.convert.num.FromUsizeU8.from val7)
                  let (r17, r18) ← pack.Reader.take r16 b len
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r17
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val8 =>
                    let (r19, _) ← pack.Reader.rest r18 b
                    let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r19
                    match cf9 with
                    | core.ops.control_flow.ControlFlow.Continue val9 =>
                      ok (core.result.Result.Ok
                        {
                          set := val1,
                          approvers := val2,
                          ctx := val8,
                          msg := val9,
                          pool := val,
                          slots,
                          attempts := val6
                        })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        list.Asked (core.convert.FromSame Abort) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      list.Asked (core.convert.FromSame Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    list.Asked (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  list.Asked (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                list.Asked (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              list.Asked (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            list.Asked (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          list.Asked (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        list.Asked (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      list.Asked (core.convert.FromSame Abort) residual

/-- [ogive::list::digest]: loop body 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.digest_loop.body
  (v : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16))
  (contents : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (d : frame.Framed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × frame.Framed)
    frame.Framed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some k =>
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        16#usize) × Std.U16)) v k
    let f ← frame.Framed.word d i
    let a ← Slice.index_usize contents k
    let s ← lift (Array.to_slice a)
    let d1 ← frame.Framed.part f s
    ok (cont (iter1, d1))

/-- [ogive::list::digest]: loop 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.digest_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16))
  (contents : Slice (Array Std.U8 64#usize)) (d : frame.Framed) :
  Result frame.Framed
  := do
  loop
    (fun (iter1, d1) => list.digest_loop.body v contents iter1 d1)
    (iter, d)

/-- [ogive::list::digest]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.digest
  (g : group.Group) (pid : Array Std.U8 64#usize) (x : list.Asked)
  (mu : Array Std.U8 64#usize) (contents : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 108#u8, 105#u8, 115#u8, 116#u8 ]))
  let f ← frame.h g.terms.form s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice pid)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 x.set
  let d ← frame.Framed.word f3 x.approvers
  let i ← lift (UScalar.cast .U16 x.slots)
  let b ← switch.kept switch.Rule.Number
  let i1 ← lift (core.convert.num.FromU16Bool.from b)
  let i2 ← i * i1
  let f4 ← frame.Framed.word d i2
  let s3 ← lift (Array.to_slice mu)
  let d1 ← frame.Framed.part f4 s3
  let i3 := Slice.len contents
  let d2 ←
    list.digest_loop { start := 0#usize, «end» := i3 } x.attempts contents d1
  frame.Framed.public 64#usize d2

/-- [ogive::list::{ogive::keeper::Keeper}::find_free]: loop body 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.Keeper.find_free_loop.body
  (self : keeper.Keeper) (x : ((Array Std.U8 16#usize) × Std.U16))
  (s : Std.U16) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.free
  if «at» < i
  then
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keeper.Attempt) self.free «at»
    let (a1, i1) := x
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a.pool a1
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          keeper.Attempt) self.free «at»
      if a2.j != i1
      then let at1 ← «at» + 1#usize
           ok (cont at1)
      else
        let a3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            keeper.Attempt) self.free «at»
        if a3.set != s
        then let at1 ← «at» + 1#usize
             ok (cont at1)
        else ok (done «at»)
  else ok (done «at»)

/-- [ogive::list::{ogive::keeper::Keeper}::find_free]: loop 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.Keeper.find_free_loop
  (self : keeper.Keeper) (x : ((Array Std.U8 16#usize) × Std.U16))
  (s : Std.U16) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => list.Keeper.find_free_loop.body self x s at1)
    «at»

/-- [ogive::list::{ogive::keeper::Keeper}::find_free]:
    Source: 'ogive/src/list.rs' -/
@[reducible]
def _root_.ogive.list.Keeper.find_free
  (self : keeper.Keeper) (x : ((Array Std.U8 16#usize) × Std.U16))
  (s : Std.U16) :
  Result Std.Usize
  := do
  list.Keeper.find_free_loop self x s 0#usize

/-- [ogive::list::{ogive::keeper::Keeper}::contents]: loop body 1:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.Keeper.contents_loop0_loop0.body
  (v : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some m =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        16#usize) × Std.U16)) v m
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        16#usize) × Std.U16)) v k
    let b ←
      Pair.Insts.CoreCmpPartialEqPair.ne (Array.Insts.CoreCmpPartialEqArray
        16#usize core.cmp.PartialEqU8) core.cmp.PartialEqU16 p p1
    ok (cont (iter1, fine && b))

/-- [ogive::list::{ogive::keeper::Keeper}::contents]: loop 1:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.Keeper.contents_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16)) (k : Std.Usize)
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => list.Keeper.contents_loop0_loop0.body v k iter1
      fine1)
    (iter, fine)

/-- [ogive::list::{ogive::keeper::Keeper}::contents]: loop body 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.Keeper.contents_loop0.body
  (self : keeper.Keeper) (i : Std.U16)
  (v : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (core.result.Result (alloc.vec.Vec (Array Std.U8
    64#usize)) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some k =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        16#usize) × Std.U16)) v k
    let «at» ← list.Keeper.find_free self p i
    let i1 := alloc.vec.Vec.len self.free
    let fine ←
      list.Keeper.contents_loop0_loop0 { start := 0#usize, «end» := k } v k
        («at» < i1)
    if fine
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          keeper.Attempt) self.free «at»
      let out1 ← alloc.vec.Vec.push out a.ct
      ok (cont (iter1, out1))
    else ok (done (core.result.Result.Err Abort.Refused))

/-- [ogive::list::{ogive::keeper::Keeper}::contents]: loop 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.Keeper.contents_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keeper.Keeper) (i : Std.U16)
  (v : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize)) Abort)
  := do
  loop
    (fun (iter1, out1) => list.Keeper.contents_loop0.body self i v iter1 out1)
    (iter, out)

/-- [ogive::list::{ogive::keeper::Keeper}::contents]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.Keeper.contents
  (self : keeper.Keeper) (x : list.Asked) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize)) Abort)
  := do
  let i := alloc.vec.Vec.len x.attempts
  list.Keeper.contents_loop0 { start := 0#usize, «end» := i } self x.set
    x.attempts (alloc.vec.Vec.new (Array Std.U8 64#usize))

/-- [ogive::stage::{ogive::stage::Stage}::new]:
    Source: 'ogive/src/stage.rs' -/
def _root_.ogive.stage.Stage.new (d1 : Array Std.U8 64#usize) : Result stage.Stage := do
  let kits ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pool.Kit.Insts.ZeroizeZeroize) (alloc.vec.Vec.new pool.Kit)
  let o ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 2#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (Array Std.U8
      2#usize))
  let a := Array.repeat 32#usize 0#u8
  let «seal» ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let w ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) d1
  ok
    {
      d := w,
      pb := d1,
      places := (alloc.vec.Vec.new Std.Usize),
      picks := (alloc.vec.Vec.new group.Pick),
      kits,
      o,
      «seal»,
      called := 0#usize
    }

/-- [ogive::list::{ogive::keeper::Keeper}::listed]: loop body 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.Keeper.listed_loop0.body
  (i : Std.U16) (v : alloc.vec.Vec link.Link) (d1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link) v m
    let w ← list.half l d1 i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [ogive::list::{ogive::keeper::Keeper}::listed]: loop 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.Keeper.listed_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U16)
  (v : alloc.vec.Vec link.Link) (d1 : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.Keeper.listed_loop0.body i v d1 iter1 out1)
    (iter, out)

/-- [ogive::list::{ogive::keeper::Keeper}::listed]: loop body 1:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.Keeper.listed_loop1.body
  (form : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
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
  (v7 : alloc.vec.Vec pool.Pool) (v8 : alloc.vec.Vec block.Block)
  (v9 : alloc.vec.Vec list.List) (v10 : alloc.vec.Vec (Array Std.U8 16#usize))
  (i4 : Std.U16) (v11 : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16))
  (iter : core.ops.range.Range Std.Usize) (v12 : alloc.vec.Vec keeper.Attempt)
  (attempts : alloc.vec.Vec keeper.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keeper.Attempt) × (alloc.vec.Vec keeper.Attempt)) ((alloc.vec.Vec
    keeper.Attempt) × (alloc.vec.Vec keeper.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v12, attempts))
  | some k =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        16#usize) × Std.U16)) v11 k
    let i5 ←
      list.Keeper.find_free
        {
          s :=
            {
              g :=
                {
                  terms :=
                    { form, row := r, t := i, n := i1, team := i2, blocks := v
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
            },
          pools := v7,
          blocks := v8,
          free := v12,
          lists := v9,
          named := v10
        } p i4
    let (a6, v13) ← alloc.vec.Vec.remove Global v12 i5
    let attempts1 ← alloc.vec.Vec.push attempts a6
    ok (cont (iter1, v13, attempts1))

/-- [ogive::list::{ogive::keeper::Keeper}::listed]: loop 1:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.Keeper.listed_loop1
  (iter : core.ops.range.Range Std.Usize) (form : params.Form) (r : params.Row)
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
  (v7 : alloc.vec.Vec pool.Pool) (v8 : alloc.vec.Vec block.Block)
  (v9 : alloc.vec.Vec keeper.Attempt) (v10 : alloc.vec.Vec list.List)
  (v11 : alloc.vec.Vec (Array Std.U8 16#usize)) (i4 : Std.U16)
  (v12 : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16))
  (attempts : alloc.vec.Vec keeper.Attempt) :
  Result ((alloc.vec.Vec keeper.Attempt) × (alloc.vec.Vec keeper.Attempt))
  := do
  loop
    (fun (iter1, v13, attempts1) => list.Keeper.listed_loop1.body form r i i1
      i2 v a a1 a2 v1 v2 m v3 a3 pk s s1 s2 a4 i3 v4 v5 w v6 a5 v7 v8 v10 v11
      i4 v12 iter1 v13 attempts1)
    (iter, v9, attempts)

/-- [ogive::list::{ogive::keeper::Keeper}::listed]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.Keeper.listed
  (self : keeper.Keeper) (x : list.Asked) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keeper.Keeper)
  := do
  let r ← keeper.Keeper.pool self x.pool
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let pool1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Pool)
        self.pools val
    let b ←
      params.Form.Insts.CoreCmpPartialEqForm.eq self.s.g.terms.form
        params.Form.Slots
    let slots : Bool ←
      if b
      then
        if x.slots >= 1#usize
        then ok (x.slots <= params.SLOTS)
        else ok false
      else ok (x.slots = 0#usize)
    let b1 ←
      params.Form.Insts.CoreCmpPartialEqForm.eq self.s.g.terms.form
        params.Form.Three
    let (pool2, linked) ←
      if b1
      then ok (pool1, true)
      else
        let linked1 := core.option.Option.is_some pool1.link
        ok (pool1, linked1)
    let i ← lift (~~~ x.set)
    let i1 ← lift (x.approvers &&& i)
    let approvers : Bool ←
      if i1 = 0#u16
      then
        do
        let i2 ← sets.size x.approvers
        let i3 ← group.Group.approvers self.s.g
        ok (i2 = i3)
      else ok false
    if x.set != pool2.set
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      if linked
      then
        if approvers
        then
          if slots
          then
            let s := alloc.vec.Vec.deref x.ctx
            let s1 := alloc.vec.Vec.deref x.msg
            let o ← rime.parts.message_hash self.s.g.tr s s1
            let r1 ← core.option.Option.ok_or o Abort.Refused
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let r2 ← list.Keeper.contents self x
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let s2 := alloc.vec.Vec.deref val2
                let d1 ← list.digest self.s.g pool2.pid x val1 s2
                let «name» ← list.name_of d1
                let b2 ← keeper.Keeper.room_for_list self «name»
                if b2
                then
                  let out := alloc.vec.Vec.with_capacity Std.U8 64#usize
                  let i2 := alloc.vec.Vec.len pool2.links
                  let out1 ←
                    list.Keeper.listed_loop0 { start := 0#usize, «end» := i2 }
                      self.s.i pool2.links d1 out
                  let out2 ←
                    match pool2.link with
                    | none => ok out1
                    | some link1 =>
                      do
                      let w ← chain.across self.s.g.terms.form link1 d1
                      let s3 ←
                        core.array.Array.index (core.ops.index.IndexSlice
                          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w
                          ()
                      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1
                        s3
                  let i3 := alloc.vec.Vec.len x.attempts
                  let (v, attempts) ←
                    list.Keeper.listed_loop1 { start := 0#usize, «end» := i3 }
                      self.s.g.terms.form self.s.g.terms.row self.s.g.terms.t
                      self.s.g.terms.n self.s.g.terms.team
                      self.s.g.terms.blocks self.s.g.did self.s.g.gid
                      self.s.g.sid self.s.g.ids self.s.g.images self.s.g.a
                      self.s.g.pk self.s.g.tr self.s.g.public self.s.g.steering
                      self.s.g.sampler self.s.g.scale self.s.g.trials 
                      self.s.i self.s.keys self.s.held self.s.seeds
                      self.s.pieces self.s._fill self.pools self.blocks
                      self.free self.lists self.named x.set x.attempts
                      (alloc.vec.Vec.new keeper.Attempt)
                  let stage1 ← stage.Stage.new d1
                  let chain1 ← chain.Chain.new
                  let v1 ←
                    alloc.vec.Vec.push self.lists
                      ({
                         «name»,
                         pool := x.pool,
                         d1,
                         mu := val1,
                         slots := x.slots,
                         attempts,
                         step := list.Step.Listed,
                         coin := (alloc.vec.Vec.new Std.U8),
                         opened := d1,
                         done := 0#usize,
                         stage := stage1,
                         chain := chain1
                       } : list.List)
                  ok (core.result.Result.Ok out2,
                    { self with free := v, lists := v1 })
                else ok (core.result.Result.Err Abort.Refused, self)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r3, self)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r2, self)
          else ok (core.result.Result.Err Abort.Refused, self)
        else ok (core.result.Result.Err Abort.Refused, self)
      else ok (core.result.Result.Err Abort.Refused, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [ogive::list::{ogive::keeper::Keeper}::list]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.Keeper.list
  (self : keeper.Keeper) (request : Slice Std.U8) (did : Array Std.U8 64#usize)
  (gid : Array Std.U8 64#usize) (party : Std.U16) (set : Std.U16)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keeper.Keeper)
  := do
  let r ← list.read_list request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 did
        self.s.g.did
    if b
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let b1 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 gid
          self.s.g.gid
      if b1
      then ok (core.result.Result.Err Abort.Refused, self)
      else
        if party != self.s.i
        then ok (core.result.Result.Err Abort.Refused, self)
        else
          if val.set != set
          then ok (core.result.Result.Err Abort.Refused, self)
          else
            let b2 ←
              alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne Global
                core.cmp.PartialEqU8 val.ctx ctx
            if b2
            then ok (core.result.Result.Err Abort.Refused, self)
            else
              let b3 ←
                alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne Global
                  core.cmp.PartialEqU8 val.msg msg
              if b3
              then ok (core.result.Result.Err Abort.Refused, self)
              else list.Keeper.listed self val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [ogive::list::{ogive::keeper::Keeper}::decline]: loop body 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.Keeper.decline_loop.body
  (i : Std.U16) (v : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16))
  (iter : core.ops.range.Range Std.Usize) (self : keeper.Keeper) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keeper.Keeper)
    keeper.Keeper)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        16#usize) × Std.U16)) v k
    let «at» ← list.Keeper.find_free self p i
    let i1 := alloc.vec.Vec.len self.free
    if «at» < i1
    then
      let (_, v1) ← alloc.vec.Vec.remove Global self.free «at»
      ok (cont (iter1, { self with free := v1 }))
    else ok (cont (iter1, self))

/-- [ogive::list::{ogive::keeper::Keeper}::decline]: loop 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.Keeper.decline_loop
  (iter : core.ops.range.Range Std.Usize) (self : keeper.Keeper) (i : Std.U16)
  (v : alloc.vec.Vec ((Array Std.U8 16#usize) × Std.U16)) :
  Result keeper.Keeper
  := do
  loop
    (fun (iter1, self1) => list.Keeper.decline_loop.body i v iter1 self1)
    (iter, self)

/-- [ogive::list::{ogive::keeper::Keeper}::decline]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.Keeper.decline
  (self : keeper.Keeper) (request : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keeper.Keeper)
  := do
  let r ← list.read_list request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val.attempts
    let self1 ←
      list.Keeper.decline_loop { start := 0#usize, «end» := i } self 
        val.set val.attempts
    ok (core.result.Result.Ok (), self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [ogive::list::{ogive::keeper::Keeper}::help]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.Keeper.help
  (self : keeper.Keeper) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keeper.Keeper)
  := do
  let r ← list.read_list request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← sets.has val.approvers self.s.i
    if b
    then ok (core.result.Result.Err Abort.Refused, self)
    else list.Keeper.listed self val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

end ogive
