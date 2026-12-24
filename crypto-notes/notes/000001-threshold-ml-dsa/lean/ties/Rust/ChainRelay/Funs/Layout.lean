-- Written by code/translate.sh from the crate chain-relay. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainRelay.Types
import Rust.ChainRelay.Ext
import Rust.ChainRelay.Funs.CoreSrcSliceCmp
import Rust.ChainRelay.Funs.Wire
import Rust.Std.Extra.Cow
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_relay

variable [X : Ext]

/-- [chain_relay::layout::NOBODY]
    Source: 'relay/src/layout.rs' -/
@[global_simps, irreducible] def _root_.chain_relay.layout.NOBODY : Std.U32 := core.num.U32.MAX

/-- [chain_relay::layout::{impl core::clone::Clone for chain_relay::layout::Shape}::clone]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Shape.Insts.CoreCloneClone.clone
  (self : layout.Shape) : Result layout.Shape := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.signers
  let i ← lift (core.clone.impls.CloneUsize.clone self.part)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.head)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.tail)
  ok { signers := v, part := i, head := i1, tail := i2 }

/-- Trait implementation: [chain_relay::layout::{impl core::clone::Clone for chain_relay::layout::Shape}]
    Source: 'relay/src/layout.rs' -/
@[reducible]
def _root_.chain_relay.layout.Shape.Insts.CoreCloneClone : core.clone.Clone layout.Shape := {
  clone := layout.Shape.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_relay::layout::{impl core::marker::StructuralPartialEq for chain_relay::layout::Shape}]
    Source: 'relay/src/layout.rs' -/
@[reducible]
def _root_.chain_relay.layout.Shape.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq layout.Shape := {
}

/-- [chain_relay::layout::{impl core::cmp::PartialEq<chain_relay::layout::Shape> for chain_relay::layout::Shape}::eq]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Shape.Insts.CoreCmpPartialEqShape.eq
  (self : layout.Shape) (other : layout.Shape) : Result Bool := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 self.signers
      other.signers
  if b
  then
    if self.part = other.part
    then
      if self.head = other.head
      then ok (self.tail = other.tail)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [chain_relay::layout::{impl core::cmp::PartialEq<chain_relay::layout::Shape> for chain_relay::layout::Shape}]
    Source: 'relay/src/layout.rs' -/
@[reducible]
impl_def layout.Shape.Insts.CoreCmpPartialEqShape : core.cmp.PartialEq
  layout.Shape layout.Shape := {
  eq := layout.Shape.Insts.CoreCmpPartialEqShape.eq
  ne := core.cmp.PartialEq.ne.trait_default
    layout.Shape.Insts.CoreCmpPartialEqShape
}

/-- [chain_relay::layout::{impl core::cmp::Eq for chain_relay::layout::Shape}::assert_fields_are_eq]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Shape.Insts.CoreCmpEq.assert_fields_are_eq
  (self : layout.Shape) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_relay::layout::{impl core::cmp::Eq for chain_relay::layout::Shape}]
    Source: 'relay/src/layout.rs' -/
@[reducible]
def _root_.chain_relay.layout.Shape.Insts.CoreCmpEq : core.cmp.Eq layout.Shape := {
  partialEqInst := layout.Shape.Insts.CoreCmpPartialEqShape
  assert_fields_are_eq := layout.Shape.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_relay::layout::Layout::arrange]:
    Source: 'relay/src/layout.rs' -/
@[trait_default]
def _root_.chain_relay.layout.Layout.arrange.default
  {Self : Type} (self : Self) (_n : Std.Usize) (body : Slice Std.U8) :
  Result (Option (alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)))
  := do
  ok (some (alloc.borrow.Cow.Borrowed body))

/-- [chain_relay::layout::Layout::restore]:
    Source: 'relay/src/layout.rs' -/
@[trait_default]
def _root_.chain_relay.layout.Layout.restore.default
  {Self : Type} (self : Self) (_n : Std.Usize) (arranged : Slice Std.U8) :
  Result (Option (alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)))
  := do
  ok (some (alloc.borrow.Cow.Borrowed arranged))

/-- [chain_relay::layout::{impl core::clone::Clone for chain_relay::layout::Lists}::clone]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Lists.Insts.CoreCloneClone.clone
  (self : layout.Lists) : Result layout.Lists := do
  ok self

/-- Trait implementation: [chain_relay::layout::{impl core::clone::Clone for chain_relay::layout::Lists}]
    Source: 'relay/src/layout.rs' -/
@[reducible]
def _root_.chain_relay.layout.Lists.Insts.CoreCloneClone : core.clone.Clone layout.Lists := {
  clone := layout.Lists.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_relay::layout::{impl core::marker::Copy for chain_relay::layout::Lists}]
    Source: 'relay/src/layout.rs' -/
@[reducible]
def _root_.chain_relay.layout.Lists.Insts.CoreMarkerCopy : core.marker.Copy layout.Lists := {
  cloneInst := layout.Lists.Insts.CoreCloneClone
}

/-- [chain_relay::layout::COUNT]
    Source: 'relay/src/layout.rs' -/
@[global_simps, irreducible] def _root_.chain_relay.layout.COUNT : Std.Usize := 5#usize

/-- [chain_relay::layout::REST]
    Source: 'relay/src/layout.rs' -/
@[global_simps, irreducible] def _root_.chain_relay.layout.REST : Std.Usize := 256#usize

/-- [chain_relay::layout::places]: loop body 0:
    Source: 'relay/src/layout.rs' -/
@[rust_loop_body]
def _root_.chain_relay.layout.places_loop.body
  (bits : Slice Bool) (iter : core.ops.range.Range Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast .Usize i)
    let b ← Slice.index_usize bits i1
    if b
    then let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [chain_relay::layout::places]: loop 0:
    Source: 'relay/src/layout.rs' -/
@[rust_loop]
def _root_.chain_relay.layout.places_loop
  (iter : core.ops.range.Range Std.U32) (bits : Slice Bool)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => layout.places_loop.body bits iter1 out1)
    (iter, out)

/-- [chain_relay::layout::places]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.places (bits : Slice Bool) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len bits
  let i1 ← lift (UScalar.cast .U32 i)
  layout.places_loop { start := 0#u32, «end» := i1 } bits (alloc.vec.Vec.new
    Std.U32)

/-- [chain_relay::layout::{chain_relay::layout::Lists}::ML_DSA_65]
    Source: 'relay/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.chain_relay.layout.Lists.ML_DSA_65 : layout.Lists :=
  {
    before := 0#usize,
    width := 2#usize,
    after := 0#usize,
    part := 3309#usize,
    offset := 0#usize
  }

/-- [chain_relay::layout::{chain_relay::layout::Lists}::ED25519]
    Source: 'relay/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.chain_relay.layout.Lists.ED25519 : layout.Lists :=
  {
    before := 0#usize,
    width := 8#usize,
    after := 0#usize,
    part := 64#usize,
    offset := 0#usize
  }

/-- [chain_relay::layout::{chain_relay::layout::Lists}::signers]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Lists.signers
  (self : layout.Lists) (n : Std.Usize) (bytes1 : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec Std.U32) × Std.Usize))
  := do
  let bits_at ← self.before + self.width
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      bytes1 { start := self.before, «end» := bits_at }
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (UScalar.cast .U64 n)
    let a ← lift (core.num.U64.to_be_bytes i)
    let i1 ← 8#usize - self.width
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
        { start := i1 }
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) val s
    if b
    then ok none
    else
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
          { start := bits_at }
      let o1 ← wire.read_bits s1 n
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s2 := alloc.vec.Vec.deref val1
        let signers ← layout.places s2
        let i2 := alloc.vec.Vec.len signers
        let i3 ← n - 1#usize
        let i4 ← i3 / 3#usize
        let i5 ← n - i4
        let i6 ← core.num.Usize.div_ceil n 8#usize
        let i7 ← bits_at + i6
        core.bool.Bool.then_some (i2 >= i5) (signers, i7)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((alloc.vec.Vec Std.U32) × Std.Usize) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec Std.U32) × Std.Usize) residual

/-- [chain_relay::layout::{impl chain_relay::layout::Layout for chain_relay::layout::Lists}::part]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Lists.Insts.Chain_relayLayoutLayout.part
  (self : layout.Lists) (signature : Slice Std.U8) :
  Result (Option (Slice Std.U8))
  := do
  let «end» ← self.offset + self.part
  let i := Slice.len signature
  let i1 ← «end» + layout.REST
  if i <= i1
  then
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      signature { start := self.offset, «end» }
  else ok none

/-- [chain_relay::layout::{impl chain_relay::layout::Layout for chain_relay::layout::Lists}::shape]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Lists.Insts.Chain_relayLayoutLayout.shape
  (self : layout.Lists) (n : Std.Usize) (frame : Slice Std.U8) :
  Result (Option layout.Shape)
  := do
  let o ← layout.Lists.signers self n frame
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (signers, «end») := val
    let i := Slice.len frame
    let o1 ← lift (Usize.checked_sub i self.after)
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let fits : Bool ←
        if «end» <= val1
        then do
             let i1 ← «end» + layout.COUNT
             ok (val1 <= i1)
        else ok false
      core.bool.Bool.then_some fits
        ({ signers, part := self.part, head := val1, tail := self.after } :
        layout.Shape)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        layout.Shape residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      layout.Shape residual

/-- [chain_relay::layout::{impl chain_relay::layout::Layout for chain_relay::layout::Lists}::frame]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Lists.Insts.Chain_relayLayoutLayout.frame
  (self : layout.Lists) (n : Std.Usize) (body : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← layout.Lists.signers self n body
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (signers, _) := val
    let i := Slice.len body
    let o1 ← lift (Usize.checked_sub i self.after)
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 := alloc.vec.Vec.len signers
      let i2 ← i1 * self.part
      let o2 ← lift (Usize.checked_sub val1 i2)
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
            { «end» := val2 }
        let frame ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
            { start := val1 }
        let frame1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 frame s1
        ok (some frame1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec Std.U8) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U8) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- Trait implementation: [chain_relay::layout::{impl chain_relay::layout::Layout for chain_relay::layout::Lists}]
    Source: 'relay/src/layout.rs' -/
@[reducible]
def _root_.chain_relay.layout.Lists.Insts.Chain_relayLayoutLayout : layout.Layout layout.Lists
  := {
  corecloneCloneInst := layout.Lists.Insts.CoreCloneClone
  arrange := layout.Layout.arrange.default
  restore := layout.Layout.restore.default
  frame := layout.Lists.Insts.Chain_relayLayoutLayout.frame
  shape := layout.Lists.Insts.Chain_relayLayoutLayout.shape
  part := layout.Lists.Insts.Chain_relayLayoutLayout.part
}

/-- [chain_relay::layout::{impl core::clone::Clone for chain_relay::layout::Whole}::clone]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Whole.Insts.CoreCloneClone.clone
  (self : layout.Whole) : Result layout.Whole := do
  ok self

/-- Trait implementation: [chain_relay::layout::{impl core::clone::Clone for chain_relay::layout::Whole}]
    Source: 'relay/src/layout.rs' -/
@[reducible]
def _root_.chain_relay.layout.Whole.Insts.CoreCloneClone : core.clone.Clone layout.Whole := {
  clone := layout.Whole.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_relay::layout::{impl core::marker::Copy for chain_relay::layout::Whole}]
    Source: 'relay/src/layout.rs' -/
@[reducible]
def _root_.chain_relay.layout.Whole.Insts.CoreMarkerCopy : core.marker.Copy layout.Whole := {
  cloneInst := layout.Whole.Insts.CoreCloneClone
}

/-- [chain_relay::layout::{impl chain_relay::layout::Layout for chain_relay::layout::Whole}::part]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Whole.Insts.Chain_relayLayoutLayout.part
  (self : layout.Whole) (s : Slice Std.U8) :
  Result (Option (Slice Std.U8))
  := do
  ok none

/-- [chain_relay::layout::{impl chain_relay::layout::Layout for chain_relay::layout::Whole}::shape]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Whole.Insts.Chain_relayLayoutLayout.shape
  (self : layout.Whole) (i : Std.Usize) (frame : Slice Std.U8) :
  Result (Option layout.Shape)
  := do
  let i1 := Slice.len frame
  if i1 != 4#usize
  then ok none
  else
    let i2 ← Slice.index_usize frame 0#usize
    let i3 ← Slice.index_usize frame 1#usize
    let i4 ← Slice.index_usize frame 2#usize
    let i5 ← Slice.index_usize frame 3#usize
    let i6 ←
      lift (core.num.U32.from_be_bytes (Array.make 4#usize [ i2, i3, i4, i5 ]))
    let part ← lift (UScalar.cast .Usize i6)
    let s ← lift (Array.to_slice (Array.make 1#usize [ layout.NOBODY ]))
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    core.bool.Bool.then_some (part <= self.max)
      ({ signers := v, part, head := 0#usize, tail := 0#usize } : layout.Shape)

/-- [chain_relay::layout::{impl chain_relay::layout::Layout for chain_relay::layout::Whole}::frame]:
    Source: 'relay/src/layout.rs' -/
def _root_.chain_relay.layout.Whole.Insts.Chain_relayLayoutLayout.frame
  (self : layout.Whole) (i : Std.Usize) (body : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i1 := Slice.len body
  let i2 ← lift (UScalar.cast .Usize core.num.U32.MAX)
  if i1 > i2
  then ok none
  else
    let i3 := Slice.len body
    let i4 ← lift (UScalar.cast .U32 i3)
    let a ← lift (core.num.U32.to_be_bytes i4)
    let s ← lift (Array.to_slice a)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (some v)

/-- Trait implementation: [chain_relay::layout::{impl chain_relay::layout::Layout for chain_relay::layout::Whole}]
    Source: 'relay/src/layout.rs' -/
@[reducible]
def _root_.chain_relay.layout.Whole.Insts.Chain_relayLayoutLayout : layout.Layout layout.Whole
  := {
  corecloneCloneInst := layout.Whole.Insts.CoreCloneClone
  arrange := layout.Layout.arrange.default
  restore := layout.Layout.restore.default
  frame := layout.Whole.Insts.Chain_relayLayoutLayout.frame
  shape := layout.Whole.Insts.Chain_relayLayoutLayout.shape
  part := layout.Whole.Insts.Chain_relayLayoutLayout.part
}

end chain_relay
