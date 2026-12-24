-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
import Rust.Seed.Funs.Setup
import Rust.Seed.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::log::by]: loop body 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop_body]
def _root_.varve.log.by_loop.body
  (posts : Slice log.Post) (sender : Std.U16)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let p ← Slice.index_usize posts i
    if p.sender = sender
    then ok (done o)
    else ok (cont iter1)

/-- [varve::log::by]: loop 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop]
def _root_.varve.log.by_loop
  (iter : core.ops.range.Range Std.Usize) (posts : Slice log.Post)
  (sender : Std.U16) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => log.by_loop.body posts sender iter1)
    iter

/-- [varve::log::by]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.by
  (posts : Slice log.Post) (sender : Std.U16) : Result (Option Std.Usize) := do
  let i := Slice.len posts
  log.by_loop { start := 0#usize, «end» := i } posts sender

/-- [varve::log::part_digest]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.part_digest
  (part : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  hash.part part

/-- [varve::log::CONTEXT]
    Source: 'varve/src/log.rs' -/
@[global_simps, irreducible]
def _root_.varve.log.CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 15#usize [
      118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
      100#u8, 47#u8, 112#u8, 111#u8, 115#u8, 116#u8
      ])

/-- [varve::log::{impl core::clone::Clone for varve::log::Span}::clone]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.Span.Insts.CoreCloneClone.clone
  (self : log.Span) : Result log.Span := do
  ok self

/-- Trait implementation: [varve::log::{impl core::clone::Clone for varve::log::Span}]
    Source: 'varve/src/log.rs' -/
@[reducible]
def _root_.varve.log.Span.Insts.CoreCloneClone : core.clone.Clone log.Span := {
  clone := log.Span.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [varve::log::{impl core::marker::Copy for varve::log::Span}]
    Source: 'varve/src/log.rs' -/
@[reducible]
def _root_.varve.log.Span.Insts.CoreMarkerCopy : core.marker.Copy log.Span := {
  cloneInst := log.Span.Insts.CoreCloneClone
}

/-- [varve::log::{impl core::clone::Clone for varve::log::Post}::clone]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.Post.Insts.CoreCloneClone.clone
  (self : log.Post) : Result log.Post := do
  let i ← lift (core.clone.impls.CloneU16.clone self.sender)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.id
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 48#usize
      core.clone.CloneU8) self.parts
  let s ← log.Span.Insts.CoreCloneClone.clone self.body
  let s1 ← log.Span.Insts.CoreCloneClone.clone self.signature
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone log.Span.Insts.CoreCloneClone
      self.part
  let b ← lift (core.clone.impls.CloneBool.clone self.twice)
  ok
    {
      sender := i,
      id := a,
      parts := v,
      body := s,
      signature := s1,
      part := o,
      twice := b
    }

/-- Trait implementation: [varve::log::{impl core::clone::Clone for varve::log::Post}]
    Source: 'varve/src/log.rs' -/
@[reducible]
def _root_.varve.log.Post.Insts.CoreCloneClone : core.clone.Clone log.Post := {
  clone := log.Post.Insts.CoreCloneClone.clone
}

/-- [varve::log::post_id]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.post_id
  (run : Array Std.U8 48#usize) (sender : Std.U16) (head : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let i ← lift (UScalar.cast .U8 sender)
  hash.post run i head

/-- [varve::log::head]: loop body 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop_body]
def _root_.varve.log.head_loop.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (head : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done head)
  | some j =>
    let v ← Slice.index_usize parts j
    let s := alloc.vec.Vec.deref v
    let a ← log.part_digest s
    let s1 ← lift (Array.to_slice a)
    let head1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head s1
    ok (cont (iter1, head1))

/-- [varve::log::head]: loop 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop]
def _root_.varve.log.head_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (head : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, head1) => log.head_loop.body parts iter1 head1)
    (iter, head)

/-- [varve::log::head]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.head
  (step : Std.U8) (body : Slice Std.U8) (parts : Slice (alloc.vec.Vec Std.U8))
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parts
  let i1 ← lift (UScalar.cast .U8 i)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ step, i1 ] : Array Std.U8
      2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i2 := Slice.len parts
  let head ← log.head_loop { start := 0#usize, «end» := i2 } parts ret
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head body

/-- [varve::log::id_of]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.id_of
  (run : Array Std.U8 48#usize) (sender : Std.U16) (step : Std.U8)
  (body : Slice Std.U8) (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (Array Std.U8 48#usize)
  := do
  let v ← log.head step body parts
  let s := alloc.vec.Vec.deref v
  log.post_id run sender s

/-- [varve::log::signed]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.signed
  (keys : setup.Keyring) (run : Array Std.U8 48#usize) (step : Std.U8)
  (j : Std.U16) (body : Slice Std.U8) (signature : Slice Std.U8) :
  Result Bool
  := do
  let s ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
  let a ← log.id_of run j step body s
  let s1 ← lift (Array.to_slice a)
  setup.Keyring.signed keys j log.CONTEXT s1 signature

/-- [varve::log::push_sized]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.push_sized
  (out : alloc.vec.Vec Std.U8) (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len bytes
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 bytes

/-- [varve::log::sized]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.sized
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result (Option log.Span) := do
  let i := Slice.len bytes
  if i < 4#usize
  then ok none
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - 4#usize
    if «at» > i2
    then ok none
    else
      let len ← wire.length_at bytes «at»
      let i3 := Slice.len bytes
      let i4 ← i3 - «at»
      let i5 ← i4 - 4#usize
      if len > i5
      then ok none
      else
        let i6 ← «at» + 4#usize
        let i7 ← «at» + 4#usize
        let i8 ← i7 + len
        ok (some { «from» := i6, «to» := i8 })

/-- [varve::log::framed]: loop body 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop_body]
def _root_.varve.log.framed_loop.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize parts j
    let s := alloc.vec.Vec.deref v
    let out1 ← log.push_sized out s
    ok (cont (iter1, out1))

/-- [varve::log::framed]: loop 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop]
def _root_.varve.log.framed_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => log.framed_loop.body parts iter1 out1)
    (iter, out)

/-- [varve::log::framed]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.framed
  (head : Slice Std.U8) (signature : Slice Std.U8)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← log.push_sized (alloc.vec.Vec.new Std.U8) head
  let out1 ← log.push_sized out signature
  let i := Slice.len parts
  log.framed_loop { start := 0#usize, «end» := i } parts out1

/-- [varve::log::seal]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.seal
  (key : ext.SigningKey) (sender : Std.U16) (run : Array Std.U8 48#usize)
  (step : Std.U8) (body : Slice Std.U8) (parts : Slice (alloc.vec.Vec Std.U8))
  (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let head ← log.head step body parts
  let s := alloc.vec.Vec.deref head
  ct.open_slice core.marker.CopyU8 s
  let s1 := alloc.vec.Vec.deref head
  let a ← log.post_id run sender s1
  let s2 ← lift (Array.to_slice a)
  let o ← ext.sign key log.CONTEXT s2 rnd
  match o with
  | none => ok (core.result.Result.Err Abort.Signing)
  | some signature =>
    let s3 := alloc.vec.Vec.deref head
    let s4 := alloc.vec.Vec.deref signature
    let v ← log.framed s3 s4 parts
    ok (core.result.Result.Ok v)

/-- [varve::log::part_for]: loop body 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop_body]
def _root_.varve.log.part_for_loop.body
  (reply : Slice Std.U8) (iter : core.ops.range.Range Std.U16)
  (part : log.Span) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × log.Span) (Option
    log.Span))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (some part))
  | some _ =>
    let o1 ← log.sized reply part.to
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val => ok (cont (iter1, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          log.Span residual
      ok (done o2)

/-- [varve::log::part_for]: loop 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop]
def _root_.varve.log.part_for_loop
  (iter : core.ops.range.Range Std.U16) (reply : Slice Std.U8)
  (part : log.Span) :
  Result (Option log.Span)
  := do
  loop
    (fun (iter1, part1) => log.part_for_loop.body reply iter1 part1)
    (iter, part)

/-- [varve::log::part_for]:
    Source: 'varve/src/log.rs' -/
@[reducible]
def _root_.varve.log.part_for
  (reply : Slice Std.U8) («at» : Std.Usize) (reader : Std.U16) :
  Result (Option log.Span)
  := do
  log.part_for_loop { start := 0#u16, «end» := reader } reply
    { «from» := «at», «to» := «at» }

/-- [varve::log::cut]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.cut
  (reply : Slice Std.U8) (reader : Std.U16) :
  Result (Option (log.Span × log.Span))
  := do
  let o ← log.sized reply 0#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← log.sized reply val.to
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o2 ← log.part_for reply val1.to reader
      match o2 with
      | none =>
        ok (some ({ val1 with «from» := 0#usize },
          { val1 with «from» := val1.to }))
      | some part => ok (some ({ val1 with «from» := 0#usize }, part))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (log.Span × log.Span) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (log.Span × log.Span) residual

/-- [varve::log::after_part]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.after_part
  (reply : Slice Std.U8) («at» : Std.Usize) (digest : Array Std.U8 48#usize) :
  Result (Option Std.Usize)
  := do
  let o ← log.sized reply «at»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) reply { start := val.from, «end» := val.to }
    let a ← log.part_digest s
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a digest
    if b
    then ok (some val.to)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.Usize residual

/-- [varve::log::after_parts]: loop body 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop_body]
def _root_.varve.log.after_parts_loop.body
  (reply : Slice Std.U8) (digests : Slice (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) (Option
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some «at»))
  | some j =>
    let a ← Slice.index_usize digests j
    let o1 ← log.after_part reply «at» a
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val => ok (cont (iter1, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          Std.Usize residual
      ok (done o2)

/-- [varve::log::after_parts]: loop 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop]
def _root_.varve.log.after_parts_loop
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (digests : Slice (Array Std.U8 48#usize)) («at» : Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, at1) => log.after_parts_loop.body reply digests iter1 at1)
    (iter, «at»)

/-- [varve::log::after_parts]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.after_parts
  (reply : Slice Std.U8) («from» : Std.Usize)
  (digests : Slice (Array Std.U8 48#usize)) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len digests
  log.after_parts_loop { start := 0#usize, «end» := i } reply digests «from»

/-- [varve::log::digests]: loop body 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop_body]
def _root_.varve.log.digests_loop.body
  (head : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← wire.DIGEST * j
    let i1 ← 2#usize + i
    let a ← wire.digest_at head i1
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [varve::log::digests]: loop 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop]
def _root_.varve.log.digests_loop
  (iter : core.ops.range.Range Std.Usize) (head : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, out1) => log.digests_loop.body head iter1 out1)
    (iter, out)

/-- [varve::log::digests]:
    Source: 'varve/src/log.rs' -/
@[reducible]
def _root_.varve.log.digests
  (head : Slice Std.U8) (count1 : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  log.digests_loop { start := 0#usize, «end» := count1 } head
    (alloc.vec.Vec.new (Array Std.U8 48#usize))

/-- [varve::log::whole]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.whole (reply : Slice Std.U8) : Result Bool := do
  let o ← log.sized reply 0#usize
  match o with
  | none => ok false
  | some head =>
    let o1 ← log.sized reply head.to
    match o1 with
    | none => ok false
    | some signature =>
      let i ← head.to - head.from
      if i < 2#usize
      then ok false
      else
        let i1 ← head.from + 1#usize
        let i2 ← Slice.index_usize reply i1
        let count1 ← lift (UScalar.cast .Usize i2)
        let i3 ← head.to - head.from
        let i4 ← wire.DIGEST * count1
        let i5 ← 2#usize + i4
        if i3 < i5
        then ok false
        else
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
              { start := head.from, «end» := head.to }
          let v ← log.digests s count1
          let s1 := alloc.vec.Vec.deref v
          let o2 ← log.after_parts reply signature.to s1
          match o2 with
          | none => ok false
          | some «end» => let i6 := Slice.len reply
                          ok («end» = i6)

/-- [varve::log::entry]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.entry
  (sender : Std.U16) (signed : Slice Std.U8) (part : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 sender)
  let out1 ← alloc.vec.Vec.push out i
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 signed
  log.push_sized out2 part

/-- [varve::log::deliver]: loop body 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop_body]
def _root_.varve.log.deliver_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (reader : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize replies i
    let s := alloc.vec.Vec.deref v
    let o1 ← log.cut s reader
    match o1 with
    | none => ok (cont (iter1, out))
    | some p =>
      let (signed, part) := p
      let i1 ← lift (UScalar.cast .U16 i)
      let i2 ← i1 + 1#u16
      let v1 ← Slice.index_usize replies i
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v1 { start := signed.from, «end» := signed.to }
      let v2 ← Slice.index_usize replies i
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v2 { start := part.from, «end» := part.to }
      let out1 ← log.entry i2 s1 s2 out
      ok (cont (iter1, out1))

/-- [varve::log::deliver]: loop 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop]
def _root_.varve.log.deliver_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (reader : Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => log.deliver_loop.body replies reader iter1 out1)
    (iter, out)

/-- [varve::log::deliver]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.deliver
  (replies : Slice (alloc.vec.Vec Std.U8)) (reader : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  log.deliver_loop { start := 0#usize, «end» := i } replies reader
    (alloc.vec.Vec.new Std.U8)

/-- [varve::log::formed]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.formed (n : Std.Usize) (head : Slice Std.U8) : Result Bool := do
  let i := Slice.len head
  if i >= 2#usize
  then
    let i1 ← Slice.index_usize head 1#usize
    if i1 = 0#u8
    then
      let i2 := Slice.len head
      let i3 ← Slice.index_usize head 1#usize
      let i4 ← lift (UScalar.cast .Usize i3)
      let i5 ← wire.DIGEST * i4
      let i6 ← 2#usize + i5
      ok (i2 >= i6)
    else
      let i2 ← Slice.index_usize head 1#usize
      let i3 ← lift (UScalar.cast .Usize i2)
      if i3 = n
      then
        let i4 := Slice.len head
        let i5 ← Slice.index_usize head 1#usize
        let i6 ← lift (UScalar.cast .Usize i5)
        let i7 ← wire.DIGEST * i6
        let i8 ← 2#usize + i7
        ok (i4 >= i8)
      else ok false
  else ok false

/-- [varve::log::check]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.check
  (n : Std.Usize) (keys : setup.Keyring) (run : Array Std.U8 48#usize)
  (step : Std.U8) (reader : Std.U16) (incoming : Slice Std.U8)
  (sender : Std.U16) (head : log.Span) (signature : log.Span) (part : log.Span)
  :
  Result (Option log.Post)
  := do
  let bytes ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) incoming { start := head.from, «end» := head.to }
  let b ← core.slice.Slice.is_empty bytes
  if b
  then ok none
  else
    let i ← Slice.index_usize bytes 0#usize
    if i != step
    then ok none
    else
      let id ← log.post_id run sender bytes
      let s ← lift (Array.to_slice id)
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start := signature.from, «end» := signature.to }
      let b1 ← setup.Keyring.signed keys sender log.CONTEXT s s1
      if b1
      then
        let b2 ← log.formed n bytes
        if b2
        then
          let i1 ← Slice.index_usize bytes 1#usize
          let count1 ← lift (UScalar.cast .Usize i1)
          let parts ← log.digests bytes count1
          let (part1, came) ←
            if count1 != 0#usize
            then
              do
              let s2 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
                  { start := part.from, «end» := part.to }
              let a ← log.part_digest s2
              let i2 ← lift (UScalar.cast .Usize reader)
              let i3 ← i2 - 1#usize
              let a1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (Array Std.U8 48#usize)) parts i3
              let came1 ←
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
              ok (part, came1)
            else ok (part, false)
          let i2 ← head.from + 2#usize
          let i3 ← wire.DIGEST * count1
          let i4 ← i2 + i3
          if came
          then
            ok (some
              {
                sender,
                id,
                parts,
                body := { head with «from» := i4 },
                signature,
                part := (some part1),
                twice := false
              })
          else
            ok (some
              {
                sender,
                id,
                parts,
                body := { head with «from» := i4 },
                signature,
                part := none,
                twice := false
              })
        else
          let a := Array.repeat 48#usize 0#u8
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ a ] : Array (Array
              Std.U8 48#usize) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          ok (some
            {
              sender,
              id,
              parts := ret,
              body := { head with «from» := head.to },
              signature,
              part := none,
              twice := false
            })
      else ok none

/-- [varve::log::spans]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.spans
  (incoming : Slice Std.U8) («at» : Std.Usize) :
  Result (Option (log.Span × log.Span × log.Span))
  := do
  let i ← «at» + 1#usize
  let o ← log.sized incoming i
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← log.sized incoming val.to
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o2 ← log.sized incoming val1.to
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (some (val, val1, val2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (log.Span × log.Span × log.Span) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (log.Span × log.Span × log.Span) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (log.Span × log.Span × log.Span) residual

/-- [varve::log::admit]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.admit
  (posts : alloc.vec.Vec log.Post) (post : log.Post) :
  Result (alloc.vec.Vec log.Post)
  := do
  let s := alloc.vec.Vec.deref posts
  let o ← log.by s post.sender
  match o with
  | none => alloc.vec.Vec.push posts post
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice log.Post)
        posts i
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 p.id post.id
    if b
    then
      let (p1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          log.Post) posts i
      ok (index_mut_back { p1 with twice := true })
    else
      let b1 := core.option.Option.is_some post.part
      if b1
      then
        let (p1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            log.Post) posts i
        ok (index_mut_back { p1 with part := post.part })
      else ok posts

/-- [varve::log::rising]: loop body 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop_body]
def _root_.varve.log.rising_loop.body
  (posts : Slice log.Post) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec log.Post) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    log.Post)) (alloc.vec.Vec log.Post))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let o1 ← log.by posts j
    match o1 with
    | none => ok (cont (iter1, out))
    | some i =>
      let p ← Slice.index_usize posts i
      let p1 ← log.Post.Insts.CoreCloneClone.clone p
      let out1 ← alloc.vec.Vec.push out p1
      ok (cont (iter1, out1))

/-- [varve::log::rising]: loop 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop]
def _root_.varve.log.rising_loop
  (iter : core.ops.range.Range Std.U16) (posts : Slice log.Post)
  (out : alloc.vec.Vec log.Post) :
  Result (alloc.vec.Vec log.Post)
  := do
  loop
    (fun (iter1, out1) => log.rising_loop.body posts iter1 out1)
    (iter, out)

/-- [varve::log::rising]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.rising
  (n : Std.Usize) (posts : Slice log.Post) :
  Result (alloc.vec.Vec log.Post)
  := do
  let i ← lift (UScalar.cast .U16 n)
  let i1 ← i + 1#u16
  log.rising_loop { start := 1#u16, «end» := i1 } posts (alloc.vec.Vec.new
    log.Post)

/-- [varve::log::read]: loop body 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop_body]
def _root_.varve.log.read_loop.body
  (n : Std.Usize) (keys : setup.Keyring) (run : Array Std.U8 48#usize)
  (step : Std.U8) (reader : Std.U16) (incoming : Slice Std.U8)
  (posts : alloc.vec.Vec log.Post) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec log.Post) × Std.Usize)
    (core.result.Result (alloc.vec.Vec log.Post) Abort))
  := do
  let i := Slice.len incoming
  if «at» < i
  then
    let i1 ← Slice.index_usize incoming «at»
    let sender ← lift (UScalar.cast .U16 i1)
    let o ← log.spans incoming «at»
    match o with
    | none => ok (done (core.result.Result.Err Abort.Malformed))
    | some spans =>
      let (head, signature, part) := spans
      let o1 ←
        log.check n keys run step reader incoming sender head signature part
      match o1 with
      | none => ok (cont (posts, part.to))
      | some post =>
        let posts1 ← log.admit posts post
        ok (cont (posts1, part.to))
  else
    let s := alloc.vec.Vec.deref posts
    let v ← log.rising n s
    ok (done (core.result.Result.Ok v))

/-- [varve::log::read]: loop 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop]
def _root_.varve.log.read_loop
  (n : Std.Usize) (keys : setup.Keyring) (run : Array Std.U8 48#usize)
  (step : Std.U8) (reader : Std.U16) (incoming : Slice Std.U8)
  (posts : alloc.vec.Vec log.Post) («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec log.Post) Abort)
  := do
  loop
    (fun (posts1, at1) => log.read_loop.body n keys run step reader incoming
      posts1 at1)
    (posts, «at»)

/-- [varve::log::read]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.read
  (n : Std.Usize) (keys : setup.Keyring) (run : Array Std.U8 48#usize)
  (step : Std.U8) (reader : Std.U16) (incoming : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec log.Post) Abort)
  := do
  if reader < 1#u16
  then ok (core.result.Result.Err Abort.Order)
  else
    let i ← lift (UScalar.cast .Usize reader)
    if i > n
    then ok (core.result.Result.Err Abort.Order)
    else
      log.read_loop n keys run step reader incoming (alloc.vec.Vec.new
        log.Post) 0#usize

/-- [varve::log::plain]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.plain
  (post : log.Post) (incoming : Slice Std.U8) (body : Slice Std.U8) :
  Result Bool
  := do
  let b ← alloc.vec.Vec.is_empty Global post.parts
  if b
  then
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) incoming { start := post.body.from, «end» := post.body.to }
    wire.same s body
  else ok false

/-- [varve::log::count]: loop body 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop_body]
def _root_.varve.log.count_loop.body
  (posts : Slice log.Post) (incoming : Slice Std.U8) (body : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some i =>
    let p ← Slice.index_usize posts i
    let b ← log.plain p incoming body
    if b
    then let n1 ← n + 1#usize
         ok (cont (iter1, n1))
    else ok (cont (iter1, n))

/-- [varve::log::count]: loop 0:
    Source: 'varve/src/log.rs' -/
@[rust_loop]
def _root_.varve.log.count_loop
  (iter : core.ops.range.Range Std.Usize) (posts : Slice log.Post)
  (incoming : Slice Std.U8) (body : Slice Std.U8) (n : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, n1) => log.count_loop.body posts incoming body iter1 n1)
    (iter, n)

/-- [varve::log::count]:
    Source: 'varve/src/log.rs' -/
def _root_.varve.log.count
  (posts : Slice log.Post) (incoming : Slice Std.U8) (body : Slice Std.U8) :
  Result Std.Usize
  := do
  let i := Slice.len posts
  log.count_loop { start := 0#usize, «end» := i } posts incoming body 0#usize

end varve
