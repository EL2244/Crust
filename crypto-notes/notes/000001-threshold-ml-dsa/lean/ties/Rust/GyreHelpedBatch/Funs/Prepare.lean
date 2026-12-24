-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.Circuit
import Rust.GyreHelpedBatch.Funs.Engine
import Rust.GyreHelpedBatch.Funs.Pack
import Rust.GyreHelpedBatch.Funs.Shows
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::prepare::MOST_GROUPS]
    Source: 'gyre-helped/src/prepare.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.prepare.MOST_GROUPS : Std.Usize := 70#usize

/-- [gyre_helped::prepare::{gyre_helped::prepare::Preparer}::for_key]: loop body 0:
    Source: 'gyre-helped/src/prepare.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.prepare.Preparer.for_key_loop.body
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (a1 : Array (Array Std.U32 256#usize) 6#usize) (v1 : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (a2 : Array Std.U8 64#usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (i6 : Std.Usize)
  (geo : pack.Geometry) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec circuit.Attempts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    circuit.Attempts)) (pack.Geometry × (alloc.vec.Vec circuit.Attempts)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (geo, parts))
  | some _ =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) geo.to_points i6
    let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v2
    let v4 ← shows.View.of v3
    let a5 ←
      circuit.Attempts.for_key v4
        {
          rho := a,
          t := v,
          t1 := a1,
          pk := v1,
          stock := pk,
          kid := a2,
          holders := i,
          threshold := i1,
          helpers := i2,
          corrupt := i3,
          lanes := i4,
          level := i5,
          t_hat := a3,
          t0_hat := a4
        }
    let parts1 ← alloc.vec.Vec.push parts a5
    ok (cont (iter1, parts1))

/-- [gyre_helped::prepare::{gyre_helped::prepare::Preparer}::for_key]: loop 0:
    Source: 'gyre-helped/src/prepare.rs' -/
@[rust_loop]
def _root_.gyre_helped.prepare.Preparer.for_key_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec Std.U32) (a1 : Array (Array Std.U32 256#usize) 6#usize)
  (v1 : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (a2 : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (i6 : Std.Usize)
  (geo : pack.Geometry) (parts : alloc.vec.Vec circuit.Attempts) :
  Result (pack.Geometry × (alloc.vec.Vec circuit.Attempts))
  := do
  loop
    (fun (iter1, parts1) => prepare.Preparer.for_key_loop.body a v a1 v1 pk a2
      i i1 i2 i3 i4 i5 a3 a4 i6 geo iter1 parts1)
    (iter, parts)

/-- [gyre_helped::prepare::{gyre_helped::prepare::Preparer}::for_key]:
    Source: 'gyre-helped/src/prepare.rs' -/
def _root_.gyre_helped.prepare.Preparer.for_key
  («public» : key.Public) (key1 : key.HelperKey) (task : Array Std.U8 32#usize)
  (seed : Array Std.U8 32#usize) (groups : Std.Usize) :
  Result (Option prepare.Preparer)
  := do
  let b ← key.HelperKey.serves key1 «public»
  if b
  then
    if key1.me >= «public».helpers
    then ok none
    else
      if groups > prepare.MOST_GROUPS
      then ok none
      else
        let o ←
          pack.Geometry.new «public».helpers «public».corrupt «public».lanes
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let parts := alloc.vec.Vec.with_capacity circuit.Attempts groups
          let (geo, parts1) ←
            prepare.Preparer.for_key_loop { start := 0#usize, «end» := groups }
              «public».rho «public».t «public».t1 «public».pk «public».stock
              «public».kid «public».holders «public».threshold «public».helpers
              «public».corrupt «public».lanes «public».level «public».t_hat
              «public».t0_hat key1.me val parts
          let v ←
            alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
              core.clone.CloneU8) key1.peers
          let m ←
            shows.Many.of circuit.Attempts.Insts.Gyre_helpedShowsProgram parts1
          let engine1 ←
            engine.Helper.new (shows.Many.Insts.Gyre_helpedShowsProgram
              circuit.Attempts.Insts.Gyre_helpedShowsProgram) geo key1.me v
              key1.kid task seed m
          ok (some { geo, engine := engine1, key := key1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            prepare.Preparer residual
  else ok none

/-- [gyre_helped::prepare::{gyre_helped::prepare::Preparer}::step]:
    Source: 'gyre-helped/src/prepare.rs' -/
def _root_.gyre_helped.prepare.Preparer.step (self : prepare.Preparer) : Result engine.Step := do
  engine.Helper.impl.step (shows.Many.Insts.Gyre_helpedShowsProgram
    circuit.Attempts.Insts.Gyre_helpedShowsProgram) self.engine

/-- [gyre_helped::prepare::{gyre_helped::prepare::Preparer}::rid]:
    Source: 'gyre-helped/src/prepare.rs' -/
def _root_.gyre_helped.prepare.Preparer.rid
  (self : prepare.Preparer) : Result (Array Std.U8 64#usize) := do
  engine.Helper.impl.rid (shows.Many.Insts.Gyre_helpedShowsProgram
    circuit.Attempts.Insts.Gyre_helpedShowsProgram) self.engine

/-- [gyre_helped::prepare::{gyre_helped::prepare::Preparer}::round]:
    Source: 'gyre-helped/src/prepare.rs' -/
def _root_.gyre_helped.prepare.Preparer.round
  (self : prepare.Preparer) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    prepare.Preparer)
  := do
  let (r, h) ←
    engine.Helper.round (shows.Many.Insts.Gyre_helpedShowsProgram
      circuit.Attempts.Insts.Gyre_helpedShowsProgram) self.engine self.geo
      incoming
  ok (r, { self with engine := h })

/-- [gyre_helped::prepare::outputs]: loop body 0:
    Source: 'gyre-helped/src/prepare.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.prepare.outputs_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Attempts)
  (groups : alloc.vec.Vec circuit.Ready) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    circuit.Attempts) × (alloc.vec.Vec circuit.Ready)) ((alloc.vec.Vec
    circuit.Attempts) × (alloc.vec.Vec circuit.Ready)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, groups))
  | some g =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        circuit.Attempts) v g
    let (r, a1) ← circuit.Attempts.ready a
    let groups1 ← alloc.vec.Vec.push groups r
    let v1 := index_mut_back a1
    ok (cont (iter1, v1, groups1))

/-- [gyre_helped::prepare::outputs]: loop 0:
    Source: 'gyre-helped/src/prepare.rs' -/
@[rust_loop]
def _root_.gyre_helped.prepare.outputs_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Attempts)
  (groups : alloc.vec.Vec circuit.Ready) :
  Result ((alloc.vec.Vec circuit.Attempts) × (alloc.vec.Vec circuit.Ready))
  := do
  loop
    (fun (iter1, v1, groups1) => prepare.outputs_loop.body iter1 v1 groups1)
    (iter, v, groups)

/-- [gyre_helped::prepare::outputs]:
    Source: 'gyre-helped/src/prepare.rs' -/
def _root_.gyre_helped.prepare.outputs
  (program : shows.Many circuit.Attempts) :
  Result ((alloc.vec.Vec circuit.Ready) × (shows.Many circuit.Attempts))
  := do
  let i := alloc.vec.Vec.len program.parts
  let groups := alloc.vec.Vec.with_capacity circuit.Ready i
  let i1 := alloc.vec.Vec.len program.parts
  let (v, groups1) ←
    prepare.outputs_loop { start := 0#usize, «end» := i1 } program.parts groups
  ok (groups1, { program with parts := v })

/-- [gyre_helped::prepare::public_part]: loop body 0:
    Source: 'gyre-helped/src/prepare.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.prepare.public_part_loop.body
  (groups : Slice circuit.Ready) (iter : core.ops.range.Range Std.Usize)
  («open» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «open»)
  | some g =>
    let r ← Slice.index_usize groups g
    let v ← hand_off.shown r
    let s := alloc.vec.Vec.deref v
    let open1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «open» s
    ok (cont (iter1, open1))

/-- [gyre_helped::prepare::public_part]: loop 0:
    Source: 'gyre-helped/src/prepare.rs' -/
@[rust_loop]
def _root_.gyre_helped.prepare.public_part_loop
  (iter : core.ops.range.Range Std.Usize) (groups : Slice circuit.Ready)
  («open» : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, open1) => prepare.public_part_loop.body groups iter1 open1)
    (iter, «open»)

/-- [gyre_helped::prepare::public_part]:
    Source: 'gyre-helped/src/prepare.rs' -/
def _root_.gyre_helped.prepare.public_part
  (groups : Slice circuit.Ready) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len groups
  prepare.public_part_loop { start := 0#usize, «end» := i } groups
    (alloc.vec.Vec.new Std.U8)

/-- [gyre_helped::prepare::{gyre_helped::prepare::Preparer}::sender]:
    Source: 'gyre-helped/src/prepare.rs' -/
def _root_.gyre_helped.prepare.Preparer.sender
  (self : prepare.Preparer) («public» : key.Public) :
  Result (Option (hand_off.Sender × (alloc.vec.Vec Std.U8)))
  := do
  let kid ←
    engine.Helper.impl.kid (shows.Many.Insts.Gyre_helpedShowsProgram
      circuit.Attempts.Insts.Gyre_helpedShowsProgram) self.engine
  let rid ←
    engine.Helper.impl.rid (shows.Many.Insts.Gyre_helpedShowsProgram
      circuit.Attempts.Insts.Gyre_helpedShowsProgram) self.engine
  let shape ←
    engine.Helper.impl.shape (shows.Many.Insts.Gyre_helpedShowsProgram
      circuit.Attempts.Insts.Gyre_helpedShowsProgram) self.engine
  let (o, _) ←
    engine.Helper.program_mut (shows.Many.Insts.Gyre_helpedShowsProgram
      circuit.Attempts.Insts.Gyre_helpedShowsProgram) self.engine
  match o with
  | none => ok none
  | some program =>
    let (groups, _) ← prepare.outputs program
    let s := alloc.vec.Vec.deref groups
    let «open» ← prepare.public_part s
    let o1 ← hand_off.Sender.new «public» self.key kid rid shape groups
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val => ok (some (val, «open»))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (hand_off.Sender × (alloc.vec.Vec Std.U8)) residual

end gyre_helped
