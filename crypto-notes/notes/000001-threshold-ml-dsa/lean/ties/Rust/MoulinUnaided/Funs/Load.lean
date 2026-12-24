-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.Placement
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::new]:
    Source: 'moulin/unaided/src/load.rs' -/
def _root_.moulin_unaided.load.Loading.new
  (key : Std.Usize) (product : Std.Usize) (mt : moulin_mpc.program.Wires) :
  Result load.Loading
  := do
  ok { key, product, mt }

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::m]: loop body 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.Loading.m_loop.body
  (self : load.Loading) (sets : Slice moulin_mpc.mac.Placed)
  (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let p ← Slice.index_usize sets self.key
    let i1 ← i / moulin_mpc.mac.KEYS
    let i2 ← i % moulin_mpc.mac.KEYS
    let w ← moulin_mpc.mac.Placed.mask p i1 i2
    let slots1 ← alloc.vec.Vec.push slots w
    ok (cont (iter1, slots1))

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::m]: loop 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.Loading.m_loop
  (iter : core.ops.range.Range Std.Usize) (self : load.Loading)
  (sets : Slice moulin_mpc.mac.Placed)
  (slots : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, slots1) => load.Loading.m_loop.body self sets iter1 slots1)
    (iter, slots)

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::m]:
    Source: 'moulin/unaided/src/load.rs' -/
def _root_.moulin_unaided.load.Loading.m
  (self : load.Loading) (program : moulin_mpc.program.Program)
  (sets : Slice moulin_mpc.mac.Placed) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let slots :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire placement.KEY_VECTOR
  let slots1 ←
    load.Loading.m_loop { start := 0#usize, «end» := placement.KEY_VECTOR }
      self sets slots
  let s := alloc.vec.Vec.deref slots1
  moulin_mpc.program.Program.list program s

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::first]: loop body 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.Loading.first_loop.body
  (self : load.Loading) (sets : Slice moulin_mpc.mac.Placed)
  (iter : core.ops.range.Range Std.Usize)
  (each : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wires)) (load.Loading × (alloc.vec.Vec
    moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, each))
  | some l =>
    let p ← Slice.index_usize sets self.product
    let w ← moulin_mpc.mac.Placed.key p 0#usize l
    let i ← placement.KEY_ROWS
    let w1 ← moulin_mpc.program.Wires.repeat w i
    let each1 ← alloc.vec.Vec.push each w1
    ok (cont (iter1, each1))

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::first]: loop 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.Loading.first_loop
  (iter : core.ops.range.Range Std.Usize) (self : load.Loading)
  (sets : Slice moulin_mpc.mac.Placed)
  (each : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (load.Loading × (alloc.vec.Vec moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, each1) => load.Loading.first_loop.body self sets iter1 each1)
    (iter, each)

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::first]:
    Source: 'moulin/unaided/src/load.rs' -/
def _root_.moulin_unaided.load.Loading.first
  (self : load.Loading) (program : moulin_mpc.program.Program)
  (sets : Slice moulin_mpc.mac.Placed) :
  Result (moulin_mpc.program.Program × (Slice moulin_mpc.mac.Placed))
  := do
  let each :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wires moulin_mpc.mac.KEYS
  let (self1, each1) ←
    load.Loading.first_loop { start := 0#usize, «end» := moulin_mpc.mac.KEYS }
      self sets each
  let (p, index_mut_back) ← Slice.index_mut_usize sets self1.key
  let s := alloc.vec.Vec.deref each1
  let (p1, program1) ← moulin_mpc.mac.Placed.carry_in_rows p program 3#usize s
  let sets1 := index_mut_back p1
  let (m, program2) ← load.Loading.m self1 program1 sets1
  let (p2, index_mut_back1) ← Slice.index_mut_usize sets1 self1.product
  let (p3, program3) ← moulin_mpc.mac.Placed.carry_in_row p2 program2 0#usize m
  let sets2 := index_mut_back1 p3
  ok (program3, sets2)

/-- [moulin_unaided::load::key_macs]: loop body 1:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.key_macs_loop0_loop0.body
  (keyed : Array moulin_mpc.program.Wires 3#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Input))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Input)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, inputs))
  | some a =>
    let w ← Array.index_usize keyed a
    let i ← c + moulin_mpc.mac.KEYS
    let i1 ← i - a
    let i2 ← i1 % moulin_mpc.mac.KEYS
    let i3 ← placement.KEY_ROWS
    let (picked, program1) ←
      moulin_mpc.program.Program.stride program w i2 moulin_mpc.mac.KEYS i3
    if a > c
    then
      let f ← moulin_core.field.Fp.from_i64 7#i64
      let f1 ← moulin_mpc.program.Factor.number f
      let inputs1 ←
        alloc.vec.Vec.push inputs ({ wires := picked, factor := f1 } :
          moulin_mpc.program.Input)
      ok (cont (iter1, program1, inputs1))
    else
      let f ← moulin_core.field.Fp.from_i64 1#i64
      let f1 ← moulin_mpc.program.Factor.number f
      let inputs1 ←
        alloc.vec.Vec.push inputs ({ wires := picked, factor := f1 } :
          moulin_mpc.program.Input)
      ok (cont (iter1, program1, inputs1))

/-- [moulin_unaided::load::key_macs]: loop 1:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.key_macs_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (keyed : Array moulin_mpc.program.Wires 3#usize) (c : Std.Usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Input))
  := do
  loop
    (fun (iter1, program1, inputs1) => load.key_macs_loop0_loop0.body keyed c
      iter1 program1 inputs1)
    (iter, program, inputs)

/-- [moulin_unaided::load::key_macs]: loop body 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.key_macs_loop0.body
  (keyed : Array moulin_mpc.program.Wires 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (out : Array moulin_mpc.program.Wires 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (Array moulin_mpc.program.Wires 3#usize))
    ((Array moulin_mpc.program.Wires 3#usize) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, program))
  | some c =>
    let inputs :=
      alloc.vec.Vec.with_capacity moulin_mpc.program.Input moulin_mpc.mac.KEYS
    let (program1, inputs1) ←
      load.key_macs_loop0_loop0
        { start := 0#usize, «end» := moulin_mpc.mac.KEYS } program keyed c
        inputs
    let s := alloc.vec.Vec.deref inputs1
    let (w, program2) ← moulin_mpc.program.Program.lanes program1 s
    let a ← Array.update out c w
    ok (cont (iter1, program2, a))

/-- [moulin_unaided::load::key_macs]: loop 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.key_macs_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (keyed : Array moulin_mpc.program.Wires 3#usize)
  (out : Array moulin_mpc.program.Wires 3#usize) :
  Result ((Array moulin_mpc.program.Wires 3#usize) ×
    moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, program1, out1) => load.key_macs_loop0.body keyed iter1
      program1 out1)
    (iter, program, out)

/-- [moulin_unaided::load::key_macs]:
    Source: 'moulin/unaided/src/load.rs' -/
def _root_.moulin_unaided.load.key_macs
  (program : moulin_mpc.program.Program) (product : moulin_mpc.mac.Placed) :
  Result ((Array moulin_mpc.program.Wires 3#usize) ×
    moulin_mpc.program.Program)
  := do
  let (w, program1) ← moulin_mpc.mac.Placed.times_key product program 0#usize
  let (w1, program2) ← moulin_mpc.mac.Placed.times_key product program1 1#usize
  let (w2, program3) ← moulin_mpc.mac.Placed.times_key product program2 2#usize
  let out := Array.repeat 3#usize moulin_mpc.program.Wires.NONE
  load.key_macs_loop0 { start := 0#usize, «end» := moulin_mpc.mac.KEYS }
    program3 (Array.make 3#usize [ w, w1, w2 ]) out

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::second]: loop body 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.Loading.second_loop.body
  (w : moulin_mpc.program.Wires)
  (macs : Array moulin_mpc.program.Wires 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (values : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, values))
  | some c =>
    let i ← placement.KEY_ROWS
    let (mt, program1) ←
      moulin_mpc.program.Program.stride program w c moulin_mpc.mac.KEYS i
    let w1 ← Array.index_usize macs c
    let f ←
      moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
    let (w2, program2) ←
      moulin_mpc.program.Program.combine program1 w1 moulin_core.field.Fp.ONE
        mt f
    let values1 ← alloc.vec.Vec.push values w2
    ok (cont (iter1, program2, values1))

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::second]: loop 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.Loading.second_loop
  (iter : core.ops.range.Range Std.Usize) (w : moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program)
  (macs : Array moulin_mpc.program.Wires 3#usize)
  (values : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, values1) => load.Loading.second_loop.body w macs
      iter1 program1 values1)
    (iter, program, values)

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::second]:
    Source: 'moulin/unaided/src/load.rs' -/
def _root_.moulin_unaided.load.Loading.second
  (self : load.Loading) (program : moulin_mpc.program.Program)
  (sets : Slice moulin_mpc.mac.Placed) :
  Result (moulin_mpc.program.Program × (Slice moulin_mpc.mac.Placed))
  := do
  let p ← Slice.index_usize sets self.product
  let (macs, program1) ← load.key_macs program p
  let values :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wires moulin_mpc.mac.KEYS
  let (program2, values1) ←
    load.Loading.second_loop { start := 0#usize, «end» := moulin_mpc.mac.KEYS }
      self.mt program1 macs values
  let (p1, index_mut_back) ← Slice.index_mut_usize sets self.key
  let s := alloc.vec.Vec.deref values1
  let (p2, program3) ←
    moulin_mpc.mac.Placed.carry_in_rows p1 program2 6#usize s
  let sets1 := index_mut_back p2
  ok (program3, sets1)

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::keep]: loop body 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.Loading.keep_loop0.body
  (self : load.Loading) (program : moulin_mpc.program.Program)
  (sets : Slice moulin_mpc.mac.Placed) (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (load.Loading × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shares))
  | some i =>
    let p ← Slice.index_usize sets self.key
    let i1 ← i / moulin_mpc.mac.KEYS
    let i2 ← i % moulin_mpc.mac.KEYS
    let w ← moulin_mpc.mac.Placed.mask p i1 i2
    let f ← moulin_mpc.program.Program.share program w
    let shares1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares f
    ok (cont (iter1, shares1))

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::keep]: loop 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.Loading.keep_loop0
  (iter : core.ops.range.Range Std.Usize) (self : load.Loading)
  (program : moulin_mpc.program.Program) (sets : Slice moulin_mpc.mac.Placed)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (load.Loading × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, shares1) => load.Loading.keep_loop0.body self program sets
      iter1 shares1)
    (iter, shares)

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::keep]: loop body 1:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.Loading.keep_loop1.body
  (self : load.Loading) (program : moulin_mpc.program.Program)
  (sets : Slice moulin_mpc.mac.Placed) (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (load.Loading × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shares))
  | some l =>
    let p ← Slice.index_usize sets self.product
    let w ← moulin_mpc.mac.Placed.key p 0#usize l
    let f ← moulin_mpc.program.Program.share program w
    let shares1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares f
    ok (cont (iter1, shares1))

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::keep]: loop 1:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.Loading.keep_loop1
  (iter : core.ops.range.Range Std.Usize) (self : load.Loading)
  (program : moulin_mpc.program.Program) (sets : Slice moulin_mpc.mac.Placed)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (load.Loading × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, shares1) => load.Loading.keep_loop1.body self program sets
      iter1 shares1)
    (iter, shares)

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::keep]:
    Source: 'moulin/unaided/src/load.rs' -/
def _root_.moulin_unaided.load.Loading.keep
  (self : load.Loading) (program : moulin_mpc.program.Program)
  (sets : Slice moulin_mpc.mac.Placed) :
  Result load.Kept
  := do
  let i ← placement.KEY_WITH_MACS
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let shares ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let (self1, shares1) ←
    load.Loading.keep_loop0 { start := 0#usize, «end» := placement.KEY_VECTOR }
      self program sets shares
  let (self2, shares2) ←
    load.Loading.keep_loop1 { start := 0#usize, «end» := moulin_mpc.mac.KEYS }
      self1 program sets shares1
  let s ← moulin_mpc.program.Program.shares_of program self2.mt
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v1
  let shares3 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares2 s1
  let p ← Slice.index_usize sets self2.key
  let r ← moulin_mpc.mac.Placed.keep p program
  ok { rows := r, shares := shares3 }

/-- [moulin_unaided::load::signing_share]: loop body 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.signing_share_loop.body
  (weight : moulin_core.field.Fq) (share_q : Slice moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let f ← Slice.index_usize share_q i
    let f1 ← moulin_core.field.Fq.Insts.CoreOpsArithMulFqFq.mul weight f
    let values1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes values f1
    ok (cont (iter1, values1))

/-- [moulin_unaided::load::signing_share]: loop 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.signing_share_loop
  (iter : core.ops.range.Range Std.Usize) (weight : moulin_core.field.Fq)
  (share_q : Slice moulin_core.field.Fq)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, values1) => load.signing_share_loop.body weight share_q iter1
      values1)
    (iter, values)

/-- [moulin_unaided::load::signing_share]:
    Source: 'moulin/unaided/src/load.rs' -/
def _root_.moulin_unaided.load.signing_share
  (weight : moulin_core.field.Fq) (share_q : Slice moulin_core.field.Fq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let i := Slice.len share_q
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fq i
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len share_q
  load.signing_share_loop { start := 0#usize, «end» := i1 } weight share_q
    values

/-- [moulin_unaided::load::opened_share]: loop body 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.opened_share_loop.body
  (weight : moulin_core.field.Fp) (share1 : Slice moulin_core.field.Fp)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let f ← Slice.index_usize share1 i
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul weight f
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f2
    let values1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes values f3
    ok (cont (iter1, values1))

/-- [moulin_unaided::load::opened_share]: loop 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.opened_share_loop
  (iter : core.ops.range.Range Std.Usize) (weight : moulin_core.field.Fp)
  (share1 : Slice moulin_core.field.Fp)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, values1) => load.opened_share_loop.body weight share1 s iter1
      values1)
    (iter, values)

/-- [moulin_unaided::load::opened_share]:
    Source: 'moulin/unaided/src/load.rs' -/
def _root_.moulin_unaided.load.opened_share
  (weight : moulin_core.field.Fp) (share1 : Slice moulin_core.field.Fp)
  (kept : load.Kept) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len share1
  let i1 ← placement.KEY_WITH_MACS
  massert (i = i1)
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) kept.shares
  let i2 := alloc.vec.Vec.len v
  let i3 ← placement.KEY_WITH_MACS
  massert (i2 = i3)
  let i4 ← placement.KEY_WITH_MACS
  let v1 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i4
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let i5 ← placement.KEY_WITH_MACS
  load.opened_share_loop { start := 0#usize, «end» := i5 } weight share1
    kept.shares values

/-- [moulin_unaided::load::KEY_ROW_MASKS]
    Source: 'moulin/unaided/src/load.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.load.KEY_ROW_MASKS : Std.Usize := 9#usize

/-- [moulin_unaided::load::key_claims]: loop body 1:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.key_claims_loop0_loop0.body
  (dk : moulin_core.field.F3) (d : moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some k =>
    if k < 3#usize
    then
      let f ← moulin_mpc.mac.power k
      let f1 ← moulin_core.field.F3.Insts.CoreOpsArithMulF3F3.mul dk f
      let factors1 ← alloc.vec.Vec.push factors f1
      ok (cont (iter1, factors1))
    else
      if k < 6#usize
      then
        let i ← k - 3#usize
        let f ← moulin_mpc.mac.power i
        let f1 ← moulin_core.field.F3.Insts.CoreOpsArithMulF3F3.mul d f
        let factors1 ← alloc.vec.Vec.push factors f1
        ok (cont (iter1, factors1))
      else
        let i ← k - 6#usize
        let f ← moulin_mpc.mac.power i
        let factors1 ← alloc.vec.Vec.push factors f
        ok (cont (iter1, factors1))

/-- [moulin_unaided::load::key_claims]: loop 1:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.key_claims_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (dk : moulin_core.field.F3)
  (factors : alloc.vec.Vec moulin_core.field.F3) (d : moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, factors1) => load.key_claims_loop0_loop0.body dk d iter1
      factors1)
    (iter, factors)

/-- [moulin_unaided::load::key_claims]: loop body 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.load.key_claims_loop0.body
  (sums : Slice moulin_core.field.Fp) (dk : moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3)
  (constants : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3) × (alloc.vec.Vec moulin_core.field.F3))
    ((alloc.vec.Vec moulin_core.field.F3) × (alloc.vec.Vec
    moulin_core.field.F3)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (factors, constants))
  | some b =>
    let d ← moulin_mpc.mac.element sums b
    let factors1 ←
      load.key_claims_loop0_loop0
        { start := 0#usize, «end» := load.KEY_ROW_MASKS } dk factors d
    let f ← moulin_core.field.F3.Insts.CoreOpsArithMulF3F3.mul dk d
    let i ← placement.KEY_VECTOR + moulin_mpc.mac.KEYS
    let i1 ← placement.KEY_WITH_MACS
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) sums { start := i, «end» := i1 }
    let f1 ← moulin_mpc.mac.element s b
    let f2 ← moulin_core.field.F3.Insts.CoreOpsArithSubF3F3.sub f f1
    let constants1 ← alloc.vec.Vec.push constants f2
    ok (cont (iter1, factors1, constants1))

/-- [moulin_unaided::load::key_claims]: loop 0:
    Source: 'moulin/unaided/src/load.rs' -/
@[rust_loop]
def _root_.moulin_unaided.load.key_claims_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice moulin_core.field.Fp)
  (dk : moulin_core.field.F3) (factors : alloc.vec.Vec moulin_core.field.F3)
  (constants : alloc.vec.Vec moulin_core.field.F3) :
  Result ((alloc.vec.Vec moulin_core.field.F3) × (alloc.vec.Vec
    moulin_core.field.F3))
  := do
  loop
    (fun (iter1, factors1, constants1) => load.key_claims_loop0.body sums dk
      iter1 factors1 constants1)
    (iter, factors, constants)

/-- [moulin_unaided::load::key_claims]:
    Source: 'moulin/unaided/src/load.rs' -/
def _root_.moulin_unaided.load.key_claims
  (kept : load.Kept) (sums : Slice moulin_core.field.Fp) :
  Result moulin_mpc.mac.Opening
  := do
  let i := Slice.len sums
  let i1 ← placement.KEY_WITH_MACS
  massert (i >= i1)
  let i2 ← placement.KEY_ROWS
  let dk ← moulin_mpc.mac.element sums i2
  let i3 ← placement.KEY_ROWS
  let i4 ← i3 * load.KEY_ROW_MASKS
  let factors := alloc.vec.Vec.with_capacity moulin_core.field.F3 i4
  let i5 ← placement.KEY_ROWS
  let constants := alloc.vec.Vec.with_capacity moulin_core.field.F3 i5
  let i6 ← placement.KEY_ROWS
  let (factors1, constants1) ←
    load.key_claims_loop0 { start := 0#usize, «end» := i6 } sums dk factors
      constants
  let s := alloc.vec.Vec.deref constants1
  moulin_mpc.mac.Rows.combine kept.rows factors1 s

/-- [moulin_unaided::load::{moulin_unaided::load::Loading}::masks]:
    Source: 'moulin/unaided/src/load.rs' -/
def _root_.moulin_unaided.load.Loading.masks
  (self : load.Loading) (program : moulin_mpc.program.Program)
  (sets : Slice moulin_mpc.mac.Placed) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let (m, program1) ← load.Loading.m self program sets
  let p ← Slice.index_usize sets self.product
  let (mk, program2) ← moulin_mpc.mac.Placed.first_key p program1
  let s ← lift (Array.to_slice (Array.make 3#usize [ m, mk, self.mt ]))
  moulin_mpc.program.Program.concat program2 s

end moulin_unaided
