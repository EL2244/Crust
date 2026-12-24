-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.Field
import Rust.GyreHelpedBatch.Funs.Shows
import Rust.GyreHelpedBatch.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::keycircuit::slots_of]: loop body 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.slots_of_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← key.V_E + p
    let i1 ← 11#usize * i
    let e ← extension.Ext.at 11#usize values i1
    let out1 ← alloc.vec.Vec.push out e
    ok (cont (iter1, out1))

/-- [gyre_helped::keycircuit::slots_of]: loop 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.slots_of_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, out1) => keycircuit.slots_of_loop.body values iter1 out1)
    (iter, out)

/-- [gyre_helped::keycircuit::slots_of]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.slots_of
  (values : Slice Std.U32) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (extension.Ext 11#usize) 256#usize
  keycircuit.slots_of_loop { start := 0#usize, «end» := 256#usize } values out

/-- [gyre_helped::keycircuit::RHO_DRAWS]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keycircuit.RHO_DRAWS : Std.Usize := 264#usize

/-- [gyre_helped::keycircuit::COEFFICIENTS]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.keycircuit.COEFFICIENTS : Result Std.Usize := key.N1 + key.N2

/-- [gyre_helped::keycircuit::TRIT_DRAWS]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.keycircuit.TRIT_DRAWS : Result Std.Usize := do
  let i ← keycircuit.COEFFICIENTS
  let i1 ← 2#usize * i
  i1 + 8#usize

/-- [gyre_helped::keycircuit::COINS]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.keycircuit.COINS : Std.Usize := 16#usize

/-- [gyre_helped::keycircuit::FRESH]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.keycircuit.FRESH : Result Std.Usize := do
  let i ← keycircuit.TRIT_DRAWS
  let i1 ← keycircuit.RHO_DRAWS + i
  i1 + keycircuit.COINS

/-- [gyre_helped::keycircuit::INVERSE_ROOT]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.keycircuit.INVERSE_ROOT : Std.U32 := 4954113#u32

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::forget]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.forget
  (self : keycircuit.KeyCircuit) : Result keycircuit.KeyCircuit := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.tape
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.squares
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.rho
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.s
  ok { self with tape := v, squares := v1, rho := v2, s := v3 }

/-- [gyre_helped::keycircuit::{impl core::ops::drop::Drop for gyre_helped::keycircuit::KeyCircuit}::drop]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.Insts.CoreOpsDropDrop.drop
  (self : keycircuit.KeyCircuit) : Result keycircuit.KeyCircuit := do
  keycircuit.KeyCircuit.forget self

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::new]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.new : Result keycircuit.KeyCircuit := do
  ok
    {
      round := 0#usize,
      tape := (alloc.vec.Vec.new Std.U32),
      squares := (alloc.vec.Vec.new Std.U32),
      rho := (alloc.vec.Vec.new Std.U32),
      s := (alloc.vec.Vec.new Std.U32),
      void := false
    }

/-- [gyre_helped::keycircuit::{impl core::default::Default for gyre_helped::keycircuit::KeyCircuit}::default]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.Insts.CoreDefaultDefault.default
  : Result keycircuit.KeyCircuit := do
  keycircuit.KeyCircuit.new

/-- Trait implementation: [gyre_helped::keycircuit::{impl core::default::Default for gyre_helped::keycircuit::KeyCircuit}]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[reducible]
def _root_.gyre_helped.keycircuit.KeyCircuit.Insts.CoreDefaultDefault : core.default.Default
  keycircuit.KeyCircuit := {
  default := keycircuit.KeyCircuit.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [gyre_helped::keycircuit::{impl core::ops::drop::Drop for gyre_helped::keycircuit::KeyCircuit}]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[reducible]
def _root_.gyre_helped.keycircuit.KeyCircuit.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  keycircuit.KeyCircuit := {
  drop := keycircuit.KeyCircuit.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::keycircuit::coins_from]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.coins_from (len : Std.Usize) : Result Std.Usize := do
  let i ← keycircuit.FRESH
  if len = i
  then let i1 ← keycircuit.FRESH
       i1 - keycircuit.COINS
  else ok len

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::void]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.impl.void
  (self : keycircuit.KeyCircuit) : Result Bool := do
  if self.void
  then ok true
  else
    let i := alloc.vec.Vec.len self.rho
    if i != 32#usize
    then ok true
    else
      let i1 := alloc.vec.Vec.len self.s
      let i2 ← keycircuit.COEFFICIENTS
      ok (i1 != i2)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::rho]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.impl.rho
  (self : keycircuit.KeyCircuit) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.rho)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::s]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.impl.s
  (self : keycircuit.KeyCircuit) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.s)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::coins]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.coins
  (self : keycircuit.KeyCircuit) : Result (Slice Std.U32) := do
  let i := alloc.vec.Vec.len self.tape
  let i1 ← keycircuit.coins_from i
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32)
    self.tape { start := i1 }

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::first]: loop body 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.KeyCircuit.first_loop0.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (fresh : shows.Fresh) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × shows.Fresh) ((alloc.vec.Vec Std.U32) × shows.Fresh))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, fresh))
  | some _ =>
    let (i, fresh1) ← shows.Fresh.take fresh
    let v1 ← alloc.vec.Vec.push v i
    ok (cont (iter1, v1, fresh1))

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::first]: loop 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.KeyCircuit.first_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (fresh : shows.Fresh) :
  Result ((alloc.vec.Vec Std.U32) × shows.Fresh)
  := do
  loop
    (fun (iter1, v1, fresh1) => keycircuit.KeyCircuit.first_loop0.body iter1 v1
      fresh1)
    (iter, v, fresh)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::first]: loop body 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.KeyCircuit.first_loop1.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    shows.Show)) (alloc.vec.Vec shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let s ← shows.Show.product i1 i2 shows.Kind.Open
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, out1))

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::first]: loop 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.KeyCircuit.first_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec shows.Show) :
  Result (alloc.vec.Vec shows.Show)
  := do
  loop
    (fun (iter1, out1) => keycircuit.KeyCircuit.first_loop1.body v iter1 out1)
    (iter, out)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::first]: loop body 2:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.KeyCircuit.first_loop2.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    shows.Show)) (alloc.vec.Vec shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← keycircuit.RHO_DRAWS + i
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let s ← shows.Show.product t t shows.Kind.Keep
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, out1))

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::first]: loop 2:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.KeyCircuit.first_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec shows.Show) :
  Result (alloc.vec.Vec shows.Show)
  := do
  loop
    (fun (iter1, out1) => keycircuit.KeyCircuit.first_loop2.body v iter1 out1)
    (iter, out)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::first]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.first
  (self : keycircuit.KeyCircuit) (fresh : shows.Fresh) :
  Result ((alloc.vec.Vec shows.Show) × keycircuit.KeyCircuit × shows.Fresh)
  := do
  let i ← keycircuit.FRESH
  let v := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keycircuit.FRESH
  let (v1, fresh1) ←
    keycircuit.KeyCircuit.first_loop0 { start := 0#usize, «end» := i1 } v fresh
  let i2 ← keycircuit.TRIT_DRAWS
  let i3 ← keycircuit.RHO_DRAWS + i2
  let out := alloc.vec.Vec.with_capacity shows.Show i3
  let out1 ←
    keycircuit.KeyCircuit.first_loop1
      { start := 0#usize, «end» := keycircuit.RHO_DRAWS } v1 out
  let i4 ← keycircuit.TRIT_DRAWS
  let out2 ←
    keycircuit.KeyCircuit.first_loop2 { start := 0#usize, «end» := i4 } v1 out1
  ok (out2, { self with tape := v1 }, fresh1)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::second]: loop body 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.KeyCircuit.second_loop.body
  (self : keycircuit.KeyCircuit) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    shows.Show)) (alloc.vec.Vec shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← keycircuit.RHO_DRAWS + i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.tape i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.squares i
    let s ← shows.Show.product i2 i3 shows.Kind.Open
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, out1))

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::second]: loop 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.KeyCircuit.second_loop
  (iter : core.ops.range.Range Std.Usize) (self : keycircuit.KeyCircuit)
  (out : alloc.vec.Vec shows.Show) :
  Result (alloc.vec.Vec shows.Show)
  := do
  loop
    (fun (iter1, out1) => keycircuit.KeyCircuit.second_loop.body self iter1
      out1)
    (iter, out)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::second]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.second
  (self : keycircuit.KeyCircuit) : Result (alloc.vec.Vec shows.Show) := do
  let i ← keycircuit.TRIT_DRAWS
  let out := alloc.vec.Vec.with_capacity shows.Show i
  let i1 ← keycircuit.TRIT_DRAWS
  keycircuit.KeyCircuit.second_loop { start := 0#usize, «end» := i1 } self out

/-- [gyre_helped::keycircuit::lane_of]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.lane_of
  (out : shows.Out) (void : Bool) : Result (Std.U32 × Bool) := do
  let lanes ← shows.Out.lanes out
  let i := alloc.vec.Vec.len lanes
  if i = 1#usize
  then
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) lanes
        0#usize
    ok (i1, void)
  else ok (0#u32, true)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_first]: loop body 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_first_loop0.body
  (outs : Slice shows.Out) (iter : core.ops.range.Range Std.Usize)
  (self : keycircuit.KeyCircuit) (roots : alloc.vec.Vec Std.U32)
  (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keycircuit.KeyCircuit
    × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize))
    (keycircuit.KeyCircuit × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, roots, places))
  | some i =>
    let o1 ← Slice.index_usize outs i
    let (i1, b) ← keycircuit.lane_of o1 self.void
    let o2 ← field.low_root i1
    match o2 with
    | none => ok (cont (iter1, { self with void := true }, roots, places))
    | some r =>
      match r with
      | 0#uscalar => ok (cont (iter1, { self with void := b }, roots, places))
      | _ =>
        let i2 := alloc.vec.Vec.len roots
        if i2 < 256#usize
        then
          let roots1 ← alloc.vec.Vec.push roots r
          let places1 ← alloc.vec.Vec.push places i
          ok (cont (iter1, { self with void := b }, roots1, places1))
        else ok (cont (iter1, { self with void := b }, roots, places))

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_first]: loop 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_first_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keycircuit.KeyCircuit)
  (outs : Slice shows.Out) (roots : alloc.vec.Vec Std.U32)
  (places : alloc.vec.Vec Std.Usize) :
  Result (keycircuit.KeyCircuit × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, self1, roots1, places1) =>
      keycircuit.KeyCircuit.take_first_loop0.body outs iter1 self1 roots1
      places1)
    (iter, self, roots, places)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_first]: loop body 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_first_loop1.body
  (outs : Slice shows.Out) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← keycircuit.RHO_DRAWS + i
    let o1 ← Slice.index_usize outs i1
    let i2 ← shows.Out.point o1
    let v1 ← alloc.vec.Vec.push v i2
    ok (cont (iter1, v1))

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_first]: loop 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_first_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (outs : Slice shows.Out) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => keycircuit.KeyCircuit.take_first_loop1.body outs iter1
      v1)
    (iter, v)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_first]: loop body 2:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_first_loop2.body
  (v : alloc.vec.Vec Std.U32) (places : alloc.vec.Vec Std.Usize)
  (scales : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (rho : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rho)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        scales i
    let i4 ← mldsa.ring.mul i2 i3
    let i5 ← mldsa.ring.add 1#u32 i4
    let bit ← mldsa.ring.mul i5 field.HALF
    let i6 ← i / 8#usize
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) rho
        i6
    let i8 ← i % 8#usize
    let i9 ← 1#u32 <<< i8
    let i10 ← mldsa.ring.mul i9 bit
    let i11 ← mldsa.ring.add i7 i10
    let i12 ← i / 8#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        rho i12
    let rho1 := index_mut_back i11
    ok (cont (iter1, rho1))

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_first]: loop 2:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_first_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (places : alloc.vec.Vec Std.Usize) (scales : alloc.vec.Vec Std.U32)
  (rho : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, rho1) => keycircuit.KeyCircuit.take_first_loop2.body v places
      scales iter1 rho1)
    (iter, rho)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_first]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.take_first
  (self : keycircuit.KeyCircuit) (outs : Slice shows.Out) :
  Result keycircuit.KeyCircuit
  := do
  let roots := alloc.vec.Vec.with_capacity Std.U32 256#usize
  let places := alloc.vec.Vec.with_capacity Std.Usize 256#usize
  let (self1, roots1, places1) ←
    keycircuit.KeyCircuit.take_first_loop0
      { start := 0#usize, «end» := keycircuit.RHO_DRAWS } self outs roots
      places
  let i ← keycircuit.TRIT_DRAWS
  let v := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keycircuit.TRIT_DRAWS
  let v1 ←
    keycircuit.KeyCircuit.take_first_loop1 { start := 0#usize, «end» := i1 } v
      outs
  let i2 := alloc.vec.Vec.len roots1
  if i2 < 256#usize
  then ok { self1 with squares := v1, void := true }
  else
    let s := alloc.vec.Vec.deref roots1
    let scales ← field.inverses s
    let rho ← alloc.vec.from_elem core.clone.CloneU32 0#u32 32#usize
    let rho1 ←
      keycircuit.KeyCircuit.take_first_loop2
        { start := 0#usize, «end» := 256#usize } self1.tape places1 scales rho
    ok { self1 with squares := v1, rho := rho1 }

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_second]: loop body 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_second_loop0.body
  (outs : Slice shows.Out) (iter : core.ops.range.Range Std.Usize)
  (self : keycircuit.KeyCircuit) (roots : alloc.vec.Vec Std.U32)
  (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keycircuit.KeyCircuit
    × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize))
    (keycircuit.KeyCircuit × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, roots, places))
  | some i =>
    let o1 ← Slice.index_usize outs i
    let (cube, b) ← keycircuit.lane_of o1 self.void
    if cube != 0#u32
    then
      let o2 ← field.cube_root cube
      match o2 with
      | none => ok (cont (iter1, { self with void := true }, roots, places))
      | some s =>
        let i1 := alloc.vec.Vec.len roots
        let i2 ← keycircuit.COEFFICIENTS
        let i3 ← 2#usize * i2
        if i1 < i3
        then
          let roots1 ← alloc.vec.Vec.push roots s
          let places1 ← alloc.vec.Vec.push places i
          ok (cont (iter1, { self with void := b }, roots1, places1))
        else ok (cont (iter1, { self with void := b }, roots, places))
    else ok (cont (iter1, { self with void := b }, roots, places))

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_second]: loop 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_second_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keycircuit.KeyCircuit)
  (outs : Slice shows.Out) (roots : alloc.vec.Vec Std.U32)
  (places : alloc.vec.Vec Std.Usize) :
  Result (keycircuit.KeyCircuit × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, self1, roots1, places1) =>
      keycircuit.KeyCircuit.take_second_loop0.body outs iter1 self1 roots1
      places1)
    (iter, self, roots, places)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_second]: loop body 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_second_loop1.body
  (self : keycircuit.KeyCircuit) (places : alloc.vec.Vec Std.Usize)
  (scales : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (trits : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (keycircuit.KeyCircuit × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, trits))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let i2 ← keycircuit.RHO_DRAWS + i1
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.tape i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let square ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.squares i3
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        scales i
    let i4 ← mldsa.ring.mul t r
    let i5 ← mldsa.ring.mul r r
    let i6 ← mldsa.ring.mul square i5
    let i7 ← mldsa.ring.sub i4 i6
    let i8 ← mldsa.ring.mul i7 keycircuit.INVERSE_ROOT
    let trits1 ← alloc.vec.Vec.push trits i8
    ok (cont (iter1, trits1))

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_second]: loop 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_second_loop1
  (iter : core.ops.range.Range Std.Usize) (self : keycircuit.KeyCircuit)
  (places : alloc.vec.Vec Std.Usize) (scales : alloc.vec.Vec Std.U32)
  (trits : alloc.vec.Vec Std.U32) :
  Result (keycircuit.KeyCircuit × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, trits1) => keycircuit.KeyCircuit.take_second_loop1.body self
      places scales iter1 trits1)
    (iter, trits)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_second]: loop body 2:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_second_loop2.body
  (trits : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let i ← 2#usize * c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) trits
        i
    let i2 ← mldsa.ring.mul 3#u32 i1
    let i3 ← 2#usize * c
    let i4 ← i3 + 1#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) trits
        i4
    let i6 ← mldsa.ring.add i2 i5
    let v1 ← alloc.vec.Vec.push v i6
    ok (cont (iter1, v1))

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_second]: loop 2:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.KeyCircuit.take_second_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (trits : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => keycircuit.KeyCircuit.take_second_loop2.body trits
      iter1 v1)
    (iter, v)

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::KeyCircuit}::take_second]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.take_second
  (self : keycircuit.KeyCircuit) (outs : Slice shows.Out) :
  Result keycircuit.KeyCircuit
  := do
  let i ← keycircuit.COEFFICIENTS
  let i1 ← 2#usize * i
  let roots := alloc.vec.Vec.with_capacity Std.U32 i1
  let i2 ← keycircuit.COEFFICIENTS
  let i3 ← 2#usize * i2
  let places := alloc.vec.Vec.with_capacity Std.Usize i3
  let i4 ← keycircuit.TRIT_DRAWS
  let (self1, roots1, places1) ←
    keycircuit.KeyCircuit.take_second_loop0 { start := 0#usize, «end» := i4 }
      self outs roots places
  let i5 := alloc.vec.Vec.len roots1
  let i6 ← keycircuit.COEFFICIENTS
  let i7 ← 2#usize * i6
  if i5 < i7
  then ok { self1 with void := true }
  else
    let s := alloc.vec.Vec.deref roots1
    let scales ← field.inverses s
    let i8 ← keycircuit.COEFFICIENTS
    let i9 ← 2#usize * i8
    let trits := alloc.vec.Vec.with_capacity Std.U32 i9
    let i10 ← keycircuit.COEFFICIENTS
    let i11 ← 2#usize * i10
    let (self2, trits1) ←
      keycircuit.KeyCircuit.take_second_loop1
        { start := 0#usize, «end» := i11 } self1 places1 scales trits
    let i12 ← keycircuit.COEFFICIENTS
    let v := alloc.vec.Vec.with_capacity Std.U32 i12
    let i13 ← keycircuit.COEFFICIENTS
    let v1 ←
      keycircuit.KeyCircuit.take_second_loop2
        { start := 0#usize, «end» := i13 } v trits1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) trits1
    ok { self2 with s := v1 }

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::KeyCircuit}::take]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram.take
  (self : keycircuit.KeyCircuit) (outs : Slice shows.Out) :
  Result keycircuit.KeyCircuit
  := do
  if self.round = 1#usize
  then
    let i := Slice.len outs
    let i1 ← keycircuit.TRIT_DRAWS
    let i2 ← keycircuit.RHO_DRAWS + i1
    if i = i2
    then keycircuit.KeyCircuit.take_first self outs
    else
      if self.round = 2#usize
      then
        let i3 := Slice.len outs
        let i4 ← keycircuit.TRIT_DRAWS
        if i3 = i4
        then
          if self.void
          then ok self
          else keycircuit.KeyCircuit.take_second self outs
        else ok { self with void := true }
      else ok { self with void := true }
  else
    if self.round = 2#usize
    then
      let i := Slice.len outs
      let i1 ← keycircuit.TRIT_DRAWS
      if i = i1
      then
        if self.void
        then ok self
        else keycircuit.KeyCircuit.take_second self outs
      else ok { self with void := true }
    else ok { self with void := true }

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::KeyCircuit}::ask]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram.ask
  (self : keycircuit.KeyCircuit) (fresh : shows.Fresh) :
  Result ((alloc.vec.Vec shows.Show) × keycircuit.KeyCircuit × shows.Fresh)
  := do
  let i ← self.round + 1#usize
  match i.val with
  | 1 => keycircuit.KeyCircuit.first { self with round := 1#usize } fresh
  | 2 =>
    let v ← keycircuit.KeyCircuit.second { self with round := 2#usize }
    ok (v, { self with round := 2#usize }, fresh)
  | _ => ok (alloc.vec.Vec.new shows.Show, { self with round := i }, fresh)

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::KeyCircuit}::shows]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram.shows
  (self : keycircuit.KeyCircuit) : Result (Array Std.Usize 2#usize) := do
  let i ← keycircuit.TRIT_DRAWS
  let i1 ← keycircuit.RHO_DRAWS + i
  let i2 ← keycircuit.TRIT_DRAWS
  ok (Array.make 2#usize [ i2, i1 ])

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::KeyCircuit}::fresh]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram.fresh
  (self : keycircuit.KeyCircuit) : Result Std.Usize := do
  keycircuit.FRESH

/-- Trait implementation: [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::KeyCircuit}]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[reducible]
def _root_.gyre_helped.keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram : shows.Program
  keycircuit.KeyCircuit := {
  fresh := keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram.fresh
  shows := keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram.shows
  ask := keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram.ask
  take := keycircuit.KeyCircuit.Insts.Gyre_helpedShowsProgram.take
}

/-- [gyre_helped::keycircuit::{impl core::ops::drop::Drop for gyre_helped::keycircuit::Sigmas}::drop]: loop body 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.CoreOpsDropDrop.drop_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (extension.Ext 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (extension.Ext 11#usize))) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize)) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [gyre_helped::keycircuit::{impl core::ops::drop::Drop for gyre_helped::keycircuit::Sigmas}::drop]: loop 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.CoreOpsDropDrop.drop_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  loop
    (fun (iter1, v1) => keycircuit.Sigmas.Insts.CoreOpsDropDrop.drop_loop0.body
      iter1 v1)
    (iter, v)

/-- [gyre_helped::keycircuit::{impl core::ops::drop::Drop for gyre_helped::keycircuit::Sigmas}::drop]: loop body 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.CoreOpsDropDrop.drop_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (extension.Ext 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (extension.Ext 11#usize))) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize)) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [gyre_helped::keycircuit::{impl core::ops::drop::Drop for gyre_helped::keycircuit::Sigmas}::drop]: loop 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.CoreOpsDropDrop.drop_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  loop
    (fun (iter1, v1) => keycircuit.Sigmas.Insts.CoreOpsDropDrop.drop_loop1.body
      iter1 v1)
    (iter, v)

/-- [gyre_helped::keycircuit::{impl core::ops::drop::Drop for gyre_helped::keycircuit::Sigmas}::drop]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.Sigmas.Insts.CoreOpsDropDrop.drop
  (self : keycircuit.Sigmas) : Result keycircuit.Sigmas := do
  let i := alloc.vec.Vec.len self.k
  let v ←
    keycircuit.Sigmas.Insts.CoreOpsDropDrop.drop_loop0
      { start := 0#usize, «end» := i } self.k
  let i1 := alloc.vec.Vec.len self.out
  let v1 ←
    keycircuit.Sigmas.Insts.CoreOpsDropDrop.drop_loop1
      { start := 0#usize, «end» := i1 } self.out
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize)) self.sigma
  ok { self with k := v, sigma := v2, out := v1 }

/-- Trait implementation: [gyre_helped::keycircuit::{impl core::ops::drop::Drop for gyre_helped::keycircuit::Sigmas}]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[reducible]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  keycircuit.Sigmas := {
  drop := keycircuit.Sigmas.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::Sigmas}::new]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.Sigmas.new
  (k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (sigma : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result keycircuit.Sigmas
  := do
  ok
    {
      round := 0#usize,
      k,
      sigma,
      out := (alloc.vec.Vec.new (alloc.vec.Vec (extension.Ext 11#usize)))
    }

/-- [gyre_helped::keycircuit::{gyre_helped::keycircuit::Sigmas}::sigmas]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.Sigmas.sigmas
  (self : keycircuit.Sigmas) :
  Result (Slice (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  ok (alloc.vec.Vec.deref self.out)

/-- [gyre_helped::keycircuit::product_shows]: loop body 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.product_shows_loop0_loop0.body
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : extension.Ext 11#usize) (b : extension.Ext 11#usize)
  («show» : shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    11#usize) × (extension.Ext 11#usize) × shows.Show) ((extension.Ext
    11#usize) × (extension.Ext 11#usize) × shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b, «show»))
  | some i =>
    let i1 ← c + 11#usize
    let i2 ← i1 - i
    let j ← i2 % 11#usize
    let y ←
      if i > c
      then
        do
        let i3 ← extension.tail 11#usize
        let i4 ← Array.index_usize b j
        mldsa.ring.mul i3 i4
      else Array.index_usize b j
    let i3 ← Array.index_usize a i
    let show1 ← shows.Show.pair «show» i3 y
    ok (cont (iter1, a, b, show1))

/-- [gyre_helped::keycircuit::product_shows]: loop 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.product_shows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : extension.Ext 11#usize)
  (b : extension.Ext 11#usize) (c : Std.Usize) («show» : shows.Show) :
  Result ((extension.Ext 11#usize) × (extension.Ext 11#usize) × shows.Show)
  := do
  loop
    (fun (iter1, a1, b1, show1) => keycircuit.product_shows_loop0_loop0.body c
      iter1 a1 b1 show1)
    (iter, a, b, «show»)

/-- [gyre_helped::keycircuit::product_shows]: loop body 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.product_shows_loop0.body
  (iter : core.ops.range.Range Std.Usize) (a : extension.Ext 11#usize)
  (b : extension.Ext 11#usize) (out : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    11#usize) × (extension.Ext 11#usize) × (alloc.vec.Vec shows.Show))
    (alloc.vec.Vec shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let «show» ← shows.Show.sized shows.Kind.Keep 11#usize
    let (a1, b1, show1) ←
      keycircuit.product_shows_loop0_loop0
        { start := 0#usize, «end» := 11#usize } a b c «show»
    let out1 ← alloc.vec.Vec.push out show1
    ok (cont (iter1, a1, b1, out1))

/-- [gyre_helped::keycircuit::product_shows]: loop 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.product_shows_loop0
  (iter : core.ops.range.Range Std.Usize) (a : extension.Ext 11#usize)
  (b : extension.Ext 11#usize) (out : alloc.vec.Vec shows.Show) :
  Result (alloc.vec.Vec shows.Show)
  := do
  loop
    (fun (iter1, a1, b1, out1) => keycircuit.product_shows_loop0.body iter1 a1
      b1 out1)
    (iter, a, b, out)

/-- [gyre_helped::keycircuit::product_shows]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[reducible]
def _root_.gyre_helped.keycircuit.product_shows
  (a : extension.Ext 11#usize) (b : extension.Ext 11#usize)
  (out : alloc.vec.Vec shows.Show) :
  Result (alloc.vec.Vec shows.Show)
  := do
  keycircuit.product_shows_loop0 { start := 0#usize, «end» := 11#usize } a b
    out

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::take]: loop body 2:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0_loop0.body
  (outs : Slice shows.Out) (i : Std.Usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some c =>
    let i1 ← 256#usize * i
    let i2 ← i1 + p
    let i3 ← i2 * 11#usize
    let i4 ← i3 + c
    let o1 ← Slice.index_usize outs i4
    let i5 ← shows.Out.point o1
    let a ← Array.update e c i5
    ok (cont (iter1, a))

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::take]: loop 2:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (outs : Slice shows.Out)
  (i : Std.Usize) (p : Std.Usize) (e : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, e1) =>
      keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0_loop0.body
      outs i p iter1 e1)
    (iter, e)

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::take]: loop body 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0.body
  (outs : Slice shows.Out) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some p =>
    let e := Array.repeat 11#usize 0#u32
    let e1 ←
      keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0_loop0
        { start := 0#usize, «end» := 11#usize } outs i p e
    let row1 ← alloc.vec.Vec.push row e1
    ok (cont (iter1, row1))

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::take]: loop 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (outs : Slice shows.Out)
  (i : Std.Usize) (row : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, row1) =>
      keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0.body
      outs i iter1 row1)
    (iter, row)

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::take]: loop body 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0.body
  (outs : Slice shows.Out) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (extension.Ext 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let row := alloc.vec.Vec.with_capacity (extension.Ext 11#usize) 256#usize
    let row1 ←
      keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0_loop0
        { start := 0#usize, «end» := 256#usize } outs i row
    let v1 ← alloc.vec.Vec.push v row1
    ok (cont (iter1, v1))

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::take]: loop 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (outs : Slice shows.Out) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  loop
    (fun (iter1, v1) =>
      keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0.body outs
      iter1 v1)
    (iter, v)

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::take]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take
  (self : keycircuit.Sigmas) (outs : Slice shows.Out) :
  Result keycircuit.Sigmas
  := do
  let i := Slice.len outs
  let i1 ← 11#usize * 256#usize
  let i2 := alloc.vec.Vec.len self.k
  let i3 ← i1 * i2
  if i != i3
  then ok self
  else
    let i4 := alloc.vec.Vec.len self.k
    let v :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec (extension.Ext 11#usize)) i4
    let i5 := alloc.vec.Vec.len self.k
    let v1 ←
      keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take_loop0
        { start := 0#usize, «end» := i5 } v outs
    ok { self with out := v1 }

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::ask]: loop body 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (v1 : alloc.vec.Vec (extension.Ext 11#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    shows.Show)) (alloc.vec.Vec shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (extension.Ext 11#usize))) v i
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        11#usize)) v2 p
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (extension.Ext
        11#usize)) v1 p
    let out1 ← keycircuit.product_shows e e1 out
    ok (cont (iter1, out1))

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::ask]: loop 1:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (v1 : alloc.vec.Vec (extension.Ext 11#usize))
  (out : alloc.vec.Vec shows.Show) (i : Std.Usize) :
  Result (alloc.vec.Vec shows.Show)
  := do
  loop
    (fun (iter1, out1) =>
      keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0_loop0.body v v1
      i iter1 out1)
    (iter, out)

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::ask]: loop body 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (v1 : alloc.vec.Vec (extension.Ext 11#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    shows.Show)) (alloc.vec.Vec shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0_loop0
        { start := 0#usize, «end» := 256#usize } v v1 out i
    ok (cont (iter1, out1))

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::ask]: loop 0:
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[rust_loop]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (v1 : alloc.vec.Vec (extension.Ext 11#usize))
  (out : alloc.vec.Vec shows.Show) :
  Result (alloc.vec.Vec shows.Show)
  := do
  loop
    (fun (iter1, out1) =>
      keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0.body v v1 iter1
      out1)
    (iter, out)

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::ask]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.ask
  (self : keycircuit.Sigmas) (_fresh : shows.Fresh) :
  Result ((alloc.vec.Vec shows.Show) × keycircuit.Sigmas × shows.Fresh)
  := do
  let i ← self.round + 1#usize
  if i != 1#usize
  then ok (alloc.vec.Vec.new shows.Show, { self with round := i }, _fresh)
  else
    let i1 ← 11#usize * 256#usize
    let i2 := alloc.vec.Vec.len self.k
    let i3 ← i1 * i2
    let out := alloc.vec.Vec.with_capacity shows.Show i3
    let i4 := alloc.vec.Vec.len self.k
    let out1 ←
      keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.ask_loop0
        { start := 0#usize, «end» := i4 } self.k self.sigma out
    ok (out1, { self with round := i }, _fresh)

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::shows]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.shows
  (self : keycircuit.Sigmas) : Result (Array Std.Usize 2#usize) := do
  let i ← 11#usize * 256#usize
  let i1 := alloc.vec.Vec.len self.k
  let i2 ← i * i1
  ok (Array.make 2#usize [ i2, 0#usize ])

/-- [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}::fresh]:
    Source: 'gyre-helped/src/keycircuit.rs' -/
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.fresh
  (self : keycircuit.Sigmas) : Result Std.Usize := do
  ok 0#usize

/-- Trait implementation: [gyre_helped::keycircuit::{impl gyre_helped::shows::Program for gyre_helped::keycircuit::Sigmas}]
    Source: 'gyre-helped/src/keycircuit.rs' -/
@[reducible]
def _root_.gyre_helped.keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram : shows.Program
  keycircuit.Sigmas := {
  fresh := keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.fresh
  shows := keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.shows
  ask := keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.ask
  take := keycircuit.Sigmas.Insts.Gyre_helpedShowsProgram.take
}

end gyre_helped
