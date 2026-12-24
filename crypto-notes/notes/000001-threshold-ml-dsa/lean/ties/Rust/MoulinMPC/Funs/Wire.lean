-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Labels
import Rust.MoulinMPC.Funs.Parties
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::gets]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.gets
  (self : wire.Field) (parties1 : parties.Parties) (place : Std.Usize) :
  Result Bool
  := do
  parties.Parties.holds parties1 self.to place

/-- [moulin_mpc::wire::repeated]: loop body 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.repeated_loop.body
  (vectors : Slice moulin_core.pack.Vector)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone out vectors
    ok (cont (iter1, out1))

/-- [moulin_mpc::wire::repeated]: loop 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.repeated_loop
  (iter : core.ops.range.Range Std.Usize)
  (vectors : Slice moulin_core.pack.Vector)
  (out : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, out1) => wire.repeated_loop.body vectors iter1 out1)
    (iter, out)

/-- [moulin_mpc::wire::repeated]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.repeated
  (vectors : Slice moulin_core.pack.Vector) (times : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let i := Slice.len vectors
  let i1 ← i * times
  let out := alloc.vec.Vec.with_capacity moulin_core.pack.Vector i1
  wire.repeated_loop { start := 0#usize, «end» := times } vectors out

/-- [moulin_mpc::wire::TAG]
    Source: 'moulin/mpc/src/wire.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.wire.TAG : Std.Usize := 32#usize

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::private_in]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.private_in
  (self : wire.Field) (parties1 : parties.Parties) (place : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let b ← wire.Field.gets self parties1 place
  if b
  then
    let senders ← parties.Parties.others parties1 self.from place
    match self.route with
    | wire.Route.Listed => ok (alloc.vec.Vec.new moulin_core.pack.Vector)
    | wire.Route.Summed => ok (alloc.vec.Vec.new moulin_core.pack.Vector)
    | wire.Route.Echo _ =>
      let i ← wire.TAG * senders
      let v ← moulin_core.pack.Vector.bytes i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
          moulin_core.pack.Vector 1#usize))
      ok (alloc.slice.Slice.into_vec y)
    | wire.Route.Handed =>
      let s := alloc.vec.Vec.deref self.entry
      wire.repeated s senders
    | wire.Route.Products =>
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.held place
      let v ← moulin_core.pack.Vector.values i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
          moulin_core.pack.Vector 1#usize))
      ok (alloc.slice.Slice.into_vec y)
  else ok (alloc.vec.Vec.new moulin_core.pack.Vector)

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::read_by]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.read_by
  (self : wire.Field) (parties1 : parties.Parties) (place : Std.Usize) :
  Result Bool
  := do
  let b ← parties.Parties.is_new parties1 place
  if b
  then
    core.cmp.PartialEq.ne.trait_default parties.Side.Insts.CoreCmpPartialEqSide
      self.to parties.Side.Signers
  else ok true

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::entry_of]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.entry_of
  (self : wire.Field) (parties1 : parties.Parties) (place : Std.Usize) :
  Result (Slice moulin_core.pack.Vector)
  := do
  let b ← parties.Parties.is_new parties1 place
  if b
  then ok (alloc.vec.Vec.deref self.new_entry)
  else ok (alloc.vec.Vec.deref self.entry)

/-- [moulin_mpc::wire::summed]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.summed
  (vector : moulin_core.pack.Vector) (senders : Std.Usize) :
  Result moulin_core.pack.Vector
  := do
  let more ←
    if vector.modulus = 0#u64
    then
      do
      let i ← core.num.Usize.next_power_of_two senders
      core.num.Usize.ilog2 i
    else ok 0#u32
  let i ← vector.bits + more
  ok { vector with bits := i }

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::common_in]: loop body 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.Field.common_in_loop0.body
  (v : alloc.vec.Vec moulin_core.pack.Vector)
  (v1 : alloc.vec.Vec moulin_core.pack.Vector) (s : parties.Side)
  (s1 : parties.Side) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (parties1 : parties.Parties) (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some place =>
    let s2 ←
      wire.Field.entry_of
        {
          route := wire.Route.Listed,
          entry := v,
          new_entry := v1,
          «from» := s,
          «to» := s1,
          opened := i,
          held := v2
        } parties1 place
    let form1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone form s2
    ok (cont (iter1, form1))

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::common_in]: loop 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.Field.common_in_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.pack.Vector)
  (v1 : alloc.vec.Vec moulin_core.pack.Vector) (s : parties.Side)
  (s1 : parties.Side) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (parties1 : parties.Parties) (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => wire.Field.common_in_loop0.body v v1 s s1 i v2
      parties1 iter1 form1)
    (iter, form)

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::common_in]: loop body 1:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.Field.common_in_loop1.body
  (v : alloc.vec.Vec moulin_core.pack.Vector) (s : parties.Side)
  (parties1 : parties.Parties) (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) v i
    let i1 ← parties.Parties.size parties1 s
    let v2 ← wire.summed v1 i1
    let form1 ← alloc.vec.Vec.push form v2
    ok (cont (iter1, form1))

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::common_in]: loop 1:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.Field.common_in_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.pack.Vector) (s : parties.Side)
  (parties1 : parties.Parties) (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => wire.Field.common_in_loop1.body v s parties1 iter1
      form1)
    (iter, form)

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::common_in]: loop body 2:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.Field.common_in_loop2.body
  (e : labels.Echo) (v : alloc.vec.Vec moulin_core.pack.Vector)
  (v1 : alloc.vec.Vec moulin_core.pack.Vector) (s : parties.Side)
  (s1 : parties.Side) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (parties1 : parties.Parties) (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some place =>
    let s2 ←
      wire.Field.entry_of
        {
          route := (wire.Route.Echo e),
          entry := v,
          new_entry := v1,
          «from» := s,
          «to» := s1,
          opened := i,
          held := v2
        } parties1 place
    let form1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone form s2
    ok (cont (iter1, form1))

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::common_in]: loop 2:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.Field.common_in_loop2
  (iter : core.ops.range.Range Std.Usize) (e : labels.Echo)
  (v : alloc.vec.Vec moulin_core.pack.Vector)
  (v1 : alloc.vec.Vec moulin_core.pack.Vector) (s : parties.Side)
  (s1 : parties.Side) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (parties1 : parties.Parties) (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => wire.Field.common_in_loop2.body e v v1 s s1 i v2
      parties1 iter1 form1)
    (iter, form)

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::common_in]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.common_in
  (self : wire.Field) (parties1 : parties.Parties) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let senders ← parties.Parties.places parties1 self.from
  match self.route with
  | wire.Route.Listed =>
    wire.Field.common_in_loop0 senders self.entry self.new_entry self.from
      self.to self.opened self.held parties1 (alloc.vec.Vec.new
      moulin_core.pack.Vector)
  | wire.Route.Summed =>
    let i := alloc.vec.Vec.len self.entry
    wire.Field.common_in_loop1 { start := 0#usize, «end» := i } self.entry
      self.from parties1 (alloc.vec.Vec.new moulin_core.pack.Vector)
  | wire.Route.Echo e =>
    wire.Field.common_in_loop2 senders e self.entry self.new_entry self.from
      self.to self.opened self.held parties1 (alloc.vec.Vec.new
      moulin_core.pack.Vector)
  | wire.Route.Handed => ok (alloc.vec.Vec.new moulin_core.pack.Vector)
  | wire.Route.Products =>
    let v ← moulin_core.pack.Vector.values self.opened
    alloc.vec.Vec.push (alloc.vec.Vec.new moulin_core.pack.Vector) v

/-- [moulin_mpc::wire::senders]: loop body 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.senders_loop.body
  (fields : Slice wire.Field) (iter : core.ops.range.Range Std.Usize)
  (group : parties.Side) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × parties.Side)
    parties.Side)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done group)
  | some i =>
    let f ← Slice.index_usize fields i
    let b ←
      core.cmp.PartialEq.ne.trait_default
        parties.Side.Insts.CoreCmpPartialEqSide f.from group
    if b
    then ok (cont (iter1, parties.Side.All))
    else ok (cont (iter1, group))

/-- [moulin_mpc::wire::senders]: loop 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.senders_loop
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (group : parties.Side) :
  Result parties.Side
  := do
  loop
    (fun (iter1, group1) => wire.senders_loop.body fields iter1 group1)
    (iter, group)

/-- [moulin_mpc::wire::senders]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.senders (fields : Slice wire.Field) : Result parties.Side := do
  let b ← core.slice.Slice.is_empty fields
  if b
  then ok parties.Side.Signers
  else
    let f ← Slice.index_usize fields 0#usize
    let i := Slice.len fields
    wire.senders_loop { start := 1#usize, «end» := i } fields f.from

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::lists]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.lists (self : wire.Field) : Result Bool := do
  match self.route with
  | wire.Route.Listed => ok true
  | wire.Route.Summed => ok false
  | wire.Route.Echo _ => ok true
  | wire.Route.Handed => ok false
  | wire.Route.Products => ok false

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::sends]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.sends
  (self : wire.Field) (parties1 : parties.Parties) (place : Std.Usize) :
  Result Bool
  := do
  parties.Parties.holds parties1 self.from place

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::sent_in]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.sent_in
  (self : wire.Field) (parties1 : parties.Parties) (place : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let b ← wire.Field.sends self parties1 place
  if b
  then
    let entry ← wire.Field.entry_of self parties1 place
    let receivers ← parties.Parties.others parties1 self.to place
    match self.route with
    | wire.Route.Listed =>
      alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone
        entry
    | wire.Route.Summed =>
      alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone
        entry
    | wire.Route.Echo _ =>
      let form ←
        alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone
          entry
      let i ← wire.TAG * receivers
      let v ← moulin_core.pack.Vector.bytes i
      alloc.vec.Vec.push form v
    | wire.Route.Handed => wire.repeated entry receivers
    | wire.Route.Products =>
      alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone
        entry
  else ok (alloc.vec.Vec.new moulin_core.pack.Vector)

/-- [moulin_mpc::wire::sent_by]: loop body 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.sent_by_loop.body
  (fields : Slice wire.Field) (parties1 : parties.Parties) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let f ← Slice.index_usize fields i
    let v ← wire.Field.sent_in f parties1 place
    let s := alloc.vec.Vec.deref v
    let form1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone form s
    ok (cont (iter1, form1))

/-- [moulin_mpc::wire::sent_by]: loop 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.sent_by_loop
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (parties1 : parties.Parties) (place : Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => wire.sent_by_loop.body fields parties1 place iter1
      form1)
    (iter, form)

/-- [moulin_mpc::wire::sent_by]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.sent_by
  (fields : Slice wire.Field) (parties1 : parties.Parties) (place : Std.Usize)
  :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let i := Slice.len fields
  wire.sent_by_loop { start := 0#usize, «end» := i } fields parties1 place
    (alloc.vec.Vec.new moulin_core.pack.Vector)

/-- [moulin_mpc::wire::private_to]: loop body 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.private_to_loop.body
  (fields : Slice wire.Field) (parties1 : parties.Parties) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let f ← Slice.index_usize fields i
    let v ← wire.Field.private_in f parties1 place
    let s := alloc.vec.Vec.deref v
    let form1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone form s
    ok (cont (iter1, form1))

/-- [moulin_mpc::wire::private_to]: loop 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.private_to_loop
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (parties1 : parties.Parties) (place : Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => wire.private_to_loop.body fields parties1 place
      iter1 form1)
    (iter, form)

/-- [moulin_mpc::wire::private_to]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.private_to
  (fields : Slice wire.Field) (parties1 : parties.Parties) (place : Std.Usize)
  :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let i := Slice.len fields
  wire.private_to_loop { start := 0#usize, «end» := i } fields parties1 place
    (alloc.vec.Vec.new moulin_core.pack.Vector)

/-- [moulin_mpc::wire::common_to]: loop body 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.common_to_loop.body
  (fields : Slice wire.Field) (parties1 : parties.Parties) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let f ← Slice.index_usize fields i
    let b ← wire.Field.read_by f parties1 place
    if b
    then
      let f1 ← Slice.index_usize fields i
      let v ← wire.Field.common_in f1 parties1
      let s := alloc.vec.Vec.deref v
      let form1 ←
        alloc.vec.Vec.extend_from_slice
          moulin_core.pack.Vector.Insts.CoreCloneClone form s
      ok (cont (iter1, form1))
    else ok (cont (iter1, form))

/-- [moulin_mpc::wire::common_to]: loop 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.common_to_loop
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (parties1 : parties.Parties) (place : Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => wire.common_to_loop.body fields parties1 place iter1
      form1)
    (iter, form)

/-- [moulin_mpc::wire::common_to]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.common_to
  (fields : Slice wire.Field) (parties1 : parties.Parties) (place : Std.Usize)
  :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let i := Slice.len fields
  let form ←
    wire.common_to_loop { start := 0#usize, «end» := i } fields parties1 place
      (alloc.vec.Vec.new moulin_core.pack.Vector)
  let b ← parties.Parties.is_new parties1 place
  if b
  then let v ← moulin_core.pack.Vector.bytes 64#usize
       alloc.vec.Vec.push form v
  else ok form

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::new]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.new
  (route : wire.Route) (entry : Slice moulin_core.pack.Vector) :
  Result wire.Field
  := do
  let v ←
    alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone entry
  let v1 ←
    alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone entry
  ok
    {
      route,
      entry := v,
      new_entry := v1,
      «from» := parties.Side.Signers,
      «to» := parties.Side.Signers,
      opened := 0#usize,
      held := (alloc.vec.Vec.new Std.Usize)
    }

/-- [moulin_mpc::wire::{impl core::clone::Clone for moulin_mpc::wire::Route}::clone]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Route.Insts.CoreCloneClone.clone
  (self : wire.Route) : Result wire.Route := do
  ok self

/-- [moulin_mpc::wire::{impl core::clone::Clone for moulin_mpc::wire::Field}::clone]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.Insts.CoreCloneClone.clone
  (self : wire.Field) : Result wire.Field := do
  let r ← wire.Route.Insts.CoreCloneClone.clone self.route
  let v ←
    alloc.vec.CloneVec.clone moulin_core.pack.Vector.Insts.CoreCloneClone
      self.entry
  let v1 ←
    alloc.vec.CloneVec.clone moulin_core.pack.Vector.Insts.CoreCloneClone
      self.new_entry
  let s ← parties.Side.Insts.CoreCloneClone.clone self.from
  let s1 ← parties.Side.Insts.CoreCloneClone.clone self.to
  let i ← lift (core.clone.impls.CloneUsize.clone self.opened)
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.held
  ok
    {
      route := r,
      entry := v,
      new_entry := v1,
      «from» := s,
      «to» := s1,
      opened := i,
      held := v2
    }

/-- Trait implementation: [moulin_mpc::wire::{impl core::clone::Clone for moulin_mpc::wire::Field}]
    Source: 'moulin/mpc/src/wire.rs' -/
@[reducible]
def _root_.moulin_mpc.wire.Field.Insts.CoreCloneClone : core.clone.Clone wire.Field := {
  clone := wire.Field.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::wire::read_long]: loop body 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.read_long_loop.body
  (words : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) words
        i
    let i2 ← lift (UScalar.cast .U128 i1)
    let values1 ← alloc.vec.Vec.push values i2
    ok (cont (iter1, values1))

/-- [moulin_mpc::wire::read_long]: loop 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.read_long_loop
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec Std.U64)
  (values : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, values1) => wire.read_long_loop.body words iter1 values1)
    (iter, values)

/-- [moulin_mpc::wire::read_long]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.read_long
  (form : moulin_core.pack.Vector) (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U128)
  := do
  if form.bits > 64#u32
  then moulin_core.pack.Vector.read_wide form bytes
  else
    let words ← moulin_core.pack.Vector.read_words form bytes
    let i := alloc.vec.Vec.len words
    let values := alloc.vec.Vec.with_capacity Std.U128 i
    let i1 := alloc.vec.Vec.len words
    wire.read_long_loop { start := 0#usize, «end» := i1 } words values

/-- [moulin_mpc::wire::write_long]: loop body 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.write_long_loop.body
  (values : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec Std.U64) («over» : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.U128) ((alloc.vec.Vec Std.U64) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (words, «over»))
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U64 i1)
    let words1 ← alloc.vec.Vec.push words i2
    let i3 ← Slice.index_usize values i
    let i4 ← i3 >>> 64#i32
    let over1 ← lift («over» ||| i4)
    ok (cont (iter1, words1, over1))

/-- [moulin_mpc::wire::write_long]: loop 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.write_long_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U128)
  (words : alloc.vec.Vec Std.U64) («over» : Std.U128) :
  Result ((alloc.vec.Vec Std.U64) × Std.U128)
  := do
  loop
    (fun (iter1, words1, over1) => wire.write_long_loop.body values iter1
      words1 over1)
    (iter, words, «over»)

/-- [moulin_mpc::wire::write_long]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.write_long
  (form : moulin_core.pack.Vector) (out : alloc.vec.Vec Std.U8)
  (values : Slice Std.U128) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if form.bits > 64#u32
  then moulin_core.pack.Vector.write_wide form out values
  else
    let i := Slice.len values
    let words := alloc.vec.Vec.with_capacity Std.U64 i
    let i1 := Slice.len values
    let (words1, «over») ←
      wire.write_long_loop { start := 0#usize, «end» := i1 } values words
        0#u128
    massert («over» = 0#u128)
    let s := alloc.vec.Vec.deref words1
    moulin_core.pack.Vector.write_words form out s

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::products]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.products
  (entry : moulin_core.pack.Vector) (opened : Std.Usize)
  (held : alloc.vec.Vec Std.Usize) :
  Result wire.Field
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ entry ]))
  let field ← wire.Field.new wire.Route.Products s
  ok { field with opened, held }

/-- [moulin_mpc::wire::{impl core::cmp::PartialEq<moulin_mpc::wire::Route> for moulin_mpc::wire::Route}::eq]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Route.Insts.CoreCmpPartialEqRoute.eq
  (self : wire.Route) (other : wire.Route) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | wire.Route.Listed => ok true
    | wire.Route.Summed => ok true
    | wire.Route.Echo __self_0 =>
      match other with
      | wire.Route.Listed => ok true
      | wire.Route.Summed => ok true
      | wire.Route.Echo __arg1_0 =>
        labels.Echo.Insts.CoreCmpPartialEqEcho.eq __self_0 __arg1_0
      | wire.Route.Handed => ok true
      | wire.Route.Products => ok true
    | wire.Route.Handed => ok true
    | wire.Route.Products => ok true
  else ok false

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::values]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.values (count : Std.Usize) : Result wire.Field := do
  let v ← moulin_core.pack.Vector.values count
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  wire.Field.new wire.Route.Summed s

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::between]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.between
  (self : wire.Field) («from» : parties.Side) («to» : parties.Side) :
  Result wire.Field
  := do
  ok { self with «from», «to» }

/-- [moulin_mpc::wire::readers]: loop body 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.wire.readers_loop.body
  (fields : Slice wire.Field) (iter : core.ops.range.Range Std.Usize)
  (new : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done new)
  | some i =>
    let f ← Slice.index_usize fields i
    let b ← parties.Side.Insts.CoreCmpPartialEqSide.eq f.to parties.Side.New
    ok (cont (iter1, new && b))

/-- [moulin_mpc::wire::readers]: loop 0:
    Source: 'moulin/mpc/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_mpc.wire.readers_loop
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (new : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, new1) => wire.readers_loop.body fields iter1 new1)
    (iter, new)

/-- [moulin_mpc::wire::readers]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.readers (fields : Slice wire.Field) : Result parties.Side := do
  let b ← core.slice.Slice.is_empty fields
  let i := Slice.len fields
  let new ← wire.readers_loop { start := 0#usize, «end» := i } fields (¬ b)
  if new
  then ok parties.Side.New
  else ok parties.Side.All

/-- Trait implementation: [moulin_mpc::wire::{impl core::clone::Clone for moulin_mpc::wire::Route}]
    Source: 'moulin/mpc/src/wire.rs' -/
@[reducible]
def _root_.moulin_mpc.wire.Route.Insts.CoreCloneClone : core.clone.Clone wire.Route := {
  clone := wire.Route.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::wire::{impl core::marker::Copy for moulin_mpc::wire::Route}]
    Source: 'moulin/mpc/src/wire.rs' -/
@[reducible]
def _root_.moulin_mpc.wire.Route.Insts.CoreMarkerCopy : core.marker.Copy wire.Route := {
  cloneInst := wire.Route.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::wire::{impl core::marker::StructuralPartialEq for moulin_mpc::wire::Route}]
    Source: 'moulin/mpc/src/wire.rs' -/
@[reducible]
def _root_.moulin_mpc.wire.Route.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq wire.Route := {
}

/-- Trait implementation: [moulin_mpc::wire::{impl core::cmp::PartialEq<moulin_mpc::wire::Route> for moulin_mpc::wire::Route}]
    Source: 'moulin/mpc/src/wire.rs' -/
@[reducible]
impl_def wire.Route.Insts.CoreCmpPartialEqRoute : core.cmp.PartialEq wire.Route
  wire.Route := {
  eq := wire.Route.Insts.CoreCmpPartialEqRoute.eq
  ne := core.cmp.PartialEq.ne.trait_default
    wire.Route.Insts.CoreCmpPartialEqRoute
}

/-- [moulin_mpc::wire::{impl core::cmp::Eq for moulin_mpc::wire::Route}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Route.Insts.CoreCmpEq.assert_fields_are_eq
  (self : wire.Route) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::wire::{impl core::cmp::Eq for moulin_mpc::wire::Route}]
    Source: 'moulin/mpc/src/wire.rs' -/
@[reducible]
def _root_.moulin_mpc.wire.Route.Insts.CoreCmpEq : core.cmp.Eq wire.Route := {
  partialEqInst := wire.Route.Insts.CoreCmpPartialEqRoute
  assert_fields_are_eq := wire.Route.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_mpc::wire::{moulin_mpc::wire::Field}::with_new_entry]:
    Source: 'moulin/mpc/src/wire.rs' -/
def _root_.moulin_mpc.wire.Field.with_new_entry
  (self : wire.Field) (entry : Slice moulin_core.pack.Vector) :
  Result wire.Field
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default wire.Route.Insts.CoreCmpPartialEqRoute
      self.route wire.Route.Handed
  massert b
  let v ←
    alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone entry
  ok { self with new_entry := v }

end moulin_mpc
