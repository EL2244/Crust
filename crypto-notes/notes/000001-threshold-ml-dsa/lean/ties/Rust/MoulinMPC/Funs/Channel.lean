-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.AllocSrcVecMod
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Labels
import Rust.MoulinMPC.Funs.Parties
import Rust.MoulinMPC.Funs.Task
import Rust.MoulinMPC.Funs.Wire
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::channel::PAIR_KEY]
    Source: 'moulin/mpc/src/channel.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.channel.PAIR_KEY : Std.Usize := 32#usize

/-- [moulin_mpc::channel::{moulin_mpc::channel::Round}::new]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Round.new
  (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result channel.Round
  := do
  ok { fields, data }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Round}::with_first]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Round.with_first_loop.body
  (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  let i := alloc.vec.Vec.len data
  let i1 := alloc.vec.Vec.len fields
  if i < i1
  then
    let data1 ← alloc.vec.Vec.push data (alloc.vec.Vec.new Std.U8)
    ok (cont data1)
  else ok (done data)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Round}::with_first]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Round.with_first_loop
  (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun data1 => channel.Round.with_first_loop.body fields data1)
    data

/-- [moulin_mpc::channel::{moulin_mpc::channel::Round}::with_first]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Round.with_first
  (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result channel.Round
  := do
  let data1 ← channel.Round.with_first_loop fields data
  ok { fields, data := data1 }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Round}::silent]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Round.silent
  (fields : alloc.vec.Vec wire.Field) : Result channel.Round := do
  channel.Round.with_first fields (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::at]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Landed.at_loop.body
  (fields : alloc.vec.Vec wire.Field) (parties1 : parties.Parties)
  (place : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (common_at : alloc.vec.Vec Std.Usize) (private_at : alloc.vec.Vec Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (common_at, private_at))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields i
    let b ← wire.Field.read_by f parties1 place
    let read ←
      if b
      then
        do
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            wire.Field) fields i
        let v ← wire.Field.common_in f1 parties1
        let s := alloc.vec.Vec.deref v
        moulin_core.pack.len s
      else ok 0#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        common_at i
    let i2 ← i1 + read
    let common_at1 ← alloc.vec.Vec.push common_at i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        private_at i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields i
    let v ← wire.Field.private_in f1 parties1 place
    let s := alloc.vec.Vec.deref v
    let i4 ← moulin_core.pack.len s
    let i5 ← i3 + i4
    let private_at1 ← alloc.vec.Vec.push private_at i5
    ok (cont (iter1, common_at1, private_at1))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::at]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Landed.at_loop
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field)
  (parties1 : parties.Parties) (place : Std.Usize)
  (common_at : alloc.vec.Vec Std.Usize) (private_at : alloc.vec.Vec Std.Usize)
  :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, common_at1, private_at1) => channel.Landed.at_loop.body fields
      parties1 place iter1 common_at1 private_at1)
    (iter, common_at, private_at)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::at]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.at
  (fields : alloc.vec.Vec wire.Field) (parties1 : parties.Parties)
  (place : Std.Usize) (common : alloc.vec.Vec Std.U8)
  («private» : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result channel.Landed
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let i := alloc.vec.Vec.len fields
  let (common_at, private_at) ←
    channel.Landed.at_loop { start := 0#usize, «end» := i } fields parties1
      place ret ret1
  let thin ← parties.Parties.is_new parties1 place
  ok
    {
      fields,
      parties := parties1,
      common,
      «private»,
      common_at,
      private_at,
      thin
    }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::whole]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Landed.whole_loop.body
  (fields : alloc.vec.Vec wire.Field) (parties1 : parties.Parties)
  (iter : core.ops.range.Range Std.Usize) (common_at : alloc.vec.Vec Std.Usize)
  (private_at : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (common_at, private_at))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        common_at i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields i
    let v ← wire.Field.common_in f parties1
    let s := alloc.vec.Vec.deref v
    let i2 ← moulin_core.pack.len s
    let i3 ← i1 + i2
    let common_at1 ← alloc.vec.Vec.push common_at i3
    let private_at1 ← alloc.vec.Vec.push private_at 0#usize
    ok (cont (iter1, common_at1, private_at1))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::whole]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Landed.whole_loop
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field)
  (parties1 : parties.Parties) (common_at : alloc.vec.Vec Std.Usize)
  (private_at : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, common_at1, private_at1) => channel.Landed.whole_loop.body
      fields parties1 iter1 common_at1 private_at1)
    (iter, common_at, private_at)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::whole]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.whole
  (fields : alloc.vec.Vec wire.Field) (parties1 : parties.Parties)
  (common : alloc.vec.Vec Std.U8) :
  Result channel.Landed
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let i := alloc.vec.Vec.len fields
  let (common_at, private_at) ←
    channel.Landed.whole_loop { start := 0#usize, «end» := i } fields parties1
      ret ret1
  let s ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes)
  ok
    {
      fields,
      parties := parties1,
      common,
      «private» := s,
      common_at,
      private_at,
      thin := false
    }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::count]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.count (self : channel.Landed) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.fields)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::parties]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.impl.parties
  (self : channel.Landed) : Result parties.Parties := do
  ok self.parties

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::fields]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.impl.fields
  (self : channel.Landed) : Result (Slice wire.Field) := do
  ok (alloc.vec.Vec.deref self.fields)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::all_common]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.all_common
  (self : channel.Landed) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.common)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::field]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.field
  (self : channel.Landed) (i : Std.Usize) : Result wire.Field := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
    self.fields i

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::common]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.impl.common
  (self : channel.Landed) (i : Std.Usize) : Result (Slice Std.U8) := do
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.common_at i
  let i2 ← i + 1#usize
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.common_at i2
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.common { start := i1, «end» := i3 }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::private]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.impl.private
  (self : channel.Landed) (i : Std.Usize) : Result (Slice Std.U8) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.private
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.private_at i
  let i2 ← i + 1#usize
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.private_at i2
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := i1, «end» := i3 }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::senders]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.senders
  (self : channel.Landed) (i : Std.Usize) : Result Std.Usize := do
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  parties.Parties.size self.parties f.from

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::forms]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.forms
  (self : channel.Landed) (i : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  wire.Field.common_in f self.parties

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::entry]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Landed.entry_loop.body
  (p : parties.Parties) (r : wire.Route)
  (v : alloc.vec.Vec moulin_core.pack.Vector)
  (v1 : alloc.vec.Vec moulin_core.pack.Vector) (s : parties.Side)
  (s1 : parties.Side) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (start : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done start)
  | some other =>
    let s2 ←
      wire.Field.entry_of
        {
          route := r,
          entry := v,
          new_entry := v1,
          «from» := s,
          «to» := s1,
          opened := i,
          held := v2
        } p other
    let i1 ← moulin_core.pack.len s2
    let start1 ← start + i1
    ok (cont (iter1, start1))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::entry]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Landed.entry_loop
  (iter : core.ops.range.Range Std.Usize) (p : parties.Parties)
  (r : wire.Route) (v : alloc.vec.Vec moulin_core.pack.Vector)
  (v1 : alloc.vec.Vec moulin_core.pack.Vector) (s : parties.Side)
  (s1 : parties.Side) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (start : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, start1) => channel.Landed.entry_loop.body p r v v1 s s1 i v2
      iter1 start1)
    (iter, start)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::entry]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.entry
  (self : channel.Landed) (i : Std.Usize) (place : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let field ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  let start ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.common_at i
  let r ← parties.Parties.places self.parties field.from
  let start1 ←
    channel.Landed.entry_loop { r with «end» := place } self.parties
      field.route field.entry field.new_entry field.from field.to field.opened
      field.held start
  let s ← wire.Field.entry_of field self.parties place
  let i1 ← moulin_core.pack.len s
  let i2 ← start1 + i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.common { start := start1, «end» := i2 }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::handed]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.handed
  (self : channel.Landed) (i : Std.Usize) (k : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  let s := alloc.vec.Vec.deref f.entry
  let size ← moulin_core.pack.len s
  let s1 ← channel.Landed.impl.private self i
  let i1 ← size * k
  let i2 ← k + 1#usize
  let i3 ← size * i2
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) s1 { start := i1, «end» := i3 }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::values]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.values
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Landed) (i : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let s ← channel.Landed.impl.common self i
  moulin_core.pack.read_into moulin_corefieldScalarInst s (alloc.vec.Vec.new F)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::listed]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Landed.listed_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (v : alloc.vec.Vec wire.Field) (p : parties.Parties)
  (v1 : alloc.vec.Vec Std.U8)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize) (b : Bool)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some place =>
    let s1 ←
      channel.Landed.entry
        {
          fields := v,
          parties := p,
          common := v1,
          «private» := s,
          common_at := v2,
          private_at := v3,
          thin := b
        } i place
    let values1 ←
      moulin_core.pack.read_into moulin_corefieldScalarInst s1 values
    ok (cont (iter1, values1))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::listed]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Landed.listed_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (p : parties.Parties) (v1 : alloc.vec.Vec Std.U8)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize) (b : Bool)
  (i : Std.Usize) (values : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, values1) => channel.Landed.listed_loop.body
      moulin_corefieldScalarInst v p v1 s v2 v3 b i iter1 values1)
    (iter, values)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::listed]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.listed
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Landed) (i : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  let «from» ← parties.Parties.places self.parties f.from
  channel.Landed.listed_loop moulin_corefieldScalarInst «from» self.fields
    self.parties self.common self.private self.common_at self.private_at
    self.thin i (alloc.vec.Vec.new F)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::thinned]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Landed.thinned_loop.body
  (v : alloc.vec.Vec wire.Field) (p : parties.Parties)
  (v1 : alloc.vec.Vec Std.U8)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize) (read : alloc.vec.Vec Std.U8)
  (rest : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (read, rest))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let b1 ←
      parties.Side.Insts.CoreCmpPartialEqSide.eq f.to parties.Side.Signers
    if b1
    then
      let s1 ←
        channel.Landed.impl.common
          {
            fields := v,
            parties := p,
            common := v1,
            «private» := s,
            common_at := v2,
            private_at := v3,
            thin := b
          } i
      let rest1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 rest s1
      ok (cont (iter1, read, rest1))
    else
      let s1 ←
        channel.Landed.impl.common
          {
            fields := v,
            parties := p,
            common := v1,
            «private» := s,
            common_at := v2,
            private_at := v3,
            thin := b
          } i
      let read1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 read s1
      ok (cont (iter1, read1, rest))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::thinned]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Landed.thinned_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (p : parties.Parties) (v1 : alloc.vec.Vec Std.U8)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize) (b : Bool)
  (read : alloc.vec.Vec Std.U8) (rest : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, read1, rest1) => channel.Landed.thinned_loop.body v p v1 s v2
      v3 b iter1 read1 rest1)
    (iter, read, rest)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::thinned]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.thinned
  (self : channel.Landed) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.fields
  let (read, rest) ←
    channel.Landed.thinned_loop { start := 0#usize, «end» := i } self.fields
      self.parties self.common self.private self.common_at self.private_at
      self.thin (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref rest
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let a ← moulin_core.hash.hash labels.REST s1
  let s2 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 read s2

/-- [moulin_mpc::channel::{moulin_mpc::channel::Landed}::digest]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Landed.digest
  (self : channel.Landed) (before : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default task.Kind.Insts.CoreCmpPartialEqKind
      self.parties.kind task.Kind.Reshare
  if b
  then
    let s ← lift (Array.to_slice before)
    let s1 := alloc.vec.Vec.deref self.common
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    moulin_core.hash.hash labels.VIEW s2
  else
    let thin ←
      if self.thin
      then
        let s := alloc.vec.Vec.deref self.common
        alloc.slice.Slice.to_vec core.clone.CloneU8 s
      else channel.Landed.thinned self
    let i := alloc.vec.Vec.len thin
    let cut ← i - 64#usize
    let s ← lift (Array.to_slice before)
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        thin { «end» := cut }
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) thin { start := cut }
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    moulin_core.hash.hash labels.VIEW s3

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::party]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.party
  (task1 : task.Task) (new : Std.Usize) (place : Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (crs_seed : Option (Array Std.U8 64#usize)) :
  Result channel.Channel
  := do
  let parties1 ← parties.Parties.of task1 new
  let sid := Array.repeat 64#usize 0#u8
  let digest := Array.repeat 64#usize 0#u8
  ok
    {
      parties := parties1,
      place,
      is_party := true,
      sid,
      digest,
      crs_seed,
      keys,
      next := 0#u16,
      task := (some task1),
      waiting := none,
      own := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::coordinator]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.coordinator
  (task1 : task.Task) (new : Std.Usize)
  (crs_seed : Option (Array Std.U8 64#usize)) :
  Result channel.Channel
  := do
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let channel1 ← channel.Channel.party task1 new 0#usize s crs_seed
  ok { channel1 with is_party := false }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::on]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.on
  (self : channel.Channel) (digest : Array Std.U8 64#usize) :
  Result channel.Channel
  := do
  let p ← parties.Parties.Insts.CoreCloneClone.clone self.parties
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.keys
  let s := alloc.vec.Vec.deref v
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  ok
    {
      self
        with
        parties := p,
        digest,
        keys := s1,
        next := 1#u16,
        task := none,
        waiting := none,
        own := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::kept]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.kept
  (self : channel.Channel) : Result channel.Channel := do
  channel.Channel.on self self.digest

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::branch]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.branch
  (self : channel.Channel) (attempts : Slice Std.U8) (message : Slice Std.U8) :
  Result channel.Channel
  := do
  let s ← lift (Array.to_slice self.digest)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ s, attempts, message ]))
  let a ← moulin_core.hash.hash labels.SIGN s1
  channel.Channel.on self a

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::round]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.round (self : channel.Channel) : Result Std.U16 := do
  ok self.next

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::index]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.index (self : channel.Channel) : Result Std.U8 := do
  parties.Parties.index self.parties self.place

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::key]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.key
  (self : channel.Channel) (other : Std.Usize) : Result (Slice Std.U8) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.keys
  let i ← channel.PAIR_KEY * other
  let i1 ← other + 1#usize
  let i2 ← channel.PAIR_KEY * i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := i, «end» := i2 }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::set_key]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.set_key
  (self : channel.Channel) (other : Std.Usize) (key : Slice Std.U8) :
  Result channel.Channel
  := do
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.keys
  let i ← channel.PAIR_KEY * other
  let i1 ← other + 1#usize
  let i2 ← channel.PAIR_KEY * i1
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      v { start := i, «end» := i2 }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s key
  let v1 := index_mut_back s1
  let s2 := deref_mut_back v1
  ok { self with keys := s2 }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::tag]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.tag
  (self : channel.Channel) (echo : labels.Echo) (other : Std.Usize)
  (i : Std.Usize) (j : Std.Usize) (entry : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let «from» ← parties.Parties.number_bytes self.parties i
  let «to» ← parties.Parties.number_bytes self.parties j
  let s ← channel.Channel.key self other
  let v ← labels.Echo.name echo
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref «from»
  let s3 := alloc.vec.Vec.deref «to»
  let s4 ← lift (Array.to_slice self.digest)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s1, s2, s3, s4, entry ]))
  let s6 ← moulin_core.hash.prf s labels.ECHO s5
  let (a, _) ← moulin_core.hash.Stream.bytes 32#usize s6
  ok a

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::append_tags]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Channel.append_tags_loop.body
  (p : parties.Parties) (i : Std.Usize) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (echo : labels.Echo)
  (entry : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (message : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done message)
  | some other =>
    if other != i
    then
      let a2 ←
        channel.Channel.tag
          {
            parties := p,
            place := i,
            is_party := b,
            sid := a,
            digest := a1,
            crs_seed := o,
            keys := s,
            next := i1,
            task := o1,
            waiting := o2,
            own := v
          } echo other i other entry
      let s1 ← lift (Array.to_slice a2)
      let message1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message s1
      ok (cont (iter1, message1))
    else ok (cont (iter1, message))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::append_tags]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Channel.append_tags_loop
  (iter : core.ops.range.Range Std.Usize) (p : parties.Parties) (i : Std.Usize)
  (b : Bool) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (message : alloc.vec.Vec Std.U8)
  (echo : labels.Echo) (entry : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message1) => channel.Channel.append_tags_loop.body p i b a a1
      o s i1 o1 o2 v echo entry iter1 message1)
    (iter, message)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::append_tags]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.append_tags
  (self : channel.Channel) (message : alloc.vec.Vec Std.U8)
  (echo : labels.Echo) («to» : parties.Side) (entry : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let receivers ← parties.Parties.places self.parties «to»
  channel.Channel.append_tags_loop receivers self.parties self.place
    self.is_party self.sid self.digest self.crs_seed self.keys self.next
    self.task self.waiting self.own message echo entry

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::append]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.append
  (self : channel.Channel) (message : alloc.vec.Vec Std.U8)
  (field : wire.Field) (entry : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← wire.Field.sends field self.parties self.place
  if b
  then
    let message1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message entry
    match field.route with
    | wire.Route.Listed => ok message1
    | wire.Route.Summed => ok message1
    | wire.Route.Echo echo =>
      channel.Channel.append_tags self message1 echo field.to entry
    | wire.Route.Handed => ok message1
    | wire.Route.Products => ok message1
  else ok message

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::message]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Channel.message_loop.body
  (p : parties.Parties) (i : Std.Usize) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (message : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done message)
  | some i2 =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v1
        i2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v2 i2
    let s1 := alloc.vec.Vec.deref v3
    let message1 ←
      channel.Channel.append
        {
          parties := p,
          place := i,
          is_party := b,
          sid := a,
          digest := a1,
          crs_seed := o,
          keys := s,
          next := i1,
          task := o1,
          waiting := o2,
          own := v
        } message f s1
    ok (cont (iter1, message1))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::message]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Channel.message_loop
  (iter : core.ops.range.Range Std.Usize) (p : parties.Parties) (i : Std.Usize)
  (b : Bool) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (message : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message1) => channel.Channel.message_loop.body p i b a a1 o s
      i1 o1 o2 v v1 v2 iter1 message1)
    (iter, message)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::message]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.message
  (self : channel.Channel) (round : channel.Round) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len round.fields
  let i1 := alloc.vec.Vec.len round.data
  massert (i = i1)
  let s := alloc.vec.Vec.deref round.fields
  let v ← wire.sent_by s self.parties self.place
  let s1 := alloc.vec.Vec.deref v
  let length ← moulin_core.pack.len s1
  let message := alloc.vec.Vec.with_capacity Std.U8 length
  let i2 := alloc.vec.Vec.len round.fields
  let message1 ←
    channel.Channel.message_loop { start := 0#usize, «end» := i2 } self.parties
      self.place self.is_party self.sid self.digest self.crs_seed self.keys
      self.next self.task self.waiting self.own round.fields round.data message
  let i3 := alloc.vec.Vec.len message1
  massert (i3 = length)
  let s2 := alloc.vec.Vec.deref message1
  ct.open_slice core.marker.CopyU8 s2
  ok message1

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::send]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Channel.send_loop.body
  (v : alloc.vec.Vec wire.Field) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let b ← wire.Field.lists f
    if b
    then
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v1 i
      let s := alloc.vec.Vec.deref v3
      let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let v5 ← alloc.vec.Vec.push v2 v4
      ok (cont (iter1, v5))
    else
      let v3 ← alloc.vec.Vec.push v2 (alloc.vec.Vec.new Std.U8)
      ok (cont (iter1, v3))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::send]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Channel.send_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v3) => channel.Channel.send_loop.body v1 v2 iter1 v3)
    (iter, v)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::send]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.send
  (self : channel.Channel) (round : channel.Round) :
  Result ((Option (alloc.vec.Vec Std.U8)) × channel.Channel)
  := do
  let s := alloc.vec.Vec.deref round.fields
  let s1 ← wire.senders s
  let sends ← parties.Parties.holds self.parties s1 self.place
  let message ← channel.Channel.message self round
  let i := alloc.vec.Vec.len round.fields
  let v ←
    channel.Channel.send_loop { start := 0#usize, «end» := i }
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) round.fields round.data
  let i1 ← lift (core.num.U16.wrapping_add self.next 1#u16)
  if sends
  then
    ok (some message,
      { self with next := i1, waiting := (some round.fields), own := v })
  else
    ok (none,
      { self with next := i1, waiting := (some round.fields), own := v })

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::absorb]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.absorb
  (self : channel.Channel) (landed : channel.Landed) :
  Result channel.Channel
  := do
  let (o, o1) := core.option.Option.take self.task
  let (a, a1) ←
    match o with
    | none => ok (self.sid, self.digest)
    | some task1 =>
      do
      let s ← channel.Landed.impl.common landed 0#usize
      let a2 ← task.Task.sid task1 s
      ok (a2, a2)
  let a2 ← channel.Landed.digest landed a1
  ok { self with sid := a, digest := a2, task := o1 }

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::tags_hold]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Channel.tags_hold_loop.body
  (p : parties.Parties) (i : Std.Usize) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (landed : channel.Landed)
  (i2 : Std.Usize) (echo : labels.Echo) (iter : core.ops.range.Range Std.Usize)
  (holds : Bool) (k : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    Bool)
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done holds)
  | some sender =>
    if sender != i
    then
      let s1 ← channel.Landed.entry landed i2 sender
      let due ←
        channel.Channel.tag
          {
            parties := p,
            place := i,
            is_party := b,
            sid := a,
            digest := a1,
            crs_seed := o,
            keys := s,
            next := i1,
            task := o1,
            waiting := o2,
            own := v
          } echo sender sender i s1
      let s2 ← lift (Array.to_slice due)
      let s3 ← channel.Landed.impl.private landed i2
      let i3 ← wire.TAG * k
      let i4 ← k + 1#usize
      let i5 ← wire.TAG * i4
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s3
          { start := i3, «end» := i5 }
      let b1 ← channel.same s2 s4
      let k1 ← k + 1#usize
      ok (cont (iter1, holds && b1, k1))
    else ok (cont (iter1, holds, k))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::tags_hold]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Channel.tags_hold_loop
  (iter : core.ops.range.Range Std.Usize) (p : parties.Parties) (i : Std.Usize)
  (b : Bool) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (landed : channel.Landed)
  (i2 : Std.Usize) (echo : labels.Echo) (holds : Bool) (k : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1, k1) => channel.Channel.tags_hold_loop.body p i b a a1
      o s i1 o1 o2 v landed i2 echo iter1 holds1 k1)
    (iter, holds, k)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::tags_hold]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.tags_hold
  (self : channel.Channel) (landed : channel.Landed) (i : Std.Usize)
  (echo : labels.Echo) :
  Result Bool
  := do
  let f ← channel.Landed.field landed i
  let «from» ← parties.Parties.places self.parties f.from
  channel.Channel.tags_hold_loop «from» self.parties self.place self.is_party
    self.sid self.digest self.crs_seed self.keys self.next self.task
    self.waiting self.own landed i echo true 0#usize

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::echoed]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.echoed
  (self : channel.Channel) (landed : channel.Landed) (i : Std.Usize) :
  Result Bool
  := do
  let f ← channel.Landed.field landed i
  let gets ← wire.Field.gets f self.parties self.place
  let f1 ← channel.Landed.field landed i
  match f1.route with
  | wire.Route.Listed => ok true
  | wire.Route.Summed => ok true
  | wire.Route.Echo echo =>
    if gets
    then channel.Channel.tags_hold self landed i echo
    else ok true
  | wire.Route.Handed => ok true
  | wire.Route.Products => ok true

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::lists_own]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.lists_own
  (self : channel.Channel) (landed : channel.Landed) (i : Std.Usize) :
  Result Bool
  := do
  let field ← channel.Landed.field landed i
  let b ← wire.Field.lists field
  if b
  then
    let b1 ← wire.Field.sends field self.parties self.place
    if b1
    then
      let b2 ← wire.Field.read_by field self.parties self.place
      if b2
      then
        let s ← channel.Landed.entry landed i self.place
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) self.own i
        let s1 := alloc.vec.Vec.deref v
        channel.same s s1
      else ok true
    else ok true
  else ok true

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::receive]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Channel.receive_loop0.body
  (p : parties.Parties) (place : Std.Usize) (b : Bool)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (landed : channel.Landed)
  (iter : core.ops.range.Range Std.Usize) (listed : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done listed)
  | some i1 =>
    let b1 ←
      channel.Channel.lists_own
        {
          parties := p,
          place,
          is_party := b,
          sid := a,
          digest := a1,
          crs_seed := o,
          keys := s,
          next := i,
          task := o1,
          waiting := o2,
          own := v
        } landed i1
    ok (cont (iter1, listed && b1))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::receive]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Channel.receive_loop0
  (iter : core.ops.range.Range Std.Usize) (p : parties.Parties)
  (place : Std.Usize) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (landed : channel.Landed)
  (listed : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, listed1) => channel.Channel.receive_loop0.body p place b a a1
      o s i o1 o2 v landed iter1 listed1)
    (iter, listed)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::receive]: loop body 1:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Channel.receive_loop1.body
  (p : parties.Parties) (place : Std.Usize) (b : Bool)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (landed : channel.Landed)
  (iter : core.ops.range.Range Std.Usize) (tagged : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done tagged)
  | some i1 =>
    let b1 ←
      channel.Channel.echoed
        {
          parties := p,
          place,
          is_party := b,
          sid := a,
          digest := a1,
          crs_seed := o,
          keys := s,
          next := i,
          task := o1,
          waiting := o2,
          own := v
        } landed i1
    ok (cont (iter1, tagged && b1))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::receive]: loop 1:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Channel.receive_loop1
  (iter : core.ops.range.Range Std.Usize) (p : parties.Parties)
  (place : Std.Usize) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (landed : channel.Landed)
  (tagged : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, tagged1) => channel.Channel.receive_loop1.body p place b a a1
      o s i o1 o2 v landed iter1 tagged1)
    (iter, tagged)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::receive]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.receive
  (self : channel.Channel) (incoming : Slice Std.U8) :
  Result ((core.result.Result channel.Landed error.Abort) × channel.Channel)
  := do
  let (o, o1) := core.option.Option.take self.waiting
  let r ← error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let common ← wire.common_to s self.parties self.place
    let s1 := alloc.vec.Vec.deref val
    let «private» ← wire.private_to s1 self.parties self.place
    let s2 := alloc.vec.Vec.deref common
    let cut ← moulin_core.pack.len s2
    let i := Slice.len incoming
    let r1 ← error.check error.Abort.Form (cut <= i)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s3 := alloc.vec.Vec.deref common
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
          { «end» := cut }
      let b ← moulin_core.pack.fits s3 s4
      let b1 : Bool ←
        if b
        then
          do
          let s5 := alloc.vec.Vec.deref «private»
          let s6 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) incoming
              { start := cut }
          moulin_core.pack.fits s5 s6
        else ok false
      let r2 ← error.check error.Abort.Form b1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
            { «end» := cut }
        let common1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
        let s6 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) incoming
            { start := cut }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
        let private1 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) v
        let p ← parties.Parties.Insts.CoreCloneClone.clone self.parties
        let landed ← channel.Landed.at val p self.place common1 private1
        let i1 ← channel.Landed.count landed
        let listed ←
          channel.Channel.receive_loop0 { start := 0#usize, «end» := i1 }
            self.parties self.place self.is_party self.sid self.digest
            self.crs_seed self.keys self.next self.task o1 self.own landed true
        let r3 ← error.check error.Abort.OwnEntry listed
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i2 ← channel.Landed.count landed
          let tagged ←
            channel.Channel.receive_loop1 { start := 0#usize, «end» := i2 }
              self.parties self.place self.is_party self.sid self.digest
              self.crs_seed self.keys self.next self.task o1 self.own landed
              true
          let r4 ← error.check error.Abort.Echo tagged
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let self1 ←
              channel.Channel.absorb { self with waiting := o1 } landed
            ok (core.result.Result.Ok landed, self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                channel.Landed (core.convert.FromSame error.Abort) residual
            ok (r5, { self with waiting := o1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              channel.Landed (core.convert.FromSame error.Abort) residual
          ok (r4, { self with waiting := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            channel.Landed (core.convert.FromSame error.Abort) residual
        ok (r3, { self with waiting := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          channel.Landed (core.convert.FromSame error.Abort) residual
      ok (r2, { self with waiting := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        channel.Landed (core.convert.FromSame error.Abort) residual
    ok (r1, { self with waiting := o1 })

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::key_stream]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.key_stream
  (self : channel.Channel) (other : Std.Usize) (to_other : Bool) :
  Result moulin_core.hash.Stream
  := do
  let (i, j) ←
    if to_other
    then ok (self.place, other)
    else ok (other, self.place)
  let «from» ← parties.Parties.number_bytes self.parties i
  let «to» ← parties.Parties.number_bytes self.parties j
  let s ← channel.Channel.key self other
  let s1 ← lift (Array.to_slice self.sid)
  let s2 := alloc.vec.Vec.deref «from»
  let s3 := alloc.vec.Vec.deref «to»
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  moulin_core.hash.prf s labels.ENCRYPT s4

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::pair_numbers]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.pair_numbers
  (self : channel.Channel) (other : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let (low, high) ←
    if self.place < other
    then ok (self.place, other)
    else ok (other, self.place)
  let v ← parties.Parties.number_bytes self.parties low
  let v1 ← parties.Parties.number_bytes self.parties high
  ok (v, v1)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::zero_stream]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.zero_stream
  (self : channel.Channel) (other : Std.Usize) (label : Str)
  (input : Slice (alloc.vec.Vec Std.U8)) :
  Result moulin_core.hash.Stream
  := do
  let (low, high) ← channel.Channel.pair_numbers self other
  let i := Slice.len input
  if i = 1#usize
  then
    let s ← channel.Channel.key self other
    let s1 := alloc.vec.Vec.deref low
    let s2 := alloc.vec.Vec.deref high
    let v ← Slice.index_usize input 0#usize
    let s3 := alloc.vec.Vec.deref v
    let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
    moulin_core.hash.prf s label s4
  else
    let s ← channel.Channel.key self other
    let s1 := alloc.vec.Vec.deref low
    let s2 := alloc.vec.Vec.deref high
    let v ← Slice.index_usize input 0#usize
    let s3 := alloc.vec.Vec.deref v
    let v1 ← Slice.index_usize input 1#usize
    let s4 := alloc.vec.Vec.deref v1
    let s5 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
    moulin_core.hash.prf s label s5

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::add_four]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Channel.add_four_loop.body
  (self : channel.Channel) (label : Str) (input : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec moulin_core.hash.Stream)
  (starts : alloc.vec.Vec Std.Usize) (adds : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.hash.Stream) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Bool)) ((alloc.vec.Vec moulin_core.hash.Stream) × (alloc.vec.Vec Std.Usize)
    × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (streams, starts, adds))
  | some other =>
    let i := alloc.vec.Vec.len self.parties.signers
    if other < i
    then
      if other != self.place
      then
        let s ← channel.Channel.zero_stream self other label input
        let streams1 ← alloc.vec.Vec.push streams s
        let starts1 ← alloc.vec.Vec.push starts 0#usize
        let adds1 ← alloc.vec.Vec.push adds (self.place < other)
        ok (cont (iter1, streams1, starts1, adds1))
      else ok (cont (iter1, streams, starts, adds))
    else ok (cont (iter1, streams, starts, adds))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::add_four]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Channel.add_four_loop
  (iter : core.ops.range.Range Std.Usize) (self : channel.Channel)
  (label : Str) (input : Slice (alloc.vec.Vec Std.U8))
  (streams : alloc.vec.Vec moulin_core.hash.Stream)
  (starts : alloc.vec.Vec Std.Usize) (adds : alloc.vec.Vec Bool) :
  Result ((alloc.vec.Vec moulin_core.hash.Stream) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, streams1, starts1, adds1) =>
      channel.Channel.add_four_loop.body self label input iter1 streams1
      starts1 adds1)
    (iter, streams, starts, adds)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::add_four]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.add_four
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Channel) (first : Std.Usize) (label : Str)
  (input : Slice (alloc.vec.Vec Std.U8)) (values : Slice F) :
  Result (Slice F)
  := do
  let i ← first + 4#usize
  let (streams, starts, adds) ←
    channel.Channel.add_four_loop { start := first, «end» := i } self label
      input (alloc.vec.Vec.new moulin_core.hash.Stream) (alloc.vec.Vec.new
      Std.Usize) (alloc.vec.Vec.new Bool)
  let b ← alloc.vec.Vec.is_empty Global streams
  if b
  then ok values
  else
    let i1 := Slice.len values
    let s := alloc.vec.Vec.deref starts
    let s1 := alloc.vec.Vec.deref adds
    moulin_core.hash.draws_into moulin_corefieldScalarInst streams i1 values s
      s1

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::add_zero]: loop body 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.channel.Channel.add_zero_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (k : task.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize)
  (b : Bool) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (label : Str)
  (input : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (values : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done values)
  | some group =>
    let i3 ← 4#usize * group
    let values1 ←
      channel.Channel.add_four moulin_corefieldScalarInst
        {
          parties := { kind := k, signers := v, new := i },
          place := i1,
          is_party := b,
          sid := a,
          digest := a1,
          crs_seed := o,
          keys := s,
          next := i2,
          task := o1,
          waiting := o2,
          own := v1
        } i3 label input values
    ok (cont (iter1, values1))

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::add_zero]: loop 0:
    Source: 'moulin/mpc/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_mpc.channel.Channel.add_zero_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (k : task.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (b : Bool)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (label : Str)
  (input : Slice (alloc.vec.Vec Std.U8)) (values : Slice F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, values1) => channel.Channel.add_zero_loop.body
      moulin_corefieldScalarInst k v i i1 b a a1 o s i2 o1 o2 v1 label input
      iter1 values1)
    (iter, values)

/-- [moulin_mpc::channel::{moulin_mpc::channel::Channel}::add_zero]:
    Source: 'moulin/mpc/src/channel.rs' -/
def _root_.moulin_mpc.channel.Channel.add_zero
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Channel) (label : Str) (input : Slice (alloc.vec.Vec Std.U8))
  (values : Slice F) :
  Result (Slice F)
  := do
  if self.is_party
  then
    let i := alloc.vec.Vec.len self.parties.signers
    let i1 ← i + 3#usize
    let i2 ← i1 / 4#usize
    channel.Channel.add_zero_loop moulin_corefieldScalarInst
      { start := 0#usize, «end» := i2 } self.parties.kind self.parties.signers
      self.parties.new self.place self.is_party self.sid self.digest
      self.crs_seed self.keys self.next self.task self.waiting self.own label
      input values
  else ok values

end moulin_mpc
