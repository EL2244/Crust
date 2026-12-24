-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.PackedGiven
import Rust.MoulinMajorityFull.Types.PackedReveal
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::wire::put]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.put_loop.body
  (word : Std.U64) (count : Std.U32) (out : alloc.vec.Vec Std.U8) (k : Std.U32)
  :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U32) (alloc.vec.Vec
    Std.U8))
  := do
  if k < count
  then
    let i ← 8#u32 * k
    let i1 ← word >>> i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let k1 ← k + 1#u32
    ok (cont (out1, k1))
  else ok (done out)

/-- [moulin_majority_full::wire::put]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.put_loop
  (out : alloc.vec.Vec Std.U8) (word : Std.U64) (count : Std.U32) (k : Std.U32)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (out1, k1) => wire.put_loop.body word count out1 k1)
    (out, k)

/-- [moulin_majority_full::wire::put]:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority_full.wire.put
  (out : alloc.vec.Vec Std.U8) (word : Std.U64) (count : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  wire.put_loop out word count 0#u32

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Writer}::end]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Writer.end
  (self : wire.Writer) (out : alloc.vec.Vec Std.U8) (count : Std.Usize)
  (vector : wire.Vector) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U64 self.pending)
  let i1 ← core.num.U32.div_ceil self.held 8#u32
  let out1 ← wire.put out i i1
  let i2 ← core.hint.black_box self.over
  massert (i2 = 0#u128)
  let bits ← lift (UScalar.cast .Usize vector.bits)
  let i3 ← count * bits
  let i4 ← vector.count * bits
  massert (i3 = i4)
  ok out1

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Writer}::push]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Writer.push
  (self : wire.Writer) (out : alloc.vec.Vec Std.U8) (value : Std.U64)
  (bits : Std.U32) :
  Result (wire.Writer × (alloc.vec.Vec Std.U8))
  := do
  let i ← lift (UScalar.cast .U128 value)
  let i1 ← i >>> bits
  let i2 ← lift (self.over ||| i1)
  let i3 ← lift (UScalar.cast .U128 value)
  let i4 ← i3 <<< self.held
  let i5 ← lift (self.pending ||| i4)
  let i6 ← self.held + bits
  if i6 >= 64#u32
  then
    let i7 ← lift (UScalar.cast .U64 i5)
    let out1 ← wire.put out i7 8#u32
    let i8 ← i5 >>> 64#i32
    let i9 ← i6 - 64#u32
    ok ({ pending := i8, held := i9, «over» := i2 }, out1)
  else ok ({ pending := i5, held := i6, «over» := i2 }, out)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Writer}::new]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Writer.new : Result wire.Writer := do
  ok { pending := 0#u128, held := 0#u32, «over» := 0#u128 }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::len]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.len (self : wire.Vector) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize self.bits)
  let i1 ← self.count * i
  core.num.Usize.div_ceil i1 8#usize

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::write_values]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.Vector.write_values_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (self : wire.Vector)
  (values : Slice F) (out : alloc.vec.Vec Std.U8) (writer : wire.Writer)
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × wire.Writer × Std.Usize)
    (wire.Vector × (alloc.vec.Vec Std.U8) × wire.Writer))
  := do
  let i1 := Slice.len values
  if i < i1
  then
    let t ← Slice.index_usize values i
    let i2 ← fieldScalarInst.value t
    let (writer1, out1) ← wire.Writer.push writer out i2 self.bits
    let i3 ← i + 1#usize
    ok (cont (out1, writer1, i3))
  else ok (done (self, out, writer))

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::write_values]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.Vector.write_values_loop
  {F : Type} (fieldScalarInst : field.Scalar F) (self : wire.Vector)
  (out : alloc.vec.Vec Std.U8) (values : Slice F) (writer : wire.Writer)
  (i : Std.Usize) :
  Result (wire.Vector × (alloc.vec.Vec Std.U8) × wire.Writer)
  := do
  loop
    (fun (out1, writer1, i1) => wire.Vector.write_values_loop.body
      fieldScalarInst self values out1 writer1 i1)
    (out, writer, i)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::write_values]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.write_values
  {F : Type} (fieldScalarInst : field.Scalar F) (self : wire.Vector)
  (out : alloc.vec.Vec Std.U8) (values : Slice F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let writer ← wire.Writer.new
  let i ← wire.Vector.len self
  let out1 ← alloc.vec.Vec.reserve Global out i
  let (self1, out2, writer1) ←
    wire.Vector.write_values_loop fieldScalarInst self out1 values writer
      0#usize
  let i1 := Slice.len values
  wire.Writer.end writer1 out2 i1 self1

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::of]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.of
  {F : Type} (fieldScalarInst : field.Scalar F) (count : Std.Usize) :
  Result wire.Vector
  := do
  let i ← fieldScalarInst.BITS
  let i1 ← fieldScalarInst.MODULUS
  ok { count, bits := i, modulus := i1 }

/-- [moulin_majority_full::wire::write_values]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.write_values
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let v ← wire.Vector.of fieldScalarInst i
  wire.Vector.write_values fieldScalarInst v (alloc.vec.Vec.new Std.U8) values

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::between]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.between
  (self : wire.Field) («from» : quorum.Side) («to» : quorum.Side) :
  Result wire.Field
  := do
  ok { self with «from», «to» }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::from]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.impl.from
  (self : wire.Field) («from» : quorum.Side) : Result wire.Field := do
  ok { self with «from» }

/-- [moulin_majority_full::wire::{impl core::clone::Clone for moulin_majority_full::wire::Vector}::clone]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.Insts.CoreCloneClone.clone
  (self : wire.Vector) : Result wire.Vector := do
  ok self

/-- Trait implementation: [moulin_majority_full::wire::{impl core::clone::Clone for moulin_majority_full::wire::Vector}]
    Source: 'moulin/majority-full/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority_full.wire.Vector.Insts.CoreCloneClone : core.clone.Clone wire.Vector := {
  clone := wire.Vector.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::packed::routes::{impl core::default::Default for moulin_majority_full::packed::routes::Packing}::default]:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
def _root_.moulin_majority_full.packed.routes.Packing.Insts.CoreDefaultDefault.default
  : Result packed.routes.Packing := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec wire.Vector)
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec wire.Vector)
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default wire.Vector
  let o ←
    core.option.Option.Insts.CoreDefaultDefault.default (alloc.sync.Arc
      packed.deal.PackedDeals)
  let v3 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default packed.reveal.Reveal
  let o1 ←
    core.option.Option.Insts.CoreDefaultDefault.default (alloc.sync.Arc
      packed.given.Gives)
  ok
    {
      sent := v,
      «private» := v1,
      common := v2,
      k := (core.default.DefaultUsize.default),
      deals := o,
      reveals := v3,
      gives := o1
    }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::of]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.of
  (route : wire.Route) (entry : alloc.vec.Vec wire.Vector) :
  Result wire.Field
  := do
  let (kind, «name») ←
    match route with
    | wire.Route.Listed => ok (0#u32, wire.Name.Dealt)
    | wire.Route.Summed => ok (1#u32, wire.Name.Dealt)
    | wire.Route.Echo name1 => ok (2#u32, name1)
    | wire.Route.Direct => ok (3#u32, wire.Name.Dealt)
    | wire.Route.Dealt => ok (4#u32, wire.Name.Dealt)
    | wire.Route.Told => ok (5#u32, wire.Name.Dealt)
    | wire.Route.Kept => ok (6#u32, wire.Name.Dealt)
    | wire.Route.Added => ok (7#u32, wire.Name.Dealt)
    | wire.Route.Spread name1 => ok (8#u32, name1)
    | wire.Route.Pack => ok (9#u32, wire.Name.Dealt)
    | wire.Route.Give => ok (10#u32, wire.Name.Dealt)
  let «from» ←
    match route with
    | wire.Route.Listed => ok quorum.Side.Old
    | wire.Route.Summed => ok quorum.Side.Old
    | wire.Route.Echo _ => ok quorum.Side.Old
    | wire.Route.Direct => ok quorum.Side.Old
    | wire.Route.Dealt => ok quorum.Side.Old
    | wire.Route.Told => ok quorum.Side.Old
    | wire.Route.Kept => ok quorum.Side.Old
    | wire.Route.Added => ok quorum.Side.Coordinator
    | wire.Route.Spread _ => ok quorum.Side.Old
    | wire.Route.Pack => ok quorum.Side.Old
    | wire.Route.Give => ok quorum.Side.Old
  let «to» ←
    match route with
    | wire.Route.Listed => ok quorum.Side.Old
    | wire.Route.Summed => ok quorum.Side.Old
    | wire.Route.Echo _ => ok quorum.Side.Old
    | wire.Route.Direct => ok quorum.Side.Old
    | wire.Route.Dealt => ok quorum.Side.Old
    | wire.Route.Told => ok quorum.Side.Coordinator
    | wire.Route.Kept => ok quorum.Side.Coordinator
    | wire.Route.Added => ok quorum.Side.Old
    | wire.Route.Spread _ => ok quorum.Side.Old
    | wire.Route.Pack => ok quorum.Side.Old
    | wire.Route.Give => ok quorum.Side.Old
  let p ← packed.routes.Packing.Insts.CoreDefaultDefault.default
  let packing ← alloc.sync.Arc.new p
  let v ← alloc.vec.CloneVec.clone wire.Vector.Insts.CoreCloneClone entry
  ok
    {
      kind,
      «name»,
      _fill := 0#u8,
      entry,
      other_entry := v,
      «from»,
      «to»,
      packing,
      named := (alloc.vec.Vec.new Std.U8)
    }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::integers]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.integers
  (count : Std.Usize) (bits : Std.U32) : Result wire.Vector := do
  ok { count, bits, modulus := 0#u64 }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::bytes]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.bytes (count : Std.Usize) : Result wire.Vector := do
  wire.Vector.integers count 8#u32

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::values_q]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.values_q (count : Std.Usize) : Result wire.Vector := do
  let i ← field.Fq.Insts.Moulin_majority_fullFieldScalar.MODULUS
  ok
    {
      count,
      bits := field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS,
      modulus := i
    }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::values]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.values (count : Std.Usize) : Result wire.Vector := do
  let i ← field.Fp.Insts.Moulin_majority_fullFieldScalar.MODULUS
  ok
    {
      count,
      bits := field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS,
      modulus := i
    }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::route]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.route (self : wire.Field) : Result wire.Route := do
  match self.kind with
  | 0#uscalar => ok wire.Route.Listed
  | 1#uscalar => ok wire.Route.Summed
  | 2#uscalar => ok (wire.Route.Echo self.name)
  | 3#uscalar => ok wire.Route.Direct
  | 4#uscalar => ok wire.Route.Dealt
  | 5#uscalar => ok wire.Route.Told
  | 6#uscalar => ok wire.Route.Kept
  | 7#uscalar => ok wire.Route.Added
  | 8#uscalar => ok (wire.Route.Spread self.name)
  | 9#uscalar => ok wire.Route.Pack
  | _ => ok wire.Route.Give

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::entry_of]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.entry_of
  (self : wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize) :
  Result (Slice wire.Vector)
  := do
  let (k, b) ←
    match quorum1.kind with
    | task.Kind.KeyGeneration => ok (task.Kind.KeyGeneration, false)
    | task.Kind.Batch => ok (task.Kind.Batch, false)
    | task.Kind.Resharing => ok (task.Kind.Resharing, false)
    | task.Kind.Packed => ok (task.Kind.Packed, true)
  let keeps : Bool ←
    if b
    then
      do
      let r ← wire.Field.route self
      match r with
      | wire.Route.Listed => ok false
      | wire.Route.Summed => ok false
      | wire.Route.Echo _ => ok true
      | wire.Route.Direct => ok false
      | wire.Route.Dealt => ok false
      | wire.Route.Told => ok false
      | wire.Route.Kept => ok false
      | wire.Route.Added => ok false
      | wire.Route.Spread _ => ok false
      | wire.Route.Pack => ok false
      | wire.Route.Give => ok false
    else ok false
  let adds ←
    if keeps
    then quorum.Quorum.is_signer { quorum1 with kind := k } place
    else quorum.Quorum.is_dealer { quorum1 with kind := k } place
  if adds
  then ok (alloc.vec.Vec.deref self.entry)
  else ok (alloc.vec.Vec.deref self.other_entry)

/-- [moulin_majority_full::wire::len]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.len_loop.body
  (vectors : Slice wire.Vector) (len : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i1 := Slice.len vectors
  if i < i1
  then
    let v ← Slice.index_usize vectors i
    let i2 ← wire.Vector.len v
    let len1 ← len + i2
    let i3 ← i + 1#usize
    ok (cont (len1, i3))
  else ok (done len)

/-- [moulin_majority_full::wire::len]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.len_loop
  (vectors : Slice wire.Vector) (len : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (len1, i1) => wire.len_loop.body vectors len1 i1)
    (len, i)

/-- [moulin_majority_full::wire::len]:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority_full.wire.len (vectors : Slice wire.Vector) : Result Std.Usize := do
  wire.len_loop vectors 0#usize 0#usize

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::common_in]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.Field.common_in_loop0.body
  (i : Std.U32) (n : wire.Name) (i1 : Std.U8) (v : alloc.vec.Vec wire.Vector)
  (v1 : alloc.vec.Vec wire.Vector) (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (i2 : Std.Usize) (form : alloc.vec.Vec wire.Vector)
  (place : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec wire.Vector) × Std.Usize) (alloc.vec.Vec
    wire.Vector))
  := do
  if place < i2
  then
    let s2 ←
      wire.Field.entry_of
        {
          kind := i,
          «name» := n,
          _fill := i1,
          entry := v,
          other_entry := v1,
          «from» := s,
          «to» := s1,
          packing := a,
          named := v2
        } quorum1 place
    let form1 ←
      alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone form s2
    let place1 ← place + 1#usize
    ok (cont (form1, place1))
  else ok (done form)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::common_in]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.Field.common_in_loop0
  (i : Std.U32) (n : wire.Name) (i1 : Std.U8) (v : alloc.vec.Vec wire.Vector)
  (v1 : alloc.vec.Vec wire.Vector) (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (i2 : Std.Usize) (form : alloc.vec.Vec wire.Vector)
  (place : Std.Usize) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  loop
    (fun (form1, place1) => wire.Field.common_in_loop0.body i n i1 v v1 s s1 a
      v2 quorum1 i2 form1 place1)
    (form, place)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::common_in]: loop body 1:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.Field.common_in_loop1.body
  (i : Std.U32) (n : wire.Name) (i1 : Std.U8) (v : alloc.vec.Vec wire.Vector)
  (v1 : alloc.vec.Vec wire.Vector) (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (i2 : Std.Usize) (form : alloc.vec.Vec wire.Vector)
  (place : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec wire.Vector) × Std.Usize) (alloc.vec.Vec
    wire.Vector))
  := do
  if place < i2
  then
    let s2 ←
      wire.Field.entry_of
        {
          kind := i,
          «name» := n,
          _fill := i1,
          entry := v,
          other_entry := v1,
          «from» := s,
          «to» := s1,
          packing := a,
          named := v2
        } quorum1 place
    let form1 ←
      alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone form s2
    let place1 ← place + 1#usize
    ok (cont (form1, place1))
  else ok (done form)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::common_in]: loop 1:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.Field.common_in_loop1
  (i : Std.U32) (n : wire.Name) (i1 : Std.U8) (v : alloc.vec.Vec wire.Vector)
  (v1 : alloc.vec.Vec wire.Vector) (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (i2 : Std.Usize) (form : alloc.vec.Vec wire.Vector)
  (place : Std.Usize) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  loop
    (fun (form1, place1) => wire.Field.common_in_loop1.body i n i1 v v1 s s1 a
      v2 quorum1 i2 form1 place1)
    (form, place)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::common_in]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.common_in
  (self : wire.Field) (quorum1 : quorum.Quorum) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  let r ← wire.Field.route self
  match r with
  | wire.Route.Listed =>
    let senders ← quorum.Quorum.places quorum1 self.from
    wire.Field.common_in_loop0 self.kind self.name self._fill self.entry
      self.other_entry self.from self.to self.packing self.named quorum1
      senders.end (alloc.vec.Vec.new wire.Vector) senders.start
  | wire.Route.Summed =>
    alloc.vec.CloneVec.clone wire.Vector.Insts.CoreCloneClone self.entry
  | wire.Route.Echo _ =>
    let senders ← quorum.Quorum.places quorum1 self.from
    wire.Field.common_in_loop1 self.kind self.name self._fill self.entry
      self.other_entry self.from self.to self.packing self.named quorum1
      senders.end (alloc.vec.Vec.new wire.Vector) senders.start
  | wire.Route.Direct => ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Dealt => ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Told => ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Kept => ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Added =>
    alloc.vec.CloneVec.clone wire.Vector.Insts.CoreCloneClone self.entry
  | wire.Route.Spread _ => ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Pack => ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Give =>
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.packing
    alloc.vec.CloneVec.clone wire.Vector.Insts.CoreCloneClone p.common

/-- [moulin_majority_full::wire::word]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.word_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize) (word : Std.U64) (k : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  if k < 8#usize
  then
    let i ← «at» + k
    let i1 := Slice.len bytes
    let word1 ←
      if i < i1
      then
        do
        let i2 ← «at» + k
        let i3 ← Slice.index_usize bytes i2
        let i4 ← lift (UScalar.cast .U64 i3)
        let i5 ← 8#usize * k
        let i6 ← i4 <<< i5
        ok (word ||| i6)
      else ok word
    let k1 ← k + 1#usize
    ok (cont (word1, k1))
  else ok (done word)

/-- [moulin_majority_full::wire::word]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.word_loop
  (bytes : Slice Std.U8) («at» : Std.Usize) (word : Std.U64) (k : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (word1, k1) => wire.word_loop.body bytes «at» word1 k1)
    (word, k)

/-- [moulin_majority_full::wire::word]:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority_full.wire.word (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  wire.word_loop bytes «at» 0#u64 0#usize

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Reader}::take]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Reader.take
  (self : wire.Reader) (bytes : Slice Std.U8) (bits : Std.U32) :
  Result (Std.U64 × wire.Reader)
  := do
  let i ← self.start / 8#usize
  let i1 := Slice.len bytes
  massert (i <= i1)
  let i2 ← lift (UScalar.cast .Usize bits)
  let i3 ← self.start + i2
  let (i4, i5, i6) ←
    if self.held < bits
    then
      do
      let i7 ← wire.word bytes self.at
      let i8 ← lift (UScalar.cast .U128 i7)
      let i9 ← i8 <<< self.held
      let i10 ← lift (self.pending ||| i9)
      let i11 ← self.held + 64#u32
      let i12 ← self.at + 8#usize
      ok (i10, i11, i12)
    else ok (self.pending, self.held, self.at)
  let i7 ← 1#u128 <<< bits
  let i8 ← i7 - 1#u128
  let i9 ← lift (i4 &&& i8)
  let value ← lift (UScalar.cast .U64 i9)
  let i10 ← i4 >>> bits
  let i11 ← i5 - bits
  ok (value, { pending := i10, held := i11, «at» := i6, start := i3 })

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Reader}::new]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Reader.new : Result wire.Reader := do
  ok { pending := 0#u128, held := 0#u32, «at» := 0#usize, start := 0#usize }

/-- [moulin_majority_full::wire::read_into]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.read_into_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (bytes : Slice Std.U8)
  (count : Std.Usize) (values : alloc.vec.Vec F) (reader : wire.Reader)
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec F) × wire.Reader × Std.Usize)
    (alloc.vec.Vec F))
  := do
  if i < count
  then
    let i1 ← fieldScalarInst.BITS
    let (i2, reader1) ← wire.Reader.take reader bytes i1
    let t ← fieldScalarInst.reduce i2
    let values1 ← alloc.vec.Vec.push values t
    let i3 ← i + 1#usize
    ok (cont (values1, reader1, i3))
  else ok (done values)

/-- [moulin_majority_full::wire::read_into]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.read_into_loop
  {F : Type} (fieldScalarInst : field.Scalar F) (bytes : Slice Std.U8)
  (values : alloc.vec.Vec F) (count : Std.Usize) (reader : wire.Reader)
  (i : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (values1, reader1, i1) => wire.read_into_loop.body fieldScalarInst
      bytes count values1 reader1 i1)
    (values, reader, i)

/-- [moulin_majority_full::wire::read_into]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.read_into
  {F : Type} (fieldScalarInst : field.Scalar F) (bytes : Slice Std.U8)
  (values : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len bytes
  let i1 ← 8#usize * i
  let i2 ← fieldScalarInst.BITS
  let i3 ← lift (UScalar.cast .Usize i2)
  let count ← i1 / i3
  let reader ← wire.Reader.new
  let values1 ← alloc.vec.Vec.reserve Global values count
  wire.read_into_loop fieldScalarInst bytes values1 count reader 0#usize

/-- [moulin_majority_full::wire::wider]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.wider
  (group : quorum.Side) (side : quorum.Side) : Result quorum.Side := do
  match group with
  | quorum.Side.Coordinator =>
    match side with
    | quorum.Side.Coordinator => ok quorum.Side.Coordinator
    | quorum.Side.Rounders => ok quorum.Side.Rounders
    | quorum.Side.Dealers => ok quorum.Side.Dealers
    | quorum.Side.Signers => ok quorum.Side.Signers
    | quorum.Side.Old => ok quorum.Side.Old
    | quorum.Side.New => ok quorum.Side.All
    | quorum.Side.All => ok quorum.Side.All
  | quorum.Side.Rounders =>
    match side with
    | quorum.Side.Coordinator => ok quorum.Side.Rounders
    | quorum.Side.Rounders => ok quorum.Side.Rounders
    | quorum.Side.Dealers => ok quorum.Side.Dealers
    | quorum.Side.Signers => ok quorum.Side.Signers
    | quorum.Side.Old => ok quorum.Side.Old
    | quorum.Side.New => ok quorum.Side.All
    | quorum.Side.All => ok quorum.Side.All
  | quorum.Side.Dealers =>
    match side with
    | quorum.Side.Coordinator => ok quorum.Side.Dealers
    | quorum.Side.Rounders => ok quorum.Side.Dealers
    | quorum.Side.Dealers => ok quorum.Side.Dealers
    | quorum.Side.Signers => ok quorum.Side.Signers
    | quorum.Side.Old => ok quorum.Side.Old
    | quorum.Side.New => ok quorum.Side.All
    | quorum.Side.All => ok quorum.Side.All
  | quorum.Side.Signers =>
    match side with
    | quorum.Side.Coordinator => ok quorum.Side.Signers
    | quorum.Side.Rounders => ok quorum.Side.Signers
    | quorum.Side.Dealers => ok quorum.Side.Signers
    | quorum.Side.Signers => ok quorum.Side.Signers
    | quorum.Side.Old => ok quorum.Side.Old
    | quorum.Side.New => ok quorum.Side.All
    | quorum.Side.All => ok quorum.Side.All
  | quorum.Side.Old =>
    match side with
    | quorum.Side.Coordinator => ok quorum.Side.Old
    | quorum.Side.Rounders => ok quorum.Side.Old
    | quorum.Side.Dealers => ok quorum.Side.Old
    | quorum.Side.Signers => ok quorum.Side.Old
    | quorum.Side.Old => ok quorum.Side.Old
    | quorum.Side.New => ok quorum.Side.All
    | quorum.Side.All => ok quorum.Side.All
  | quorum.Side.New =>
    match side with
    | quorum.Side.Coordinator => ok quorum.Side.All
    | quorum.Side.Rounders => ok quorum.Side.All
    | quorum.Side.Dealers => ok quorum.Side.All
    | quorum.Side.Signers => ok quorum.Side.All
    | quorum.Side.Old => ok quorum.Side.All
    | quorum.Side.New => ok quorum.Side.New
    | quorum.Side.All => ok quorum.Side.All
  | quorum.Side.All => ok quorum.Side.All

/-- [moulin_majority_full::wire::senders]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.senders_loop.body
  (fields : Slice wire.Field) (group : quorum.Side) (first : Bool)
  (i : Std.Usize) :
  Result (ControlFlow (quorum.Side × Bool × Std.Usize) quorum.Side)
  := do
  let i1 := Slice.len fields
  if i < i1
  then
    let f ← Slice.index_usize fields i
    let (side, b) ←
      match f.from with
      | quorum.Side.Coordinator => ok (quorum.Side.Coordinator, true)
      | quorum.Side.Rounders => ok (quorum.Side.Rounders, false)
      | quorum.Side.Dealers => ok (quorum.Side.Dealers, false)
      | quorum.Side.Signers => ok (quorum.Side.Signers, false)
      | quorum.Side.Old => ok (quorum.Side.Old, false)
      | quorum.Side.New => ok (quorum.Side.New, false)
      | quorum.Side.All => ok (quorum.Side.All, false)
    let (group1, first1) ←
      if b
      then ok (group, first)
      else
        do
        let s ← if first
                then ok side
                else wire.wider group side
        ok (s, false)
    let i2 ← i + 1#usize
    ok (cont (group1, first1, i2))
  else ok (done group)

/-- [moulin_majority_full::wire::senders]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.senders_loop
  (fields : Slice wire.Field) (group : quorum.Side) (first : Bool)
  (i : Std.Usize) :
  Result quorum.Side
  := do
  loop
    (fun (group1, first1, i1) => wire.senders_loop.body fields group1 first1
      i1)
    (group, first, i)

/-- [moulin_majority_full::wire::senders]:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority_full.wire.senders (fields : Slice wire.Field) : Result quorum.Side := do
  wire.senders_loop fields quorum.Side.Old true 0#usize

/-- [moulin_majority_full::wire::common_form]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.common_form_loop.body
  (fields : Slice wire.Field) (quorum1 : quorum.Quorum)
  (form : alloc.vec.Vec wire.Vector) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec wire.Vector) × Std.Usize) (alloc.vec.Vec
    wire.Vector))
  := do
  let i1 := Slice.len fields
  if i < i1
  then
    let f ← Slice.index_usize fields i
    let v ← wire.Field.common_in f quorum1
    let s := alloc.vec.Vec.deref v
    let form1 ←
      alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone form s
    let i2 ← i + 1#usize
    ok (cont (form1, i2))
  else ok (done form)

/-- [moulin_majority_full::wire::common_form]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.common_form_loop
  (fields : Slice wire.Field) (quorum1 : quorum.Quorum)
  (form : alloc.vec.Vec wire.Vector) (i : Std.Usize) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  loop
    (fun (form1, i1) => wire.common_form_loop.body fields quorum1 form1 i1)
    (form, i)

/-- [moulin_majority_full::wire::common_form]:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority_full.wire.common_form
  (fields : Slice wire.Field) (quorum1 : quorum.Quorum) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  wire.common_form_loop fields quorum1 (alloc.vec.Vec.new wire.Vector) 0#usize

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::symbols]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.symbols
  (self : wire.Field) (quorum1 : quorum.Quorum) : Result wire.Vector := do
  let vector ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      self.entry 0#usize
  let i ← shamir.groups vector.count quorum1.f
  ok { vector with count := i }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::deals]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.deals
  (self : wire.Field) (quorum1 : quorum.Quorum) (i : Std.Usize) (j : Std.Usize)
  :
  Result Bool
  := do
  quorum.Quorum.deals quorum1 self.to i j

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::dealt_from]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.Field.dealt_from_loop.body
  (i : Std.U32) (n : wire.Name) (i1 : Std.U8) (v : alloc.vec.Vec wire.Vector)
  (v1 : alloc.vec.Vec wire.Vector) (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (place : Std.Usize) (i2 : Std.Usize)
  (count : Std.Usize) (other : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if other < i2
  then
    let b ←
      wire.Field.deals
        {
          kind := i,
          «name» := n,
          _fill := i1,
          entry := v,
          other_entry := v1,
          «from» := s,
          «to» := s1,
          packing := a,
          named := v2
        } quorum1 other place
    let count1 ← if b
                 then count + 1#usize
                 else ok count
    let other1 ← other + 1#usize
    ok (cont (count1, other1))
  else ok (done count)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::dealt_from]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.Field.dealt_from_loop
  (i : Std.U32) (n : wire.Name) (i1 : Std.U8) (v : alloc.vec.Vec wire.Vector)
  (v1 : alloc.vec.Vec wire.Vector) (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (place : Std.Usize) (i2 : Std.Usize)
  (count : Std.Usize) (other : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (count1, other1) => wire.Field.dealt_from_loop.body i n i1 v v1 s s1 a
      v2 quorum1 place i2 count1 other1)
    (count, other)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::dealt_from]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.dealt_from
  (self : wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize) :
  Result Std.Usize
  := do
  let places ← quorum.Quorum.places quorum1 self.from
  wire.Field.dealt_from_loop self.kind self.name self._fill self.entry
    self.other_entry self.from self.to self.packing self.named quorum1 place
    places.end 0#usize places.start

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::takers]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.takers
  (self : wire.Field) (quorum1 : quorum.Quorum) :
  Result (core.ops.range.Range Std.Usize)
  := do
  let r ← wire.Field.route self
  match r with
  | wire.Route.Listed => quorum.Quorum.targeted quorum1 self.to
  | wire.Route.Summed => quorum.Quorum.targeted quorum1 self.to
  | wire.Route.Echo _ => quorum.Quorum.targeted quorum1 self.to
  | wire.Route.Direct => quorum.Quorum.targeted quorum1 self.to
  | wire.Route.Dealt => quorum.Quorum.places quorum1 self.to
  | wire.Route.Told => quorum.Quorum.targeted quorum1 self.to
  | wire.Route.Kept => quorum.Quorum.targeted quorum1 self.to
  | wire.Route.Added => quorum.Quorum.targeted quorum1 self.to
  | wire.Route.Spread _ => quorum.Quorum.targeted quorum1 self.to
  | wire.Route.Pack => quorum.Quorum.targeted quorum1 self.to
  | wire.Route.Give => quorum.Quorum.targeted quorum1 self.to

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::takes]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.takes
  (self : wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize) :
  Result Bool
  := do
  let takers ← wire.Field.takers self quorum1
  if takers.start <= place
  then ok (place < takers.end)
  else ok false

/-- [moulin_majority_full::wire::repeated]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.repeated_loop.body
  (entry : Slice wire.Vector) (times : Std.Usize)
  (form : alloc.vec.Vec wire.Vector) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec wire.Vector) × Std.Usize) (alloc.vec.Vec
    wire.Vector))
  := do
  if i < times
  then
    let form1 ←
      alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone form
        entry
    let i1 ← i + 1#usize
    ok (cont (form1, i1))
  else ok (done form)

/-- [moulin_majority_full::wire::repeated]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.repeated_loop
  (entry : Slice wire.Vector) (times : Std.Usize)
  (form : alloc.vec.Vec wire.Vector) (i : Std.Usize) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  loop
    (fun (form1, i1) => wire.repeated_loop.body entry times form1 i1)
    (form, i)

/-- [moulin_majority_full::wire::repeated]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.repeated
  (entry : Slice wire.Vector) (times : Std.Usize) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  let i := Slice.len entry
  let i1 ← i * times
  let form := alloc.vec.Vec.with_capacity wire.Vector i1
  wire.repeated_loop entry times form 0#usize

/-- [moulin_majority_full::wire::TAG]
    Source: 'moulin/majority-full/src/wire.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.wire.TAG : Std.Usize := 32#usize

/-- [moulin_majority_full::packed::routes::at]:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
def _root_.moulin_majority_full.packed.routes.at
  (forms : Slice (alloc.vec.Vec wire.Vector)) (place : Std.Usize) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  let i := Slice.len forms
  if place < i
  then
    let v ← Slice.index_usize forms place
    alloc.vec.CloneVec.clone wire.Vector.Insts.CoreCloneClone v
  else ok (alloc.vec.Vec.new wire.Vector)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::private_in]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.private_in
  (self : wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  let r ← wire.Field.route self
  match r with
  | wire.Route.Listed =>
    let b ← wire.Field.takes self quorum1 place
    if b
    then
      let senders ← quorum.Quorum.others quorum1 self.from place
      let r1 ← wire.Field.route self
      match r1 with
      | wire.Route.Listed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Summed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Echo _ =>
        let v ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        wire.repeated s senders
      | wire.Route.Direct =>
        let s := alloc.vec.Vec.deref self.entry
        wire.repeated s senders
      | wire.Route.Dealt =>
        let s := alloc.vec.Vec.deref self.entry
        let i ← wire.Field.dealt_from self quorum1 place
        wire.repeated s i
      | wire.Route.Told => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Kept => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Added => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Spread _ =>
        let v ← wire.Field.symbols self quorum1
        let v1 ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
        wire.repeated s senders
      | wire.Route.Pack => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Give => ok (alloc.vec.Vec.new wire.Vector)
    else ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Summed =>
    let b ← wire.Field.takes self quorum1 place
    if b
    then
      let senders ← quorum.Quorum.others quorum1 self.from place
      let r1 ← wire.Field.route self
      match r1 with
      | wire.Route.Listed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Summed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Echo _ =>
        let v ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        wire.repeated s senders
      | wire.Route.Direct =>
        let s := alloc.vec.Vec.deref self.entry
        wire.repeated s senders
      | wire.Route.Dealt =>
        let s := alloc.vec.Vec.deref self.entry
        let i ← wire.Field.dealt_from self quorum1 place
        wire.repeated s i
      | wire.Route.Told => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Kept => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Added => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Spread _ =>
        let v ← wire.Field.symbols self quorum1
        let v1 ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
        wire.repeated s senders
      | wire.Route.Pack => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Give => ok (alloc.vec.Vec.new wire.Vector)
    else ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Echo _ =>
    let b ← wire.Field.takes self quorum1 place
    if b
    then
      let senders ← quorum.Quorum.others quorum1 self.from place
      let r1 ← wire.Field.route self
      match r1 with
      | wire.Route.Listed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Summed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Echo _ =>
        let v ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        wire.repeated s senders
      | wire.Route.Direct =>
        let s := alloc.vec.Vec.deref self.entry
        wire.repeated s senders
      | wire.Route.Dealt =>
        let s := alloc.vec.Vec.deref self.entry
        let i ← wire.Field.dealt_from self quorum1 place
        wire.repeated s i
      | wire.Route.Told => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Kept => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Added => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Spread _ =>
        let v ← wire.Field.symbols self quorum1
        let v1 ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
        wire.repeated s senders
      | wire.Route.Pack => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Give => ok (alloc.vec.Vec.new wire.Vector)
    else ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Direct =>
    let b ← wire.Field.takes self quorum1 place
    if b
    then
      let senders ← quorum.Quorum.others quorum1 self.from place
      let r1 ← wire.Field.route self
      match r1 with
      | wire.Route.Listed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Summed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Echo _ =>
        let v ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        wire.repeated s senders
      | wire.Route.Direct =>
        let s := alloc.vec.Vec.deref self.entry
        wire.repeated s senders
      | wire.Route.Dealt =>
        let s := alloc.vec.Vec.deref self.entry
        let i ← wire.Field.dealt_from self quorum1 place
        wire.repeated s i
      | wire.Route.Told => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Kept => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Added => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Spread _ =>
        let v ← wire.Field.symbols self quorum1
        let v1 ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
        wire.repeated s senders
      | wire.Route.Pack => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Give => ok (alloc.vec.Vec.new wire.Vector)
    else ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Dealt =>
    let b ← wire.Field.takes self quorum1 place
    if b
    then
      let senders ← quorum.Quorum.others quorum1 self.from place
      let r1 ← wire.Field.route self
      match r1 with
      | wire.Route.Listed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Summed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Echo _ =>
        let v ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        wire.repeated s senders
      | wire.Route.Direct =>
        let s := alloc.vec.Vec.deref self.entry
        wire.repeated s senders
      | wire.Route.Dealt =>
        let s := alloc.vec.Vec.deref self.entry
        let i ← wire.Field.dealt_from self quorum1 place
        wire.repeated s i
      | wire.Route.Told => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Kept => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Added => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Spread _ =>
        let v ← wire.Field.symbols self quorum1
        let v1 ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
        wire.repeated s senders
      | wire.Route.Pack => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Give => ok (alloc.vec.Vec.new wire.Vector)
    else ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Told =>
    let b ← wire.Field.takes self quorum1 place
    if b
    then
      let senders ← quorum.Quorum.others quorum1 self.from place
      let r1 ← wire.Field.route self
      match r1 with
      | wire.Route.Listed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Summed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Echo _ =>
        let v ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        wire.repeated s senders
      | wire.Route.Direct =>
        let s := alloc.vec.Vec.deref self.entry
        wire.repeated s senders
      | wire.Route.Dealt =>
        let s := alloc.vec.Vec.deref self.entry
        let i ← wire.Field.dealt_from self quorum1 place
        wire.repeated s i
      | wire.Route.Told => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Kept => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Added => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Spread _ =>
        let v ← wire.Field.symbols self quorum1
        let v1 ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
        wire.repeated s senders
      | wire.Route.Pack => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Give => ok (alloc.vec.Vec.new wire.Vector)
    else ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Kept =>
    let b ← wire.Field.takes self quorum1 place
    if b
    then
      let senders ← quorum.Quorum.others quorum1 self.from place
      let r1 ← wire.Field.route self
      match r1 with
      | wire.Route.Listed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Summed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Echo _ =>
        let v ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        wire.repeated s senders
      | wire.Route.Direct =>
        let s := alloc.vec.Vec.deref self.entry
        wire.repeated s senders
      | wire.Route.Dealt =>
        let s := alloc.vec.Vec.deref self.entry
        let i ← wire.Field.dealt_from self quorum1 place
        wire.repeated s i
      | wire.Route.Told => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Kept => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Added => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Spread _ =>
        let v ← wire.Field.symbols self quorum1
        let v1 ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
        wire.repeated s senders
      | wire.Route.Pack => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Give => ok (alloc.vec.Vec.new wire.Vector)
    else ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Added =>
    let b ← wire.Field.takes self quorum1 place
    if b
    then
      let senders ← quorum.Quorum.others quorum1 self.from place
      let r1 ← wire.Field.route self
      match r1 with
      | wire.Route.Listed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Summed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Echo _ =>
        let v ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        wire.repeated s senders
      | wire.Route.Direct =>
        let s := alloc.vec.Vec.deref self.entry
        wire.repeated s senders
      | wire.Route.Dealt =>
        let s := alloc.vec.Vec.deref self.entry
        let i ← wire.Field.dealt_from self quorum1 place
        wire.repeated s i
      | wire.Route.Told => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Kept => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Added => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Spread _ =>
        let v ← wire.Field.symbols self quorum1
        let v1 ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
        wire.repeated s senders
      | wire.Route.Pack => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Give => ok (alloc.vec.Vec.new wire.Vector)
    else ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Spread _ =>
    let b ← wire.Field.takes self quorum1 place
    if b
    then
      let senders ← quorum.Quorum.others quorum1 self.from place
      let r1 ← wire.Field.route self
      match r1 with
      | wire.Route.Listed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Summed => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Echo _ =>
        let v ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        wire.repeated s senders
      | wire.Route.Direct =>
        let s := alloc.vec.Vec.deref self.entry
        wire.repeated s senders
      | wire.Route.Dealt =>
        let s := alloc.vec.Vec.deref self.entry
        let i ← wire.Field.dealt_from self quorum1 place
        wire.repeated s i
      | wire.Route.Told => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Kept => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Added => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Spread _ =>
        let v ← wire.Field.symbols self quorum1
        let v1 ← wire.Vector.bytes wire.TAG
        let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
        wire.repeated s senders
      | wire.Route.Pack => ok (alloc.vec.Vec.new wire.Vector)
      | wire.Route.Give => ok (alloc.vec.Vec.new wire.Vector)
    else ok (alloc.vec.Vec.new wire.Vector)
  | wire.Route.Pack =>
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.packing
    let s := alloc.vec.Vec.deref p.private
    packed.routes.at s place
  | wire.Route.Give =>
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.packing
    let s := alloc.vec.Vec.deref p.private
    packed.routes.at s place

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::over]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.Vector.over_loop.body
  (i : Std.Usize) (i1 : Std.U32) (bytes : Slice Std.U8) (top : Std.U64)
  (reader : wire.Reader) («over» : Std.U64) (i2 : Std.Usize) :
  Result (ControlFlow (wire.Reader × Std.U64 × Std.Usize) Std.U64)
  := do
  if i2 < i
  then
    let (i3, reader1) ← wire.Reader.take reader bytes i1
    let i4 ← lift (core.num.U64.wrapping_sub top i3)
    let over1 ← lift («over» ||| i4)
    let i5 ← i2 + 1#usize
    ok (cont (reader1, over1, i5))
  else ok (done «over»)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::over]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.Vector.over_loop
  (i : Std.Usize) (i1 : Std.U32) (bytes : Slice Std.U8) (reader : wire.Reader)
  (top : Std.U64) («over» : Std.U64) (i2 : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (reader1, over1, i3) => wire.Vector.over_loop.body i i1 bytes top
      reader1 over1 i3)
    (reader, «over», i2)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::over]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.over
  (self : wire.Vector) (bytes : Slice Std.U8) : Result Std.U64 := do
  let reader ← wire.Reader.new
  let top ← self.modulus - 1#u64
  wire.Vector.over_loop self.count self.bits bytes reader top 0#u64 0#usize

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::holds]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.holds
  (self : wire.Vector) (bytes : Slice Std.U8) : Result Bool := do
  let i ← lift (UScalar.cast .Usize self.bits)
  let i1 ← self.count * i
  let used ← i1 % 8#usize
  let free : Bool ←
    if self.modulus = 0#u64
    then ok true
    else
      do
      let i2 ← lift (UScalar.cast .U128 self.modulus)
      let i3 ← 1#u128 <<< self.bits
      ok (i2 = i3)
  let closed : Bool ←
    if used = 0#usize
    then ok true
    else
      do
      let b ← core.slice.Slice.is_empty bytes
      if b
      then ok false
      else
        let i2 := Slice.len bytes
        let i3 ← i2 - 1#usize
        let i4 ← Slice.index_usize bytes i3
        let i5 ← i4 >>> used
        ok (i5 = 0#u8)
  if closed
  then
    if free
    then ok true
    else
      let i2 ← wire.Vector.over self bytes
      let i3 ← core.hint.black_box i2
      let i4 ← i3 >>> 63#i32
      ok (i4 = 0#u64)
  else ok false

/-- [moulin_majority_full::wire::fits]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.fits_loop.body
  (vectors : Slice wire.Vector) (bytes : Slice Std.U8) (fits : Bool)
  («at» : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize × Std.Usize) Bool)
  := do
  if fits
  then
    let i1 := Slice.len vectors
    if i < i1
    then
      let v ← Slice.index_usize vectors i
      let i2 ← wire.Vector.len v
      let «end» ← «at» + i2
      let v1 ← Slice.index_usize vectors i
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := «at», «end» }
      let fits1 ← wire.Vector.holds v1 s
      let i3 ← i + 1#usize
      ok (cont (fits1, «end», i3))
    else ok (done true)
  else ok (done false)

/-- [moulin_majority_full::wire::fits]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.fits_loop
  (vectors : Slice wire.Vector) (bytes : Slice Std.U8) (fits : Bool)
  («at» : Std.Usize) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (fits1, at1, i1) => wire.fits_loop.body vectors bytes fits1 at1 i1)
    (fits, «at», i)

/-- [moulin_majority_full::wire::fits]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.fits
  (vectors : Slice wire.Vector) (bytes : Slice Std.U8) : Result Bool := do
  let i := Slice.len bytes
  let i1 ← wire.len vectors
  wire.fits_loop vectors bytes (i = i1) 0#usize 0#usize

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Name}::bytes]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Name.bytes (self : wire.Name) : Result (alloc.vec.Vec Std.U8) := do
  match self with
  | wire.Name.Dealt =>
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 100#u8, 101#u8, 97#u8, 108#u8, 116#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Gate =>
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 103#u8, 97#u8, 116#u8, 101#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Committed =>
    let s ←
      lift (Array.to_slice
        (Array.make 6#usize [ 108#u8, 111#u8, 99#u8, 107#u8, 101#u8, 100#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Omega =>
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 111#u8, 109#u8, 101#u8, 103#u8, 97#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Tz =>
    let s ← lift (Array.to_slice (Array.make 2#usize [ 84#u8, 122#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.T =>
    let s ← lift (Array.to_slice (Array.make 1#usize [ 84#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Stored =>
    let s ←
      lift (Array.to_slice
        (Array.make 6#usize [ 115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Load =>
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 108#u8, 111#u8, 97#u8, 100#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Loaded =>
    let s ←
      lift (Array.to_slice
        (Array.make 6#usize [ 108#u8, 111#u8, 97#u8, 100#u8, 101#u8, 100#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Coin =>
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Rows =>
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 114#u8, 111#u8, 119#u8, 115#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Signing =>
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 115#u8, 105#u8, 103#u8, 110#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.W =>
    let s ← lift (Array.to_slice (Array.make 1#usize [ 119#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.WListed =>
    let s ←
      lift (Array.to_slice
        (Array.make 8#usize [
          119#u8, 32#u8, 108#u8, 105#u8, 115#u8, 116#u8, 101#u8, 100#u8
          ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Gv =>
    let s ← lift (Array.to_slice (Array.make 2#usize [ 103#u8, 118#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Acc =>
    let s ← lift (Array.to_slice (Array.make 3#usize [ 97#u8, 99#u8, 99#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | wire.Name.Held =>
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 104#u8, 101#u8, 108#u8, 100#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::other_takers]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.other_takers
  (self : wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize) :
  Result Std.Usize
  := do
  let takers ← wire.Field.takers self quorum1
  let i ← takers.end - takers.start
  let b ← wire.Field.takes self quorum1 place
  let i1 ← lift (UScalar.cast_fromBool .Usize b)
  i - i1

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::sends]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.sends
  (self : wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize) :
  Result Bool
  := do
  quorum.Quorum.has quorum1 self.from place

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::tags_in]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.tags_in
  (self : wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize) :
  Result Std.Usize
  := do
  let r ← wire.Field.route self
  let b : Bool ←
    match r with
    | wire.Route.Listed => ok false
    | wire.Route.Summed => ok false
    | wire.Route.Echo _ => ok true
    | wire.Route.Direct => ok false
    | wire.Route.Dealt => ok false
    | wire.Route.Told => ok false
    | wire.Route.Kept => ok false
    | wire.Route.Added => ok false
    | wire.Route.Spread _ => ok true
    | wire.Route.Pack => ok false
    | wire.Route.Give => ok false
  let tagged ← if b
               then wire.Field.sends self quorum1 place
               else ok false
  if tagged
  then let i ← wire.Field.other_takers self quorum1 place
       wire.TAG * i
  else ok 0#usize

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::dealt_to]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.Field.dealt_to_loop.body
  (i : Std.U32) (n : wire.Name) (i1 : Std.U8) (v : alloc.vec.Vec wire.Vector)
  (v1 : alloc.vec.Vec wire.Vector) (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (place : Std.Usize) (i2 : Std.Usize)
  (count : Std.Usize) (other : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if other < i2
  then
    let b ←
      wire.Field.deals
        {
          kind := i,
          «name» := n,
          _fill := i1,
          entry := v,
          other_entry := v1,
          «from» := s,
          «to» := s1,
          packing := a,
          named := v2
        } quorum1 place other
    let count1 ← if b
                 then count + 1#usize
                 else ok count
    let other1 ← other + 1#usize
    ok (cont (count1, other1))
  else ok (done count)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::dealt_to]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.Field.dealt_to_loop
  (i : Std.U32) (n : wire.Name) (i1 : Std.U8) (v : alloc.vec.Vec wire.Vector)
  (v1 : alloc.vec.Vec wire.Vector) (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (place : Std.Usize) (i2 : Std.Usize)
  (count : Std.Usize) (other : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (count1, other1) => wire.Field.dealt_to_loop.body i n i1 v v1 s s1 a
      v2 quorum1 place i2 count1 other1)
    (count, other)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::dealt_to]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.dealt_to
  (self : wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize) :
  Result Std.Usize
  := do
  let places ← quorum.Quorum.places quorum1 self.to
  wire.Field.dealt_to_loop self.kind self.name self._fill self.entry
    self.other_entry self.from self.to self.packing self.named quorum1 place
    places.end 0#usize places.start

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::sent_in]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.sent_in
  (self : wire.Field) (quorum1 : quorum.Quorum) (place : Std.Usize) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  let b ← wire.Field.sends self quorum1 place
  if b
  then
    let entry ← wire.Field.entry_of self quorum1 place
    let r ← wire.Field.route self
    match r with
    | wire.Route.Listed =>
      alloc.slice.Slice.to_vec wire.Vector.Insts.CoreCloneClone entry
    | wire.Route.Summed =>
      alloc.slice.Slice.to_vec wire.Vector.Insts.CoreCloneClone entry
    | wire.Route.Echo _ =>
      let i := Slice.len entry
      let i1 ← i + 1#usize
      let form := alloc.vec.Vec.with_capacity wire.Vector i1
      let form1 ←
        alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone form
          entry
      let i2 ← wire.Field.tags_in self quorum1 place
      let v ← wire.Vector.bytes i2
      alloc.vec.Vec.push form1 v
    | wire.Route.Direct =>
      let i ← wire.Field.other_takers self quorum1 place
      wire.repeated entry i
    | wire.Route.Dealt =>
      let i ← wire.Field.dealt_to self quorum1 place
      wire.repeated entry i
    | wire.Route.Told =>
      alloc.slice.Slice.to_vec wire.Vector.Insts.CoreCloneClone entry
    | wire.Route.Kept =>
      alloc.slice.Slice.to_vec wire.Vector.Insts.CoreCloneClone entry
    | wire.Route.Added =>
      alloc.slice.Slice.to_vec wire.Vector.Insts.CoreCloneClone entry
    | wire.Route.Spread _ =>
      let i := Slice.len entry
      let i1 ← i + 1#usize
      let form := alloc.vec.Vec.with_capacity wire.Vector i1
      let form1 ←
        alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone form
          entry
      let i2 ← wire.Field.tags_in self quorum1 place
      let v ← wire.Vector.bytes i2
      alloc.vec.Vec.push form1 v
    | wire.Route.Pack =>
      let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.packing
      let s := alloc.vec.Vec.deref p.sent
      packed.routes.at s place
    | wire.Route.Give =>
      let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.packing
      let s := alloc.vec.Vec.deref p.sent
      packed.routes.at s place
  else ok (alloc.vec.Vec.new wire.Vector)

/-- [moulin_majority_full::wire::rows]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.rows_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (i : Std.Usize) (i1 : Std.U32)
  (i2 : Std.U64) (rows : secret.Secret (alloc.vec.Vec F))
  (out : secret.Secret (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((secret.Secret (alloc.vec.Vec Std.U8)) × Std.Usize)
    (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) rows
  let i3 := alloc.vec.Vec.len v
  if «at» < i3
  then
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) rows
    let i4 := alloc.vec.Vec.len v1
    let i5 ← i4 - «at»
    let «end» ←
      if i5 < i
      then
        do
        let v2 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            fieldScalarInst.zeroizeDefaultIsZeroesInst) rows
        ok (alloc.vec.Vec.len v2)
      else «at» + i
    let (v2, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) out
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) rows
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice F) v3
        { start := «at», «end» }
    let v4 ←
      wire.Vector.write_values fieldScalarInst
        { count := i, bits := i1, modulus := i2 } v2 s
    let out1 := deref_mut_back v4
    ok (cont (out1, «end»))
  else ok (done out)

/-- [moulin_majority_full::wire::rows]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.rows_loop
  {F : Type} (fieldScalarInst : field.Scalar F) (i : Std.Usize) (i1 : Std.U32)
  (i2 : Std.U64) (rows : secret.Secret (alloc.vec.Vec F))
  (out : secret.Secret (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (out1, at1) => wire.rows_loop.body fieldScalarInst i i1 i2 rows out1
      at1)
    (out, «at»)

/-- [moulin_majority_full::wire::rows]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.rows
  {F : Type} (fieldScalarInst : field.Scalar F) (quorum1 : quorum.Quorum)
  (form : wire.Vector) (vector : Slice Std.U8) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new F)
  let (v, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) values
  let v1 ← wire.read_into fieldScalarInst vector v
  let values1 := deref_mut_back v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) values1
  let s := alloc.vec.Vec.deref v2
  let s1 := alloc.vec.Vec.deref quorum1.old
  let rows ← shamir.symbols fieldScalarInst s s1 quorum1.f
  massert (form.count != 0#usize)
  let i := alloc.vec.Vec.len quorum1.old
  let i1 ← wire.Vector.len form
  let i2 ← i * i1
  let v3 := alloc.vec.Vec.with_capacity Std.U8 i2
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v3
  wire.rows_loop fieldScalarInst form.count form.bits form.modulus rows out
    0#usize

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::spread]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.spread
  (self : wire.Field) (quorum1 : quorum.Quorum) (vector : Slice Std.U8) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let form ← wire.Field.symbols self quorum1
  let i ← field.Fp.Insts.Moulin_majority_fullFieldScalar.MODULUS
  if form.modulus = i
  then
    wire.rows field.Fp.Insts.Moulin_majority_fullFieldScalar quorum1 form
      vector
  else
    wire.rows field.Fq.Insts.Moulin_majority_fullFieldScalar quorum1 form
      vector

/-- [moulin_majority_full::wire::read_values]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.read_values
  {F : Type} (fieldScalarInst : field.Scalar F) (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec F)
  := do
  wire.read_into fieldScalarInst bytes (alloc.vec.Vec.new F)

/-- [moulin_majority_full::wire::{impl core::clone::Clone for moulin_majority_full::wire::Name}::clone]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Name.Insts.CoreCloneClone.clone
  (self : wire.Name) : Result wire.Name := do
  ok self

/-- [moulin_majority_full::wire::{impl core::clone::Clone for moulin_majority_full::wire::Field}::clone]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.Insts.CoreCloneClone.clone
  (self : wire.Field) : Result wire.Field := do
  let i ← lift (core.clone.impls.CloneU32.clone self.kind)
  let n ← wire.Name.Insts.CoreCloneClone.clone self.name
  let i1 ← lift (core.clone.impls.CloneU8.clone self._fill)
  let v ← alloc.vec.CloneVec.clone wire.Vector.Insts.CoreCloneClone self.entry
  let v1 ←
    alloc.vec.CloneVec.clone wire.Vector.Insts.CoreCloneClone self.other_entry
  let s ← quorum.Side.Insts.CoreCloneClone.clone self.from
  let s1 ← quorum.Side.Insts.CoreCloneClone.clone self.to
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.packing
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.named
  ok
    {
      kind := i,
      «name» := n,
      _fill := i1,
      entry := v,
      other_entry := v1,
      «from» := s,
      «to» := s1,
      packing := a,
      named := v2
    }

/-- Trait implementation: [moulin_majority_full::wire::{impl core::clone::Clone for moulin_majority_full::wire::Field}]
    Source: 'moulin/majority-full/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority_full.wire.Field.Insts.CoreCloneClone : core.clone.Clone wire.Field := {
  clone := wire.Field.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::new]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.Field.new_loop.body
  {N : Std.Usize} (entry : Array wire.Vector N)
  (list : alloc.vec.Vec wire.Vector) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec wire.Vector) × Std.Usize) (alloc.vec.Vec
    wire.Vector))
  := do
  if i < N
  then
    let v ← Array.index_usize entry i
    let list1 ← alloc.vec.Vec.push list v
    let i1 ← i + 1#usize
    ok (cont (list1, i1))
  else ok (done list)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::new]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.Field.new_loop
  {N : Std.Usize} (entry : Array wire.Vector N)
  (list : alloc.vec.Vec wire.Vector) (i : Std.Usize) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  loop
    (fun (list1, i1) => wire.Field.new_loop.body entry list1 i1)
    (list, i)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::new]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.new
  {N : Std.Usize} (route : wire.Route) (entry : Array wire.Vector N) :
  Result wire.Field
  := do
  let list := alloc.vec.Vec.with_capacity wire.Vector N
  let list1 ← wire.Field.new_loop entry list 0#usize
  wire.Field.of route list1

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::values]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.values (count : Std.Usize) : Result wire.Field := do
  let v ← wire.Vector.values count
  wire.Field.new wire.Route.Summed (Array.make 1#usize [ v ])

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::revealed]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.revealed (count : Std.Usize) : Result wire.Field := do
  let f ← wire.Field.values count
  wire.Field.impl.from f quorum.Side.Dealers

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::with_other_entry]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.with_other_entry
  (self : wire.Field) (entry : alloc.vec.Vec wire.Vector) :
  Result wire.Field
  := do
  let r ← wire.Field.route self
  let listed : Bool ←
    match r with
    | wire.Route.Listed => ok true
    | wire.Route.Summed => ok false
    | wire.Route.Echo _ => ok true
    | wire.Route.Direct => ok false
    | wire.Route.Dealt => ok false
    | wire.Route.Told => ok true
    | wire.Route.Kept => ok false
    | wire.Route.Added => ok false
    | wire.Route.Spread _ => ok false
    | wire.Route.Pack => ok false
    | wire.Route.Give => ok false
  massert listed
  ok { self with other_entry := entry }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::give]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.give (packing : packed.routes.Packing) : Result wire.Field := do
  let a ← alloc.sync.Arc.new packing
  let f ← wire.Field.of wire.Route.Give (alloc.vec.Vec.new wire.Vector)
  ok { f with packing := a }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::pack]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.pack (packing : packed.routes.Packing) : Result wire.Field := do
  let a ← alloc.sync.Arc.new packing
  let f ← wire.Field.of wire.Route.Pack (alloc.vec.Vec.new wire.Vector)
  ok { f with packing := a }

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::write_words]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.Vector.write_words_loop.body
  (self : wire.Vector) (values : Slice Std.U64) (out : alloc.vec.Vec Std.U8)
  (writer : wire.Writer) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × wire.Writer × Std.Usize)
    (wire.Vector × (alloc.vec.Vec Std.U8) × wire.Writer))
  := do
  let i1 := Slice.len values
  if i < i1
  then
    let i2 ← Slice.index_usize values i
    let (writer1, out1) ← wire.Writer.push writer out i2 self.bits
    let i3 ← i + 1#usize
    ok (cont (out1, writer1, i3))
  else ok (done (self, out, writer))

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::write_words]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.Vector.write_words_loop
  (self : wire.Vector) (out : alloc.vec.Vec Std.U8) (values : Slice Std.U64)
  (writer : wire.Writer) (i : Std.Usize) :
  Result (wire.Vector × (alloc.vec.Vec Std.U8) × wire.Writer)
  := do
  loop
    (fun (out1, writer1, i1) => wire.Vector.write_words_loop.body self values
      out1 writer1 i1)
    (out, writer, i)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::write_words]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.write_words
  (self : wire.Vector) (out : alloc.vec.Vec Std.U8) (values : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let writer ← wire.Writer.new
  let i ← wire.Vector.len self
  let out1 ← alloc.vec.Vec.reserve Global out i
  let (self1, out2, writer1) ←
    wire.Vector.write_words_loop self out1 values writer 0#usize
  let i1 := Slice.len values
  wire.Writer.end writer1 out2 i1 self1

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::read_words]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.Vector.read_words_loop.body
  (i : Std.Usize) (i1 : Std.U32) (bytes : Slice Std.U8) (reader : wire.Reader)
  (values : alloc.vec.Vec Std.U64) (i2 : Std.Usize) :
  Result (ControlFlow (wire.Reader × (alloc.vec.Vec Std.U64) × Std.Usize)
    (alloc.vec.Vec Std.U64))
  := do
  if i2 < i
  then
    let (i3, reader1) ← wire.Reader.take reader bytes i1
    let values1 ← alloc.vec.Vec.push values i3
    let i4 ← i2 + 1#usize
    ok (cont (reader1, values1, i4))
  else ok (done values)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::read_words]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.Vector.read_words_loop
  (i : Std.Usize) (i1 : Std.U32) (bytes : Slice Std.U8) (reader : wire.Reader)
  (values : alloc.vec.Vec Std.U64) (i2 : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (reader1, values1, i3) => wire.Vector.read_words_loop.body i i1 bytes
      reader1 values1 i3)
    (reader, values, i2)

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Vector}::read_words]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Vector.read_words
  (self : wire.Vector) (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let reader ← wire.Reader.new
  let values := alloc.vec.Vec.with_capacity Std.U64 self.count
  wire.Vector.read_words_loop self.count self.bits bytes reader values 0#usize

/-- [moulin_majority_full::wire::{moulin_majority_full::wire::Field}::named_after]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.Field.named_after
  (self : wire.Field) (more : alloc.vec.Vec Std.U8) : Result wire.Field := do
  let r ← wire.Field.route self
  let b : Bool ←
    match r with
    | wire.Route.Listed => ok false
    | wire.Route.Summed => ok false
    | wire.Route.Echo _ => ok true
    | wire.Route.Direct => ok false
    | wire.Route.Dealt => ok false
    | wire.Route.Told => ok false
    | wire.Route.Kept => ok false
    | wire.Route.Added => ok false
    | wire.Route.Spread _ => ok false
    | wire.Route.Pack => ok false
    | wire.Route.Give => ok false
  massert b
  ok { self with named := more }

/-- [moulin_majority_full::wire::readers]: loop body 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.wire.readers_loop.body
  (fields : Slice wire.Field) (new : Bool) (signers : Bool) (i : Std.Usize) :
  Result (ControlFlow (Bool × Bool × Std.Usize) (Bool × Bool))
  := do
  let i1 := Slice.len fields
  if i < i1
  then
    let new1 : Bool ←
      if new
      then
        do
        let f ← Slice.index_usize fields i
        match f.to with
        | quorum.Side.Coordinator => ok false
        | quorum.Side.Rounders => ok false
        | quorum.Side.Dealers => ok false
        | quorum.Side.Signers => ok false
        | quorum.Side.Old => ok false
        | quorum.Side.New => ok true
        | quorum.Side.All => ok false
      else ok false
    let signers1 : Bool ←
      if signers
      then
        do
        let f ← Slice.index_usize fields i
        match f.to with
        | quorum.Side.Coordinator => ok false
        | quorum.Side.Rounders => ok false
        | quorum.Side.Dealers => ok false
        | quorum.Side.Signers => ok true
        | quorum.Side.Old => ok false
        | quorum.Side.New => ok false
        | quorum.Side.All => ok false
      else ok false
    let i2 ← i + 1#usize
    ok (cont (new1, signers1, i2))
  else ok (done (new, signers))

/-- [moulin_majority_full::wire::readers]: loop 0:
    Source: 'moulin/majority-full/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.wire.readers_loop
  (fields : Slice wire.Field) (new : Bool) (signers : Bool) (i : Std.Usize) :
  Result (Bool × Bool)
  := do
  loop
    (fun (new1, signers1, i1) => wire.readers_loop.body fields new1 signers1
      i1)
    (new, signers, i)

/-- [moulin_majority_full::wire::readers]:
    Source: 'moulin/majority-full/src/wire.rs' -/
def _root_.moulin_majority_full.wire.readers (fields : Slice wire.Field) : Result quorum.Side := do
  let b ← core.slice.Slice.is_empty fields
  let b1 ← core.slice.Slice.is_empty fields
  let (new, signers) ← wire.readers_loop fields (¬ b) (¬ b1) 0#usize
  if new
  then ok quorum.Side.New
  else if signers
       then ok quorum.Side.Signers
       else ok quorum.Side.All

end moulin_majority_full
