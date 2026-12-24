-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::common]: loop body 0:
    Source: 'moulin/majority-full/src/link/received.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.received.Received.common_loop.body
  (self : link.received.Received) (i : Std.Usize) (start : Std.Usize)
  (j : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) (link.received.Received ×
    Std.Usize))
  := do
  if j < i
  then
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        self.fields j
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
    let v ← wire.Field.common_in f q
    let s := alloc.vec.Vec.deref v
    let i1 ← wire.len s
    let start1 ← start + i1
    let j1 ← j + 1#usize
    ok (cont (start1, j1))
  else ok (done (self, start))

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::common]: loop 0:
    Source: 'moulin/majority-full/src/link/received.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.received.Received.common_loop
  (self : link.received.Received) (i : Std.Usize) (start : Std.Usize)
  (j : Std.Usize) :
  Result (link.received.Received × Std.Usize)
  := do
  loop
    (fun (start1, j1) => link.received.Received.common_loop.body self i start1
      j1)
    (start, j)

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::common]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.common
  (self : link.received.Received) (i : Std.Usize) : Result (Slice Std.U8) := do
  let (self1, start) ←
    link.received.Received.common_loop self i 0#usize 0#usize
  let v ←
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.reply.common
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start }
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self1.fields i
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.quorum
  let v1 ← wire.Field.common_in f q
  let s1 := alloc.vec.Vec.deref v1
  let i1 ← wire.len s1
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s { «end» := i1 }

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::entry]: loop body 0:
    Source: 'moulin/majority-full/src/link/received.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.received.Received.entry_loop.body
  (place : Std.Usize) (i : Std.U32) (n : wire.Name) (i1 : Std.U8)
  (v : alloc.vec.Vec wire.Vector) (v1 : alloc.vec.Vec wire.Vector)
  (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (i2 : Std.Usize) (start : Std.Usize)
  (other : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if other < i2
  then
    if other < place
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
          } quorum1 other
      let i3 ← wire.len s2
      let start1 ← start + i3
      let other1 ← other + 1#usize
      ok (cont (start1, other1))
    else ok (done start)
  else ok (done start)

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::entry]: loop 0:
    Source: 'moulin/majority-full/src/link/received.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.received.Received.entry_loop
  (place : Std.Usize) (i : Std.U32) (n : wire.Name) (i1 : Std.U8)
  (v : alloc.vec.Vec wire.Vector) (v1 : alloc.vec.Vec wire.Vector)
  (s : quorum.Side) (s1 : quorum.Side)
  (a : alloc.sync.Arc packed.routes.Packing) (v2 : alloc.vec.Vec Std.U8)
  (quorum1 : quorum.Quorum) (i2 : Std.Usize) (start : Std.Usize)
  (other : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (start1, other1) => link.received.Received.entry_loop.body place i n
      i1 v v1 s s1 a v2 quorum1 i2 start1 other1)
    (start, other)

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::entry]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.entry
  (self : link.received.Received) (i : Std.Usize) (place : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let field1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  let quorum1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let senders ← quorum.Quorum.places quorum1 field1.from
  let start ←
    link.received.Received.entry_loop place field1.kind field1.name
      field1._fill field1.entry field1.other_entry field1.from field1.to
      field1.packing field1.named quorum1 senders.end 0#usize senders.start
  let s ← link.received.Received.common self i
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start }
  let s2 ← wire.Field.entry_of field1 quorum1 place
  let i1 ← wire.len s2
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s1 { «end» := i1 }

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::held]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.impl.held
  (self : link.received.Received) (i : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (alloc.vec.Vec Std.U8))) self.held i
  ok (alloc.vec.Vec.deref v)

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::private]: loop body 0:
    Source: 'moulin/majority-full/src/link/received.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.received.Received.private_loop.body
  (v : alloc.vec.Vec wire.Field) (i : Std.Usize)
  (a : alloc.sync.Arc quorum.Quorum) (i1 : Std.Usize)
  («private» : Slice Std.U8) (start : Std.Usize) (j : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if j < i1
  then
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        j
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let v1 ← wire.Field.private_in f q i
    let s := alloc.vec.Vec.deref v1
    let size ← wire.len s
    let i2 := Slice.len «private»
    let i3 ← i2 - start
    let start1 ← if size <= i3
                 then start + size
                 else ok start
    let j1 ← j + 1#usize
    ok (cont (start1, j1))
  else ok (done start)

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::private]: loop 0:
    Source: 'moulin/majority-full/src/link/received.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.received.Received.private_loop
  (v : alloc.vec.Vec wire.Field) (i : Std.Usize)
  (a : alloc.sync.Arc quorum.Quorum) (i1 : Std.Usize)
  («private» : Slice Std.U8) (start : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (start1, j1) => link.received.Received.private_loop.body v i a i1
      «private» start1 j1)
    (start, j)

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::private]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.private
  (self : link.received.Received) (i : Std.Usize) : Result (Slice Std.U8) := do
  let «private» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
      self.reply.private ()
  let start ←
    link.received.Received.private_loop self.fields self.place self.quorum i
      «private» 0#usize 0#usize
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let v ← wire.Field.private_in f q self.place
  let s := alloc.vec.Vec.deref v
  let size ← wire.len s
  let i1 := Slice.len «private»
  let i2 ← i1 - start
  if size <= i2
  then
    let i3 ← start + size
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) «private» { start, «end» := i3 }
  else
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) «private» { «end» := 0#usize }

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::tag]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.tag
  (self : link.received.Received) (i : Std.Usize) (k : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let field1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  let r ← wire.Field.route field1
  let size ←
    match r with
    | wire.Route.Listed => ok 0#usize
    | wire.Route.Summed => ok 0#usize
    | wire.Route.Echo _ => ok 0#usize
    | wire.Route.Direct => ok 0#usize
    | wire.Route.Dealt => ok 0#usize
    | wire.Route.Told => ok 0#usize
    | wire.Route.Kept => ok 0#usize
    | wire.Route.Added => ok 0#usize
    | wire.Route.Spread _ =>
      do
      let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
      let v ← wire.Field.symbols field1 q
      wire.Vector.len v
    | wire.Route.Pack => ok 0#usize
    | wire.Route.Give => ok 0#usize
  let s ← link.received.Received.private self i
  let i1 ← size + wire.TAG
  let i2 ← i1 * k
  let i3 ← i2 + size
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := i3 }
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s1 { «end» := wire.TAG }

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::direct]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.direct
  (self : link.received.Received) (i : Std.Usize) (k : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let field1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  let r ← wire.Field.route field1
  let spread : Bool ←
    match r with
    | wire.Route.Listed => ok false
    | wire.Route.Summed => ok false
    | wire.Route.Echo _ => ok false
    | wire.Route.Direct => ok false
    | wire.Route.Dealt => ok false
    | wire.Route.Told => ok false
    | wire.Route.Kept => ok false
    | wire.Route.Added => ok false
    | wire.Route.Spread _ => ok true
    | wire.Route.Pack => ok false
    | wire.Route.Give => ok false
  let size ←
    if spread
    then
      do
      let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
      let v ← wire.Field.symbols field1 q
      wire.Vector.len v
    else let s := alloc.vec.Vec.deref field1.entry
         wire.len s
  let step ← if spread
             then size + wire.TAG
             else ok size
  let s ← link.received.Received.private self i
  let i1 ← step * k
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := i1 }
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s1 { «end» := size }

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::field]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.field
  (self : link.received.Received) (i : Std.Usize) : Result wire.Field := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
    self.fields i

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::count]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.count
  (self : link.received.Received) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.fields)

/-- [moulin_majority_full::link::received::each_field]: loop body 0:
    Source: 'moulin/majority-full/src/link/received.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.received.each_field_loop.body
  (count : Std.Usize)
  (held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let i := alloc.vec.Vec.len held
  if i < count
  then
    let held1 ←
      alloc.vec.Vec.push held (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (cont held1)
  else ok (done held)

/-- [moulin_majority_full::link::received::each_field]: loop 0:
    Source: 'moulin/majority-full/src/link/received.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.received.each_field_loop
  (held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun held1 => link.received.each_field_loop.body count held1)
    held

/-- [moulin_majority_full::link::received::each_field]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
@[reducible]
def _root_.moulin_majority_full.link.received.each_field
  (held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  link.received.each_field_loop held count

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::at]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.at
  (fields : alloc.vec.Vec wire.Field) (reply : link.Reply) (place : Std.Usize)
  (quorum1 : alloc.sync.Arc quorum.Quorum) :
  Result link.received.Received
  := do
  let i := alloc.vec.Vec.len fields
  let held ←
    link.received.each_field (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec
      Std.U8))) i
  ok { fields, reply, held, place, quorum := quorum1 }

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::digest]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.digest
  (self : link.received.Received) (before : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice before)
  let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.reply.common
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hash.hash (Rust.toStr "view") s2

/-- [moulin_majority_full::link::{impl core::default::Default for moulin_majority_full::link::Reply}::default]:
    Source: 'moulin/majority-full/src/link.rs' -/
def _root_.moulin_majority_full.link.Reply.Insts.CoreDefaultDefault.default : Result link.Reply := do
  let a ←
    alloc.sync.Arc.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  ok
    { common := a, «private» := v, round := (core.default.DefaultUsize.default)
    }

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::of_coordinator]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.of_coordinator
  (fields : alloc.vec.Vec wire.Field)
  (common : alloc.sync.Arc (alloc.vec.Vec Std.U8))
  (held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (quorum1 : alloc.sync.Arc quorum.Quorum) :
  Result link.received.Received
  := do
  let i := alloc.vec.Vec.len fields
  let held1 ← link.received.each_field held i
  let r ← link.Reply.Insts.CoreDefaultDefault.default
  ok
    {
      fields,
      reply := { r with common },
      held := held1,
      place := 0#usize,
      quorum := quorum1
    }

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::values]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.values
  {F : Type} (fieldScalarInst : field.Scalar F) (self : link.received.Received)
  (i : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let s ← link.received.Received.common self i
  wire.read_values fieldScalarInst s

/-- [moulin_majority_full::link::received::{moulin_majority_full::link::received::Received}::quorum]:
    Source: 'moulin/majority-full/src/link/received.rs' -/
def _root_.moulin_majority_full.link.received.Received.impl.quorum
  (self : link.received.Received) : Result quorum.Quorum := do
  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum

end moulin_majority_full
