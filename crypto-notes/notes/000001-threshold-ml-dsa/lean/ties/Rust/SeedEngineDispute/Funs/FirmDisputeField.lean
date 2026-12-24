-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.SliceDefault
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::cut]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.Base.cut_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some c =>
    let i ← gr.mask n
    let i1 ← Array.index_usize a c
    let i2 ← lift (i1 &&& i)
    let a1 ← Array.update a c i2
    ok (cont (iter1, a1))

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::cut]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.Base.cut_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (n : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, a1) => firm.dispute.field.Base.cut_loop.body n iter1 a1)
    (iter, a)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::cut]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.cut
  (self : firm.dispute.field.Base) (a : Array Std.U64 8#usize) (n : Std.Usize)
  :
  Result (Array Std.U64 8#usize)
  := do
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class
      firm.pads.Class.Wide
  let i ← if b
          then ok 8#usize
          else ok 0#usize
  firm.dispute.field.Base.cut_loop { start := 0#usize, «end» := i } a n

/-- [seed_engine::firm::dispute::field::pt]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.pt (a : Std.U32) : Result (Array Std.U64 8#usize) := do
  let i ← lift (UScalar.cast .U64 a)
  ok
    (Array.make 8#usize [ i, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64 ])

/-- [seed_engine::firm::dispute::field::BITS]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.dispute.field.BITS : Std.Usize := 22#usize

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::sub]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.sub
  (self : firm.dispute.field.Base) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let x ← lift (UScalar.cast .U32 i)
  let i1 ← Array.index_usize b 0#usize
  let y ← lift (UScalar.cast .U32 i1)
  match self.class with
  | firm.pads.Class.Bits => let i2 ← lift (x ^^^ y)
                            firm.dispute.field.pt i2
  | firm.pads.Class.Long =>
    let i2 ← mldsa.ring.sub x y
    firm.dispute.field.pt i2
  | firm.pads.Class.Short => let i2 ← fp.sub x y
                             firm.dispute.field.pt i2
  | firm.pads.Class.Wide =>
    let a1 ← gr.sub a b
    firm.dispute.field.Base.cut self a1 firm.dispute.field.BITS
  | firm.pads.Class.Large => let i2 ← fp.sub x y
                             firm.dispute.field.pt i2

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::lane]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.Base.lane_loop0.body
  (data : store.Data) (count : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let s ← store.Data.wide data
    let i1 ← c * count
    let i2 ← i1 + i
    let i3 ← Slice.index_usize s i2
    let a ← Array.update out c i3
    ok (cont (iter1, a))

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::lane]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.Base.lane_loop0
  (iter : core.ops.range.Range Std.Usize) (data : store.Data)
  (count : Std.Usize) (i : Std.Usize) (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.field.Base.lane_loop0.body data count i
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::lane]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.Base.lane_loop1.body
  (i : Std.Usize) (words : Slice Std.U64) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i1 ← c * each
    let i2 ← i / 64#usize
    let i3 ← i1 + i2
    let i4 ← Slice.index_usize words i3
    let i5 ← i % 64#usize
    let i6 ← i4 >>> i5
    let i7 ← lift (i6 &&& 1#u64)
    let i8 ← i7 <<< c
    let i9 ← Array.index_usize out 0#usize
    let i10 ← lift (i9 ||| i8)
    let a ← Array.update out 0#usize i10
    ok (cont (iter1, a))

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::lane]: loop 1:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.Base.lane_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : Array Std.U64 8#usize) (words : Slice Std.U64) (each : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.field.Base.lane_loop1.body i words each
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::lane]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.lane
  (self : firm.dispute.field.Base) (data : store.Data) (count : Std.Usize)
  (i : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class
      firm.pads.Class.Wide
  if b
  then
    let s ← store.Data.wide data
    let i1 := Slice.len s
    let i2 ← i1 / count
    let out1 ←
      firm.dispute.field.Base.lane_loop0 { start := 0#usize, «end» := i2 } data
        count i out
    firm.dispute.field.Base.cut self out1 firm.dispute.field.BITS
  else
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        firm.pads.Class.Insts.CoreCmpPartialEqClass self.class
        firm.pads.Class.Bits
    if b1
    then
      let s ← store.Data.residues data
      let i1 ← Slice.index_usize s i
      firm.dispute.field.pt i1
    else
      let words ← store.Data.words data
      let each ← core.num.Usize.div_ceil count 64#usize
      let i1 := Slice.len words
      let i2 ← i1 / each
      firm.dispute.field.Base.lane_loop1 { start := 0#usize, «end» := i2 } i
        out words each

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::mul]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.mul
  (self : firm.dispute.field.Base) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let x ← lift (UScalar.cast .U32 i)
  let i1 ← Array.index_usize b 0#usize
  let y ← lift (UScalar.cast .U32 i1)
  match self.class with
  | firm.pads.Class.Bits =>
    let i2 ← lift (UScalar.cast .U8 x)
    let i3 ← lift (UScalar.cast .U8 y)
    let i4 ← small.Small.mul self.e i2 i3
    let i5 ← lift (UScalar.cast .U32 i4)
    firm.dispute.field.pt i5
  | firm.pads.Class.Long =>
    let i2 ← mldsa.ring.mul x y
    firm.dispute.field.pt i2
  | firm.pads.Class.Short => let i2 ← fp.mul x y
                             firm.dispute.field.pt i2
  | firm.pads.Class.Wide =>
    let a1 ← gr.mul self.e a b
    firm.dispute.field.Base.cut self a1 firm.dispute.field.BITS
  | firm.pads.Class.Large => let i2 ← fp.mul x y
                             firm.dispute.field.pt i2

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::add]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.add
  (self : firm.dispute.field.Base) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let a1 := Array.repeat 8#usize 0#u64
  let a2 ← firm.dispute.field.Base.sub self a1 b
  firm.dispute.field.Base.sub self a a2

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::of]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.of
  (terms1 : keys.Terms) (ring : program.Ring) :
  Result firm.dispute.field.Base
  := do
  let c ← program.firm.class ring
  let s ← keys.Terms.small terms1
  ok { «class» := c, e := s }

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::bytes]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.bytes
  (self : firm.dispute.field.Base) : Result Std.Usize := do
  match self.class with
  | firm.pads.Class.Bits => ok 1#usize
  | firm.pads.Class.Long => ok 3#usize
  | firm.pads.Class.Short => ok 2#usize
  | firm.pads.Class.Wide => 3#usize * self.e.m
  | firm.pads.Class.Large => ok 2#usize

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::put]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.Base.put_loop.body
  (c : firm.pads.Class) (s : small.Small) (parts : Std.Usize)
  (a : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c1 =>
    let i ← Array.index_usize a c1
    let a1 ← lift (core.num.U64.to_le_bytes i)
    let i1 ← firm.dispute.field.Base.bytes { «class» := c, e := s }
    let i2 ← i1 / parts
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
        { «end» := i2 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::put]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.Base.put_loop
  (iter : core.ops.range.Range Std.Usize) (c : firm.pads.Class)
  (s : small.Small) (out : alloc.vec.Vec Std.U8) (parts : Std.Usize)
  (a : Array Std.U64 8#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.field.Base.put_loop.body c s parts a
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::put]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.put
  (self : firm.dispute.field.Base) (a : Array Std.U64 8#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class
      firm.pads.Class.Wide
  let (s, parts) ← if b
                   then ok (self.e, self.e.m)
                   else ok (self.e, 1#usize)
  let a1 ←
    firm.dispute.field.Base.cut { self with e := s } a firm.dispute.field.BITS
  firm.dispute.field.Base.put_loop { start := 0#usize, «end» := parts }
    self.class s out parts a1

/-- [seed_engine::firm::dispute::field::width]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.width
  (ring : program.Ring) : Result (Option Std.Usize) := do
  match ring with
  | program.Ring.Bit => ok none
  | program.Ring.Residue => ok none
  | program.Ring.K => ok none
  | program.Ring.F => ok none
  | program.Ring.Z n => ok (some n)
  | program.Ring.L _ => ok none
  | program.Ring.P => ok none
  | program.Ring.Six => ok none
  | program.Ring.Short => ok none
  | program.Ring.P26 => ok none
  | program.Ring.Large => ok none
  | program.Ring.Large6 => ok none

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::holder]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.holder
  (self : firm.dispute.field.Base) (j : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class
      firm.pads.Class.Wide
  if b
  then let i ← lift (UScalar.cast .U8 j)
       let i1 ← i + 1#u8
       gr.lift i1
  else
    let i ← lift (UScalar.cast .U32 j)
    let i1 ← i + 1#u32
    firm.dispute.field.pt i1

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::inverse]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.inverse
  (self : firm.dispute.field.Base) (a : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let x ← lift (UScalar.cast .U32 i)
  match self.class with
  | firm.pads.Class.Bits =>
    let i1 ← lift (UScalar.cast .U8 x)
    let i2 ← small.Small.inverse self.e i1
    let i3 ← lift (UScalar.cast .U32 i2)
    firm.dispute.field.pt i3
  | firm.pads.Class.Long => let i1 ← fq.inverse x
                            firm.dispute.field.pt i1
  | firm.pads.Class.Short => let i1 ← fp.inverse x
                             firm.dispute.field.pt i1
  | firm.pads.Class.Wide =>
    let a1 ← gr.inverse self.e a
    firm.dispute.field.Base.cut self a1 firm.dispute.field.BITS
  | firm.pads.Class.Large => let i1 ← fp.inverse x
                             firm.dispute.field.pt i1

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::weight]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.Base.weight_loop.body
  (self : firm.dispute.field.Base) (j : Std.Usize)
  («at» : Array Std.U64 8#usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (above : Array Std.U64 8#usize)
  (below : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U64 8#usize)) ((Array Std.U64 8#usize) × (Array
    Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    if i1 != j
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i
      let a ← firm.dispute.field.Base.holder self i2
      let a1 ← firm.dispute.field.Base.sub self «at» a
      let above1 ← firm.dispute.field.Base.mul self above a1
      let a2 ← firm.dispute.field.Base.holder self j
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i
      let a3 ← firm.dispute.field.Base.holder self i3
      let a4 ← firm.dispute.field.Base.sub self a2 a3
      let below1 ← firm.dispute.field.Base.mul self below a4
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::weight]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.Base.weight_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.dispute.field.Base)
  (j : Std.Usize) («at» : Array Std.U64 8#usize)
  (all : alloc.vec.Vec Std.Usize) (above : Array Std.U64 8#usize)
  (below : Array Std.U64 8#usize) :
  Result ((Array Std.U64 8#usize) × (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, above1, below1) => firm.dispute.field.Base.weight_loop.body
      self j «at» all iter1 above1 below1)
    (iter, above, below)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::weight]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.weight
  (self : firm.dispute.field.Base) (panel : Std.U32) (j : Std.Usize)
  («at» : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let all ← program.members panel
  let above ← firm.dispute.field.pt 1#u32
  let below ← firm.dispute.field.pt 1#u32
  let i := alloc.vec.Vec.len all
  let (above1, below1) ←
    firm.dispute.field.Base.weight_loop { start := 0#usize, «end» := i } self j
      «at» all above below
  let a ← firm.dispute.field.Base.inverse self below1
  firm.dispute.field.Base.mul self above1 a

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::slot]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.slot
  (self : firm.dispute.field.Base) (terms1 : keys.Terms) (s : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  match self.class with
  | firm.pads.Class.Bits =>
    let i ← keys.Terms.slot terms1 s
    let i1 ← lift (UScalar.cast .U32 i)
    firm.dispute.field.pt i1
  | firm.pads.Class.Long =>
    let a := Array.repeat 8#usize 0#u64
    let i ← lift (UScalar.cast .U32 s)
    let a1 ← firm.dispute.field.pt i
    firm.dispute.field.Base.sub self a a1
  | firm.pads.Class.Short =>
    let a := Array.repeat 8#usize 0#u64
    let i ← lift (UScalar.cast .U32 s)
    let a1 ← firm.dispute.field.pt i
    firm.dispute.field.Base.sub self a a1
  | firm.pads.Class.Wide => let i ← keys.Terms.slot terms1 s
                            gr.lift i
  | firm.pads.Class.Large =>
    let a := Array.repeat 8#usize 0#u64
    let i ← lift (UScalar.cast .U32 s)
    let a1 ← firm.dispute.field.pt i
    firm.dispute.field.Base.sub self a a1

/-- [seed_engine::firm::dispute::field::slots]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.slots (terms1 : keys.Terms) : Result Std.Usize := do
  ok terms1.slots

/-- [seed_engine::firm::dispute::field::at_slots]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.at_slots_loop.body
  {T : Type} (WholeInst : firm.dispute.field.Whole T) (terms1 : keys.Terms)
  (panel : Std.U32) (j : Std.Usize) (base : firm.dispute.field.Base)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some s =>
    let a ← firm.dispute.field.Base.slot base terms1 s
    let a1 ← firm.dispute.field.Base.weight base panel j a
    let t ← WholeInst.small base a1
    let row1 ← alloc.vec.Vec.push row t
    ok (cont (iter1, row1))

/-- [seed_engine::firm::dispute::field::at_slots]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.at_slots_loop
  {T : Type} (WholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (panel : Std.U32) (j : Std.Usize) (base : firm.dispute.field.Base)
  (row : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, row1) => firm.dispute.field.at_slots_loop.body WholeInst
      terms1 panel j base iter1 row1)
    (iter, row)

/-- [seed_engine::firm::dispute::field::at_slots]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.at_slots
  {T : Type} (WholeInst : firm.dispute.field.Whole T) (terms1 : keys.Terms)
  (panel : Std.U32) (j : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  let r ← WholeInst.RING
  let base ← firm.dispute.field.Base.of terms1 r
  let i ← firm.dispute.field.slots terms1
  firm.dispute.field.at_slots_loop WholeInst { start := 0#usize, «end» := i }
    terms1 panel j base (alloc.vec.Vec.new T)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Reader}::ends]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Reader.ends
  (self : firm.dispute.field.Reader) (bytes : Slice Std.U8) : Result Bool := do
  if self.good
  then let i := Slice.len bytes
       ok (self.at = i)
  else ok false

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Reader}::take]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Reader.take
  (self : firm.dispute.field.Reader) (bytes : Slice Std.U8) (len : Std.Usize) :
  Result ((Slice Std.U8) × firm.dispute.field.Reader)
  := do
  let i := Slice.len bytes
  let i1 ← i - self.at
  if i1 < len
  then
    let s ← Shared0Slice.Insts.CoreDefaultDefault.default Std.U8
    ok (s, { self with good := false })
  else
    let i2 ← self.at + len
    let i3 ← i2 - len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i3, «end» := i2 }
    ok (s, { self with «at» := i2 })

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Reader}::number]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Reader.number
  (self : firm.dispute.field.Reader) (bytes : Slice Std.U8) :
  Result (Std.Usize × firm.dispute.field.Reader)
  := do
  let (b, self1) ← firm.dispute.field.Reader.take self bytes 4#usize
  let x := Array.repeat 4#usize 0#u8
  let i := Slice.len b
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) x { «end» := i }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s b
  let x1 := index_mut_back s1
  let i1 ← lift (core.num.U32.from_le_bytes x1)
  let i2 ← lift (UScalar.cast .Usize i1)
  ok (i2, self1)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Reader}::new]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Reader.new : Result firm.dispute.field.Reader := do
  ok { «at» := 0#usize, good := true }

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Reader}::whole]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Reader.whole
  {T : Type} (WholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.field.Reader) (bytes : Slice Std.U8) :
  Result (T × firm.dispute.field.Reader)
  := do
  let r ← WholeInst.RING
  let i ← program.Ring.bytes r 1#usize
  let (b, self1) ← firm.dispute.field.Reader.take self bytes i
  let (b1, x) ←
    if self1.good
    then do
         let x1 ← WholeInst.take b
         ok (true, x1)
    else ok (false, none)
  let b2 := core.option.Option.is_some x
  let t ←
    core.option.Option.unwrap_or_default
      WholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst
      x
  ok (t, { self1 with good := (b1 && b2) })

/-- [seed_engine::firm::dispute::field::{impl core::clone::Clone for seed_engine::firm::dispute::field::Base}::clone]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.Insts.CoreCloneClone.clone
  (self : firm.dispute.field.Base) : Result firm.dispute.field.Base := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::field::{impl core::clone::Clone for seed_engine::firm::dispute::field::Base}]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.field.Base.Insts.CoreCloneClone : core.clone.Clone
  firm.dispute.field.Base := {
  clone := firm.dispute.field.Base.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::field::{impl core::marker::Copy for seed_engine::firm::dispute::field::Base}]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.field.Base.Insts.CoreMarkerCopy : core.marker.Copy
  firm.dispute.field.Base := {
  cloneInst := firm.dispute.field.Base.Insts.CoreCloneClone
}

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::power]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.power
  (self : firm.dispute.field.Base) (b : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let b1 ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class
      firm.pads.Class.Wide
  if b1
  then let i ← 1#u8 <<< b
       gr.lift i
  else let i ← 1#u32 <<< b
       firm.dispute.field.pt i

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::coordinate]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.coordinate
  (self : firm.dispute.field.Base) (a : Array Std.U64 8#usize) (b : Std.Usize)
  (n : Std.Usize) :
  Result Std.U64
  := do
  match self.class with
  | firm.pads.Class.Bits =>
    let i ← Array.index_usize a 0#usize
    let i1 ← i >>> b
    ok (i1 &&& 1#u64)
  | firm.pads.Class.Long => Array.index_usize a 0#usize
  | firm.pads.Class.Short => Array.index_usize a 0#usize
  | firm.pads.Class.Wide =>
    let i ← Array.index_usize a b
    let i1 ← gr.mask n
    ok (i &&& i1)
  | firm.pads.Class.Large => Array.index_usize a 0#usize

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::take]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.Base.take_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 3#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 3#usize
    let i7 ← Array.index_usize out i6
    let i8 ← lift (i7 ||| i5)
    let a ← Array.update out i6 i8
    ok (cont (iter1, a))

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::take]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.Base.take_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.field.Base.take_loop0.body b iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::take]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.Base.take_loop1.body
  (out : Array Std.U64 8#usize) («end» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some c =>
    let i ← Array.index_usize out c
    let i1 ← lift (UScalar.cast .U64 «end»)
    ok (cont (iter1, good && (i < i1)))

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::take]: loop 1:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.Base.take_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize)
  («end» : Std.U32) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.dispute.field.Base.take_loop1.body out «end»
      iter1 good1)
    (iter, good)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Base}::take]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Base.take
  (self : firm.dispute.field.Base) (b : Slice Std.U8) :
  Result (Option (Array Std.U64 8#usize))
  := do
  let out := Array.repeat 8#usize 0#u64
  let i ← 1#u32 <<< self.e.m
  let i1 ← 1#u32 <<< firm.dispute.field.BITS
  let i2 := read_discriminant self.class
  let i3 ← lift (IScalar.hcast .Usize i2)
  let «end» ←
    Array.index_usize (Array.make 4#usize [ i, mldsa.ring.Q, fp.MOD, i1 ]) i3
  let i4 := Slice.len b
  let out1 ←
    firm.dispute.field.Base.take_loop0 { start := 0#usize, «end» := i4 } b out
  let good ←
    firm.dispute.field.Base.take_loop1 { start := 0#usize, «end» := 8#usize }
      out1 «end» true
  if good
  then ok (some out1)
  else ok none

/-- [seed_engine::firm::dispute::field::Whole::is_zero]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[trait_default]
def _root_.seed_engine.firm.dispute.field.Whole.is_zero.default
  {Self : Type} (WholeInst : firm.dispute.field.Whole Self) (self : Self) :
  Result Bool
  := do
  let t ←
    WholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  WholeInst.same self t

/-- [seed_engine::firm::dispute::field::chosen]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.chosen_loop0_loop0.body
  (factors : Slice k.K) (done1 : Std.Usize) (sum : k.K) (bits : Std.U64) :
  Result (ControlFlow (k.K × Std.U64) k.K)
  := do
  if bits != 0#u64
  then
    let i ← core.num.U64.trailing_zeros bits
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← done1 + i1
    let k1 ← Slice.index_usize factors i2
    let sum1 ← k.K.plus sum k1
    let i3 ← bits - 1#u64
    let bits1 ← lift (bits &&& i3)
    ok (cont (sum1, bits1))
  else ok (done sum)

/-- [seed_engine::firm::dispute::field::chosen]: loop 1:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.chosen_loop0_loop0
  (factors : Slice k.K) (sum : k.K) (done1 : Std.Usize) (bits : Std.U64) :
  Result k.K
  := do
  loop
    (fun (sum1, bits1) => firm.dispute.field.chosen_loop0_loop0.body factors
      done1 sum1 bits1)
    (sum, bits)

/-- [seed_engine::firm::dispute::field::chosen]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.chosen_loop0.body
  (plane : Slice Std.U64) (first : Std.Usize) (factors : Slice k.K) (sum : k.K)
  (done1 : Std.Usize) :
  Result (ControlFlow (k.K × Std.Usize) k.K)
  := do
  let i := Slice.len factors
  if done1 < i
  then
    let i1 := Slice.len factors
    let i2 ← i1 - done1
    let len ←
      if i2 < 64#usize
      then let i3 := Slice.len factors
           i3 - done1
      else ok 64#usize
    let i3 ← first + done1
    let bits ← terms.dot.take plane i3 len
    let sum1 ← firm.dispute.field.chosen_loop0_loop0 factors sum done1 bits
    let done2 ← done1 + len
    ok (cont (sum1, done2))
  else ok (done sum)

/-- [seed_engine::firm::dispute::field::chosen]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.chosen_loop0
  (plane : Slice Std.U64) (first : Std.Usize) (factors : Slice k.K) (sum : k.K)
  (done1 : Std.Usize) :
  Result k.K
  := do
  loop
    (fun (sum1, done2) => firm.dispute.field.chosen_loop0.body plane first
      factors sum1 done2)
    (sum, done1)

/-- [seed_engine::firm::dispute::field::chosen]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.field.chosen
  (plane : Slice Std.U64) (first : Std.Usize) (factors : Slice k.K) :
  Result k.K
  := do
  firm.dispute.field.chosen_loop0 plane first factors k.K.ZERO 0#usize

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::group]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.group_loop.body
  («from» : Std.Usize) («to» : Std.Usize) (words : Slice Std.U64)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : Array k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 8#usize))
    (Array k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some c =>
    let (k1, index_mut_back) ← Array.index_mut_usize parts c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut k1)
    let i ← «from» % 256#usize
    let i1 ← c * each
    let i2 ← c + 1#usize
    let i3 ← i2 * each
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) words { start := i1, «end» := i3 }
    let i4 ← «to» - «from»
    let s2 ← wire.copy_bits s i s1 «from» i4
    let a := to_slice_mut_back s2
    let a1 := index_mut_back a
    ok (cont (iter1, a1))

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::group]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.group_loop
  (iter : core.ops.range.Range Std.Usize) («from» : Std.Usize)
  («to» : Std.Usize) (words : Slice Std.U64) (each : Std.Usize)
  (parts : Array k.K 8#usize) :
  Result (Array k.K 8#usize)
  := do
  loop
    (fun (iter1, parts1) =>
      k.K.Insts.Seed_engineFirmDisputeFieldWhole.group_loop.body «from» «to»
      words each iter1 parts1)
    (iter, parts)

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::group]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.group
  (base : firm.dispute.field.Base) (data : store.Data) (count : Std.Usize)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result k.K
  := do
  let words ← store.Data.words data
  let each ← core.num.Usize.div_ceil count 64#usize
  let parts := Array.repeat 8#usize k.K.ZERO
  let i := Slice.len words
  let i1 ← i / each
  let parts1 ←
    k.K.Insts.Seed_engineFirmDisputeFieldWhole.group_loop
      { start := 0#usize, «end» := i1 } «from» «to» words each parts
  let a ← k.K.powers base.e
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice parts1)
  k.K.dot s s1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::lanes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body
  (first : Std.Usize) (factors : Slice k.K) (words : Slice Std.U64)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 8#usize))
    (Array k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let i ← c * each
    let i1 ← c + 1#usize
    let i2 ← i1 * each
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) words { start := i, «end» := i2 }
    let k1 ← firm.dispute.field.chosen s first factors
    let a ← Array.update sums c k1
    ok (cont (iter1, a))

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::lanes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (factors : Slice k.K) (words : Slice Std.U64) (each : Std.Usize)
  (sums : Array k.K 8#usize) :
  Result (Array k.K 8#usize)
  := do
  loop
    (fun (iter1, sums1) =>
      k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body first factors
      words each iter1 sums1)
    (iter, sums)

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::lanes]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes
  (base : firm.dispute.field.Base) (data : store.Data) (count : Std.Usize)
  (first : Std.Usize) (factors : Slice k.K) :
  Result k.K
  := do
  let words ← store.Data.words data
  let each ← core.num.Usize.div_ceil count 64#usize
  let sums := Array.repeat 8#usize k.K.ZERO
  let i := Slice.len words
  let i1 ← i / each
  let sums1 ←
    k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop
      { start := 0#usize, «end» := i1 } first factors words each sums
  let a ← k.K.powers base.e
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice sums1)
  k.K.dot s s1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::take]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.take
  (b : Slice Std.U8) : Result (Option k.K) := do
  let k1 ← k.K.decode b
  ok (some k1)

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::put]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.put
  (self : k.K) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  k.K.encode self out

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::coin]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.coin
  (s : mldsa.keccak.Stream) : Result (k.K × mldsa.keccak.Stream) := do
  k.K.draw s

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::along]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.along
  (s : Slice Std.U32) : Result k.K := do
  ok k.K.ZERO

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::power]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.power
  (i : Std.Usize) : Result k.K := do
  let i1 ← i % 64#usize
  let i2 ← i / 64#usize
  let a := k.K.ZERO
  let i3 ← 1#u64 <<< i1
  let a1 ← Array.update a i2 i3
  ok a1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::same]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.same
  (self : k.K) (b : k.K) : Result Bool := do
  k.K.Insts.CoreCmpPartialEqK.eq self b

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::small]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.small
  (base : firm.dispute.field.Base) (a : Array Std.U64 8#usize) :
  Result k.K
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  k.K.embed base.e i1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::SMALL]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.SMALL : program.Ring :=
  program.Ring.Bit

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}::RING]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.k.K.Insts.Seed_engineFirmDisputeFieldWhole.RING : program.Ring :=
  program.Ring.K

/-- Trait implementation: [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::k::K}]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[reducible]
impl_def k.K.Insts.Seed_engineFirmDisputeFieldWhole : firm.dispute.field.Whole
  k.K := {
  RING := ok k.K.Insts.Seed_engineFirmDisputeFieldWhole.RING
  SMALL := ok k.K.Insts.Seed_engineFirmDisputeFieldWhole.SMALL
  checkBigInst := k.K.Insts.Seed_engineCheckBig
  small := k.K.Insts.Seed_engineFirmDisputeFieldWhole.small
  same := k.K.Insts.Seed_engineFirmDisputeFieldWhole.same
  is_zero := firm.dispute.field.Whole.is_zero.default
    k.K.Insts.Seed_engineFirmDisputeFieldWhole
  power := k.K.Insts.Seed_engineFirmDisputeFieldWhole.power
  along := k.K.Insts.Seed_engineFirmDisputeFieldWhole.along
  coin := k.K.Insts.Seed_engineFirmDisputeFieldWhole.coin
  put := k.K.Insts.Seed_engineFirmDisputeFieldWhole.put
  take := k.K.Insts.Seed_engineFirmDisputeFieldWhole.take
  lanes := k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes
  group := k.K.Insts.Seed_engineFirmDisputeFieldWhole.group
}

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::group]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.group
  (b : firm.dispute.field.Base) (data : store.Data) (i : Std.Usize)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result fq.F
  := do
  let «at» ← «from» % fq.DEGREE
  let a := fq.F.ZERO
  let i1 ← «at» + «to»
  let i2 ← i1 - «from»
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) a
      { start := «at», «end» := i2 }
  let s1 ← store.Data.residues data
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) s1 { start := «from», «end» := «to» }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
  let a1 := index_mut_back s3
  ok a1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::lanes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body
  (first : Std.Usize) (factors : Slice fq.F) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize factors i
    let i1 ← first + i
    let i2 ← Slice.index_usize values i1
    let f1 ← fq.F.scale f i2
    let out1 ← fq.F.plus out f1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::lanes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (factors : Slice fq.F) (values : Slice Std.U32) (out : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, out1) =>
      fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body first factors
      values iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::lanes]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes
  (b : firm.dispute.field.Base) (data : store.Data) (i : Std.Usize)
  (first : Std.Usize) (factors : Slice fq.F) :
  Result fq.F
  := do
  let values ← store.Data.residues data
  let i1 := Slice.len factors
  fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop
    { start := 0#usize, «end» := i1 } first factors values fq.F.ZERO

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::take]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.take
  (b : Slice Std.U8) : Result (Option fq.F) := do
  let r ← wire.take_f b
  core.result.Result.ok r

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::put]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.put
  (self : fq.F) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  wire.put_f out self

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::coin]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.coin
  (s : mldsa.keccak.Stream) : Result (fq.F × mldsa.keccak.Stream) := do
  fq.F.draw s

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::along]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.along
  (values : Slice Std.U32) : Result fq.F := do
  let a := fq.F.ZERO
  let i := Slice.len values
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a { «end» := i }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s values
  let a1 := index_mut_back s1
  ok a1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::power]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.power
  (i : Std.Usize) : Result fq.F := do
  let a := fq.F.ZERO
  let a1 ← Array.update a i 1#u32
  ok a1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::same]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.same
  (self : fq.F) (b : fq.F) : Result Bool := do
  fq.F.Insts.CoreCmpPartialEqF.eq self b

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::small]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.small
  (b : firm.dispute.field.Base) (a : Array Std.U64 8#usize) : Result fq.F := do
  let i ← Array.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  fq.F.embed i1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::SMALL]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.SMALL : program.Ring :=
  program.Ring.Residue

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}::RING]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.fq.F.Insts.Seed_engineFirmDisputeFieldWhole.RING : program.Ring :=
  program.Ring.F

/-- Trait implementation: [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fq::F}]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[reducible]
impl_def fq.F.Insts.Seed_engineFirmDisputeFieldWhole : firm.dispute.field.Whole
  fq.F := {
  RING := ok fq.F.Insts.Seed_engineFirmDisputeFieldWhole.RING
  SMALL := ok fq.F.Insts.Seed_engineFirmDisputeFieldWhole.SMALL
  checkBigInst := fq.F.Insts.Seed_engineCheckBig
  small := fq.F.Insts.Seed_engineFirmDisputeFieldWhole.small
  same := fq.F.Insts.Seed_engineFirmDisputeFieldWhole.same
  is_zero := firm.dispute.field.Whole.is_zero.default
    fq.F.Insts.Seed_engineFirmDisputeFieldWhole
  power := fq.F.Insts.Seed_engineFirmDisputeFieldWhole.power
  along := fq.F.Insts.Seed_engineFirmDisputeFieldWhole.along
  coin := fq.F.Insts.Seed_engineFirmDisputeFieldWhole.coin
  put := fq.F.Insts.Seed_engineFirmDisputeFieldWhole.put
  take := fq.F.Insts.Seed_engineFirmDisputeFieldWhole.take
  lanes := fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes
  group := fq.F.Insts.Seed_engineFirmDisputeFieldWhole.group
}

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::group]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.group
  (b : firm.dispute.field.Base) (data : store.Data) (i : Std.Usize)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result fp.P
  := do
  let «at» ← «from» % fp.DEGREE
  let a := fp.P.ZERO
  let i1 ← «at» + «to»
  let i2 ← i1 - «from»
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) a
      { start := «at», «end» := i2 }
  let s1 ← store.Data.residues data
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) s1 { start := «from», «end» := «to» }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
  let a1 := index_mut_back s3
  ok a1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::lanes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body
  (first : Std.Usize) (factors : Slice fp.P) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P) fp.P)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ← Slice.index_usize factors i
    let i1 ← first + i
    let i2 ← Slice.index_usize values i1
    let p1 ← fp.P.scale p i2
    let out1 ← fp.P.plus out p1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::lanes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (factors : Slice fp.P) (values : Slice Std.U32) (out : fp.P) :
  Result fp.P
  := do
  loop
    (fun (iter1, out1) =>
      fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body first factors
      values iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::lanes]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes
  (b : firm.dispute.field.Base) (data : store.Data) (i : Std.Usize)
  (first : Std.Usize) (factors : Slice fp.P) :
  Result fp.P
  := do
  let values ← store.Data.residues data
  let i1 := Slice.len factors
  fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop
    { start := 0#usize, «end» := i1 } first factors values fp.P.ZERO

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::along]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.along
  (values : Slice Std.U32) : Result fp.P := do
  let a := fp.P.ZERO
  let i := Slice.len values
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a { «end» := i }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s values
  let a1 := index_mut_back s1
  ok a1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::take]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.take
  (b : Slice Std.U8) : Result (Option fp.P) := do
  let r ← fp.take b fp.DEGREE
  match r with
  | core.result.Result.Ok values =>
    let s := alloc.vec.Vec.deref values
    let p ← fp.P.Insts.Seed_engineFirmDisputeFieldWhole.along s
    ok (some p)
  | core.result.Result.Err _ => ok none

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::put]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.put
  (self : fp.P) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self)
  wire.put_values out s 10#usize

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::coin]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.coin
  (s : mldsa.keccak.Stream) : Result (fp.P × mldsa.keccak.Stream) := do
  fp.P.draw s

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::power]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.power
  (i : Std.Usize) : Result fp.P := do
  let a := fp.P.ZERO
  let a1 ← Array.update a i 1#u32
  ok a1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::same]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.same
  (self : fp.P) (b : fp.P) : Result Bool := do
  fp.P.Insts.CoreCmpPartialEqP.eq self b

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::small]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.small
  (b : firm.dispute.field.Base) (a : Array Std.U64 8#usize) : Result fp.P := do
  let i ← Array.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  fp.P.embed i1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::SMALL]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.SMALL : program.Ring :=
  program.Ring.Short

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}::RING]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.fp.P.Insts.Seed_engineFirmDisputeFieldWhole.RING : program.Ring :=
  program.Ring.P26

/-- Trait implementation: [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::fp::P}]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[reducible]
impl_def fp.P.Insts.Seed_engineFirmDisputeFieldWhole : firm.dispute.field.Whole
  fp.P := {
  RING := ok fp.P.Insts.Seed_engineFirmDisputeFieldWhole.RING
  SMALL := ok fp.P.Insts.Seed_engineFirmDisputeFieldWhole.SMALL
  checkBigInst := fp.P.Insts.Seed_engineCheckBig
  small := fp.P.Insts.Seed_engineFirmDisputeFieldWhole.small
  same := fp.P.Insts.Seed_engineFirmDisputeFieldWhole.same
  is_zero := firm.dispute.field.Whole.is_zero.default
    fp.P.Insts.Seed_engineFirmDisputeFieldWhole
  power := fp.P.Insts.Seed_engineFirmDisputeFieldWhole.power
  along := fp.P.Insts.Seed_engineFirmDisputeFieldWhole.along
  coin := fp.P.Insts.Seed_engineFirmDisputeFieldWhole.coin
  put := fp.P.Insts.Seed_engineFirmDisputeFieldWhole.put
  take := fp.P.Insts.Seed_engineFirmDisputeFieldWhole.take
  lanes := fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes
  group := fp.P.Insts.Seed_engineFirmDisputeFieldWhole.group
}

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::group]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group_loop.body
  (count : Std.Usize) («from» : Std.Usize) («to» : Std.Usize)
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some c =>
    let (l, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        parts c
    let i ← «from» % 256#usize
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) l
        { start := i }
    let i1 ← «to» - «from»
    let (s1, index_mut_back2) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := i1 }
    let i2 ← c * count
    let i3 ← i2 + «from»
    let i4 ← c * count
    let i5 ← i4 + «to»
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i3, «end» := i5 }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s2
    let s4 := index_mut_back2 s3
    let a := index_mut_back1 s4
    let parts1 := index_mut_back a
    ok (cont (iter1, parts1))

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::group]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  («from» : Std.Usize) («to» : Std.Usize) (x : Slice Std.U64)
  (parts : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, parts1) =>
      lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group_loop.body count
      «from» «to» x iter1 parts1)
    (iter, parts)

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::group]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group
  (base : firm.dispute.field.Base) (data : store.Data) (count : Std.Usize)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result lam.Lam
  := do
  let x ← store.Data.wide data
  let parts ←
    alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO base.e.m
  let i := Slice.len x
  let i1 ← i / count
  let parts1 ←
    lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group_loop
      { start := 0#usize, «end» := i1 } count «from» «to» x parts
  let v ← lam.Lam.basis base.e
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref parts1
  lam.Lam.Insts.Seed_engineCheckWhole.dot s s1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::lanes]: loop body 1:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0_loop0.body
  (count : Std.Usize) (first : Std.Usize) (factors : Slice lam.Lam)
  (x : Slice Std.U64) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let (l, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        sums c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut l)
    let l1 ← Slice.index_usize factors i
    let i1 ← c * count
    let i2 ← i1 + first
    let i3 ← i2 + i
    let i4 ← Slice.index_usize x i3
    let s1 ← lam.add_scaled U64.Insts.Seed_engineLamWord s l1 i4
    let a := to_slice_mut_back s1
    let sums1 := index_mut_back a
    ok (cont (iter1, sums1))

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::lanes]: loop 1:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (factors : Slice lam.Lam) (x : Slice Std.U64)
  (sums : alloc.vec.Vec lam.Lam) (c : Std.Usize) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, sums1) =>
      lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0_loop0.body
      count first factors x c iter1 sums1)
    (iter, sums)

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::lanes]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0.body
  (count : Std.Usize) (first : Std.Usize) (factors : Slice lam.Lam)
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let i := Slice.len factors
    let sums1 ←
      lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0_loop0
        { start := 0#usize, «end» := i } count first factors x sums c
    ok (cont (iter1, sums1))

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::lanes]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (factors : Slice lam.Lam) (x : Slice Std.U64)
  (sums : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, sums1) =>
      lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0.body count
      first factors x iter1 sums1)
    (iter, sums)

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::lanes]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes
  (base : firm.dispute.field.Base) (data : store.Data) (count : Std.Usize)
  (first : Std.Usize) (factors : Slice lam.Lam) :
  Result lam.Lam
  := do
  let x ← store.Data.wide data
  let sums ←
    alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO base.e.m
  let i := Slice.len x
  let i1 ← i / count
  let sums1 ←
    lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop0
      { start := 0#usize, «end» := i1 } count first factors x sums
  let v ← lam.Lam.basis base.e
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref sums1
  lam.Lam.Insts.Seed_engineCheckWhole.dot s s1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::take]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.take
  (b : Slice Std.U8) : Result (Option lam.Lam) := do
  let a := lam.Lam.ZERO
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let r ← wire.take_wide b 256#usize firm.dispute.field.BITS
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let a1 := to_slice_mut_back s2
    ok (some a1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      lam.Lam residual

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::put]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.put
  (self : lam.Lam) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self)
  wire.put_wide out s firm.dispute.field.BITS

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::coin]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.coin
  (s : mldsa.keccak.Stream) : Result (lam.Lam × mldsa.keccak.Stream) := do
  lam.Lam.draw s firm.dispute.field.BITS

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::along]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U64 i1)
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::along]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, out1) =>
      lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along_loop.body values
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::along]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along
  (values : Slice Std.U32) : Result lam.Lam := do
  let out := Array.repeat 256#usize 0#u64
  let i := Slice.len values
  let out1 ←
    lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along_loop
      { start := 0#usize, «end» := i } values out
  ok out1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::power]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.power
  (i : Std.Usize) : Result lam.Lam := do
  let a := lam.Lam.ZERO
  let a1 ← Array.update a i 1#u64
  ok a1

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::same]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.same
  (self : lam.Lam) (b : lam.Lam) : Result Bool := do
  let l ← lam.Lam.minus self b firm.dispute.field.BITS
  let a := Array.repeat 256#usize 0#u64
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 l a

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::small]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.small
  (base : firm.dispute.field.Base) (a : Array Std.U64 8#usize) :
  Result lam.Lam
  := do
  let i ← Array.index_usize a 0#usize
  let a1 := lam.Lam.ZERO
  let (_, index_mut_back) ← Array.index_mut_usize a1 0#usize
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) a
      { start := 1#usize }
  let a2 := Array.repeat 7#usize 0#u64
  let b ← Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU64 s a2
  if b
  then let a3 := index_mut_back i
       ok a3
  else
    let v ← lam.Lam.basis base.e
    let s1 := alloc.vec.Vec.deref v
    lam.Lam.embed s1 a 32#usize

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::SMALL]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.SMALL : program.Ring :=
  program.Ring.Z firm.dispute.field.BITS

/-- [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}::RING]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.RING : program.Ring :=
  program.Ring.L firm.dispute.field.BITS

/-- Trait implementation: [seed_engine::firm::dispute::field::{impl seed_engine::firm::dispute::field::Whole for seed_engine::lam::Lam}]
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[reducible]
impl_def lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole :
  firm.dispute.field.Whole lam.Lam := {
  RING := ok lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.RING
  SMALL := ok lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.SMALL
  checkBigInst := lam.Lam.Insts.Seed_engineCheckBig
  small := lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.small
  same := lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.same
  is_zero := firm.dispute.field.Whole.is_zero.default
    lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole
  power := lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.power
  along := lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.along
  coin := lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.coin
  put := lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.put
  take := lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.take
  lanes := lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.lanes
  group := lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole.group
}

/-- [seed_engine::firm::dispute::field::weights]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.weights_loop.body
  {T : Type} (WholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (panel : Std.U32) (list : Slice Std.Usize)
  («at» : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← Slice.index_usize list i
    let a ← firm.dispute.field.Base.weight base panel i1 «at»
    let t ← WholeInst.small base a
    let row1 ← alloc.vec.Vec.push row t
    ok (cont (iter1, row1))

/-- [seed_engine::firm::dispute::field::weights]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.weights_loop
  {T : Type} (WholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (panel : Std.U32) (list : Slice Std.Usize) («at» : Array Std.U64 8#usize)
  (row : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, row1) => firm.dispute.field.weights_loop.body WholeInst base
      panel list «at» iter1 row1)
    (iter, row)

/-- [seed_engine::firm::dispute::field::weights]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.weights
  {T : Type} (WholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (panel : Std.U32) (list : Slice Std.Usize)
  («at» : Array Std.U64 8#usize) :
  Result (alloc.vec.Vec T)
  := do
  let i := Slice.len list
  let row := alloc.vec.Vec.with_capacity T i
  let i1 := Slice.len list
  firm.dispute.field.weights_loop WholeInst { start := 0#usize, «end» := i1 }
    base panel list «at» row

/-- [seed_engine::firm::dispute::field::to_slots]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.to_slots_loop.body
  {T : Type} (WholeInst : firm.dispute.field.Whole T) (terms1 : keys.Terms)
  (base : firm.dispute.field.Base) (panel : Std.U32) (list : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec T))) (alloc.vec.Vec (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let a ← firm.dispute.field.Base.slot base terms1 s
    let v ← firm.dispute.field.weights WholeInst base panel list a
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::field::to_slots]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.to_slots_loop
  {T : Type} (WholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (base : firm.dispute.field.Base) (panel : Std.U32) (list : Slice Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (alloc.vec.Vec (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.field.to_slots_loop.body WholeInst
      terms1 base panel list iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::field::to_slots]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.to_slots
  {T : Type} (WholeInst : firm.dispute.field.Whole T) (terms1 : keys.Terms)
  (base : firm.dispute.field.Base) (panel : Std.U32) (list : Slice Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec T))
  := do
  let i ← firm.dispute.field.slots terms1
  firm.dispute.field.to_slots_loop WholeInst { start := 0#usize, «end» := i }
    terms1 base panel list (alloc.vec.Vec.new (alloc.vec.Vec T))

/-- [seed_engine::firm::dispute::field::set_of]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.set_of_loop.body
  (list : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize list i
    let i2 ← 1#u32 <<< i1
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::field::set_of]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.set_of_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => firm.dispute.field.set_of_loop.body list iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::field::set_of]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.set_of (list : Slice Std.Usize) : Result Std.U32 := do
  let i := Slice.len list
  firm.dispute.field.set_of_loop { start := 0#usize, «end» := i } list 0#u32

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Curve<T>}::new]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.Curve.new_loop.body
  {T : Type} (WholeInst : firm.dispute.field.Whole T) (terms1 : keys.Terms)
  (base : firm.dispute.field.Base) (all : alloc.vec.Vec Std.Usize)
  (first : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (rest : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec T))) (alloc.vec.Vec (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some k1 =>
    let i ← terms1.f + 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.Usize) all { «end» := i }
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        k1
    let a ← firm.dispute.field.Base.holder base i1
    let v ← firm.dispute.field.weights WholeInst base first s a
    let rest1 ← alloc.vec.Vec.push rest v
    ok (cont (iter1, rest1))

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Curve<T>}::new]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.Curve.new_loop
  {T : Type} (WholeInst : firm.dispute.field.Whole T) (terms1 : keys.Terms)
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (all : alloc.vec.Vec Std.Usize) (first : Std.U32)
  (rest : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (alloc.vec.Vec (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, rest1) => firm.dispute.field.Curve.new_loop.body WholeInst
      terms1 base all first iter1 rest1)
    (iter, rest)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Curve<T>}::new]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Curve.new
  {T : Type} (WholeInst : firm.dispute.field.Whole T) (terms1 : keys.Terms)
  (holders : Std.U32) :
  Result (firm.dispute.field.Curve T)
  := do
  let r ← WholeInst.RING
  let base ← firm.dispute.field.Base.of terms1 r
  let all ← program.members holders
  let i ← terms1.f + 1#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) all { «end» := i }
  let first ← firm.dispute.field.set_of s
  let i1 ← terms1.f + 1#usize
  let i2 := alloc.vec.Vec.len all
  let rest ←
    firm.dispute.field.Curve.new_loop WholeInst terms1
      { start := i1, «end» := i2 } base all first (alloc.vec.Vec.new
      (alloc.vec.Vec T))
  let i3 ← terms1.f + 1#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) all { «end» := i3 }
  let v ← firm.dispute.field.to_slots WholeInst terms1 base first s1
  ok { f := terms1.f, rest, slots := v }

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Curve<T>}::among]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Curve.among
  {T : Type} (WholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.field.Curve T) (count : Std.Usize) :
  Result (firm.dispute.field.Curve T)
  := do
  let i ← self.f + 1#usize
  let i1 ← lift (core.num.Usize.saturating_sub count i)
  let v ← alloc.vec.Vec.truncate Global self.rest i1
  ok { self with rest := v }

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Curve<T>}::fits]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.field.Curve.fits_loop.body
  {T : Type} (WholeInst : firm.dispute.field.Whole T) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec T)) (points : Slice T)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k1 =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        T)) v k1
    let s := alloc.vec.Vec.deref v1
    let i1 ← i + 1#usize
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice T) points { «end» := i1 }
    let t ← WholeInst.checkBigInst.WholeInst.dot s s1
    let i2 ← i + 1#usize
    let i3 ← i2 + k1
    let t1 ← Slice.index_usize points i3
    let b ← WholeInst.same t t1
    ok (cont (iter1, good && b))

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Curve<T>}::fits]: loop 0:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.field.Curve.fits_loop
  {T : Type} (WholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec T)) (points : Slice T) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.dispute.field.Curve.fits_loop.body WholeInst i
      v points iter1 good1)
    (iter, good)

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Curve<T>}::fits]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Curve.fits
  {T : Type} (WholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.field.Curve T) (points : Slice T) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.rest
  firm.dispute.field.Curve.fits_loop WholeInst { start := 0#usize, «end» := i }
    self.f self.rest points true

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Curve<T>}::value]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Curve.value
  {T : Type} (WholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.field.Curve T) (points : Slice T) (slot : Std.Usize) :
  Result T
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      T)) self.slots slot
  let s := alloc.vec.Vec.deref v
  let i ← self.f + 1#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      T) points { «end» := i }
  WholeInst.checkBigInst.WholeInst.dot s s1

/-- [seed_engine::firm::dispute::field::{seed_engine::firm::dispute::field::Reader}::small]:
    Source: 'seed-engine/src/firm/dispute/field.rs' -/
def _root_.seed_engine.firm.dispute.field.Reader.small
  (self : firm.dispute.field.Reader) (bytes : Slice Std.U8)
  (base : firm.dispute.field.Base) :
  Result ((Array Std.U64 8#usize) × firm.dispute.field.Reader)
  := do
  let i ← firm.dispute.field.Base.bytes base
  let (s, self1) ← firm.dispute.field.Reader.take self bytes i
  let x ← firm.dispute.field.Base.take base s
  let b := core.option.Option.is_some x
  let a := Array.repeat 8#usize 0#u64
  let a1 ← lift (core.option.Option.unwrap_or x a)
  ok (a1, { self1 with good := (self1.good && b) })

end seed_engine
