-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::lanes::{seed_engine::program::Wire}::number]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.Wire.number (self : program.Wire) : Result Std.Usize := do
  ok self

/-- [seed_engine::firm::lanes::ring_bytes]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.ring_bytes
  (ring : program.Ring) : Result (Array Std.U8 2#usize) := do
  match ring with
  | program.Ring.Bit => ok (Array.repeat 2#usize 0#u8)
  | program.Ring.Residue => ok (Array.make 2#usize [ 1#u8, 0#u8 ])
  | program.Ring.K => ok (Array.make 2#usize [ 2#u8, 0#u8 ])
  | program.Ring.F => ok (Array.make 2#usize [ 3#u8, 0#u8 ])
  | program.Ring.Z n =>
    let i ← lift (UScalar.cast .U8 n)
    ok (Array.make 2#usize [ 4#u8, i ])
  | program.Ring.L n =>
    let i ← lift (UScalar.cast .U8 n)
    ok (Array.make 2#usize [ 5#u8, i ])
  | program.Ring.P => ok (Array.make 2#usize [ 6#u8, 0#u8 ])
  | program.Ring.Six => ok (Array.make 2#usize [ 7#u8, 0#u8 ])
  | program.Ring.Short => ok (Array.make 2#usize [ 8#u8, 0#u8 ])
  | program.Ring.P26 => ok (Array.make 2#usize [ 9#u8, 0#u8 ])
  | program.Ring.Large => ok (Array.make 2#usize [ 10#u8, 0#u8 ])
  | program.Ring.Large6 => ok (Array.make 2#usize [ 11#u8, 0#u8 ])

/-- [seed_engine::firm::lanes::stream_byte]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.stream_byte (stream : program.Use) : Result Std.U8 := do
  match stream with
  | program.Use.Source => ok 0#u8
  | program.Use.Mask => ok 1#u8
  | program.Use.Blind => ok 2#u8
  | program.Use.Release => ok 3#u8
  | program.Use.RunMask => ok 4#u8
  | program.Use.RunBlind => ok 5#u8

/-- [seed_engine::firm::lanes::family_parts]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.family_parts
  (family1 : program.Family) : Result (Std.U32 × Std.U8 × Std.U8) := do
  match family1 with
  | program.Family.All => ok (0#u32, 0#u8, 0#u8)
  | program.Family.Known owner within =>
    let i ← lift (UScalar.cast .U8 owner)
    ok (within, 1#u8, i)
  | program.Family.One set => ok (set, 2#u8, 0#u8)

/-- [seed_engine::firm::lanes::origin_head]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.origin_head
  (kind : Std.U8) (slot : Std.Usize) (count : Std.Usize) (set : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 slot)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ kind, i ] : Array Std.U8
      2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i1 ← lift (UScalar.cast .U32 count)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let a1 ← lift (core.num.U32.to_le_bytes set)
  let s1 ← lift (Array.to_slice a1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s1

/-- [seed_engine::firm::lanes::drawn_at]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.drawn_at
  (low : Std.U8) (region : program.Region) («at» : Std.Usize)
  (ring : program.Ring) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b : Bool ←
    match region.unit with
    | program.Unit.Word => ok false
    | program.Unit.String => ok false
    | program.Unit.Number _ => ok false
    | program.Unit.Up => ok true
    | program.Unit.Prime => ok false
    | program.Unit.Down => ok true
    | program.Unit.Small => ok true
    | program.Unit.Short => ok false
    | program.Unit.Large => ok false
  if b
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let (set, kind, owner) ← firm.lanes.family_parts region.family
    let out ← firm.lanes.origin_head low region.slot count set
    let i ← firm.lanes.stream_byte region.stream
    let s ← lift (Array.to_slice (Array.make 3#usize [ kind, owner, i ]))
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let a ← firm.lanes.ring_bytes ring
    let s1 ← lift (Array.to_slice a)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let i1 ← lift (UScalar.cast .U64 region.start)
    let a1 ← lift (core.num.U64.to_le_bytes i1)
    let s2 ← lift (Array.to_slice a1)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
    let i2 ← lift (UScalar.cast .U64 «at»)
    let a2 ← lift (core.num.U64.to_le_bytes i2)
    let s3 ← lift (Array.to_slice a2)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3

/-- [seed_engine::firm::lanes::{seed_engine::program::Plan}::basic]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.Plan.basic
  (self : program.Plan) (number : Std.Usize) (lane : Std.Usize) :
  Result (Option (program.Wire × program.Ring × (Option Std.U32)))
  := do
  let i := alloc.vec.Vec.len self.nodes
  if number >= i
  then ok none
  else
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.nodes number
    if lane >= n.count
    then ok none
    else
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self.nodes number
      match n1.op with
      | program.Op.Drawn _ _ =>
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self.nodes number
        ok (some (number, n2.ring, none))
      | program.Op.Second _ _ => ok none
      | program.Op.Low a =>
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self.nodes a
        let b : Bool ←
          match n2.op with
          | program.Op.Drawn _ _ => ok true
          | program.Op.Second _ _ => ok false
          | program.Op.Low _ => ok false
          | program.Op.Sum _ _ => ok false
          | program.Op.Given => ok false
          | program.Op.OfSet _ => ok false
          | program.Op.Shown => ok false
          | program.Op.Xor _ _ => ok false
          | program.Op.Not _ => ok false
          | program.Op.And _ _ => ok false
          | program.Op.Flip _ _ => ok false
          | program.Op.Concat _ => ok false
          | program.Op.Pick _ _ => ok false
          | program.Op.Zero => ok false
        if b
        then ok (some (number, program.Ring.Bit, none))
        else ok none
      | program.Op.Sum _ _ => ok none
      | program.Op.Given => ok none
      | program.Op.OfSet set =>
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self.nodes number
        ok (some (number, n2.ring, some set))
      | program.Op.Shown => ok none
      | program.Op.Xor _ _ => ok none
      | program.Op.Not _ => ok none
      | program.Op.And _ _ => ok none
      | program.Op.Flip _ _ => ok none
      | program.Op.Concat _ => ok none
      | program.Op.Pick _ _ => ok none
      | program.Op.Zero => ok none

/-- [seed_engine::firm::lanes::{seed_engine::program::Plan}::drawn_origin]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.Plan.drawn_origin
  (self : program.Plan) (low : Std.U8) (w : program.Wire) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.nodes
  if w >= i
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.nodes w
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.nodes w
    let n2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.nodes w
    match n2.op with
    | program.Op.Drawn r «at» =>
      let i1 := alloc.vec.Vec.len self.regions
      if r < i1
      then
        let r1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Region) self.regions r
        firm.lanes.drawn_at low r1 «at» n.ring n1.count
      else ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Second _ _ => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Low _ => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Sum _ _ => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Given => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.OfSet _ => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Shown => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Xor _ _ => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Not _ => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.And _ _ => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Flip _ _ => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Concat _ => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Pick _ _ => ok (alloc.vec.Vec.new Std.U8)
    | program.Op.Zero => ok (alloc.vec.Vec.new Std.U8)

/-- [seed_engine::firm::lanes::{seed_engine::program::Plan}::origin]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.Plan.origin
  (self : program.Plan) (w : program.Wire) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.nodes
  if w >= i
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.nodes w
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.nodes w
    let n2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.nodes w
    match n2.op with
    | program.Op.Drawn _ _ => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.Second _ _ => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.Low a => firm.lanes.Plan.drawn_origin self 1#u8 a
    | program.Op.Sum _ _ => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.Given => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.OfSet set => firm.lanes.origin_head 2#u8 n.slot n1.count set
    | program.Op.Shown => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.Xor _ _ => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.Not _ => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.And _ _ => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.Flip _ _ => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.Concat _ => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.Pick _ _ => firm.lanes.Plan.drawn_origin self 0#u8 w
    | program.Op.Zero => firm.lanes.Plan.drawn_origin self 0#u8 w

/-- [seed_engine::firm::lanes::{seed_engine::program::Plan}::reply]: loop body 0:
    Source: 'seed-engine/src/firm/lanes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.lanes.Plan.reply_loop.body
  (v : alloc.vec.Vec program.Step) (w : program.Wire)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option program.Public))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        program.Wire.Insts.CoreCmpPartialEqWire s.out (some w)
    if b
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) v i
      ok (done s1.public)
    else ok (cont iter1)

/-- [seed_engine::firm::lanes::{seed_engine::program::Plan}::reply]: loop 0:
    Source: 'seed-engine/src/firm/lanes.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.lanes.Plan.reply_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (w : program.Wire) :
  Result (Option program.Public)
  := do
  loop
    (fun iter1 => firm.lanes.Plan.reply_loop.body v w iter1)
    iter

/-- [seed_engine::firm::lanes::{seed_engine::program::Plan}::reply]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.Plan.reply
  (self : program.Plan) (w : program.Wire) :
  Result (Option program.Public)
  := do
  let i := alloc.vec.Vec.len self.steps
  firm.lanes.Plan.reply_loop { start := 0#usize, «end» := i } self.steps w

/-- [seed_engine::firm::lanes::{seed_engine::program::Plan}::last_tally]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.Plan.last_tally
  (self : program.Plan) :
  Result (Std.Usize × (alloc.vec.Vec program.Ring))
  := do
  let s ← program.firm.Plan.tallies self
  let t ← Slice.index_usize s 0#usize
  let v ← program.firm.Plan.rings_of self 0#usize
  ok (t.commit, v)

/-- [seed_engine::firm::lanes::bit]: loop body 0:
    Source: 'seed-engine/src/firm/lanes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.lanes.bit_loop.body
  (x : Slice Std.U64) (words : Std.Usize) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * words
    let i1 ← lane / 64#usize
    let i2 ← i + i1
    let i3 ← Slice.index_usize x i2
    let i4 ← lane % 64#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u64)
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1))

/-- [seed_engine::firm::lanes::bit]: loop 0:
    Source: 'seed-engine/src/firm/lanes.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.lanes.bit_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (words : Std.Usize) (lane : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.lanes.bit_loop.body x words lane iter1 out1)
    (iter, out)

/-- [seed_engine::firm::lanes::bit]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.bit
  (x : Slice Std.U64) (words : Std.Usize) (lane : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len x
  let i1 ← i / words
  let out := alloc.vec.Vec.with_capacity Std.U64 i1
  let i2 := Slice.len x
  let i3 ← i2 / words
  firm.lanes.bit_loop { start := 0#usize, «end» := i3 } x words lane out

/-- [seed_engine::firm::lanes::{seed_engine::firm::mirror::Mirror}::lane]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.Mirror.lane
  (self : firm.mirror.Mirror) (w : program.Wire) (lane : Std.Usize) :
  Result store.Data
  := do
  let d ← store.Store.point self.store w
  match d with
  | store.Data.None => ok store.Data.None
  | store.Data.Words x =>
    let s := alloc.vec.Vec.deref x
    let i ← program.Plan.count self.plan w
    let i1 ← core.num.Usize.div_ceil i 64#usize
    let v ← firm.lanes.bit s i1 lane
    ok (store.Data.Words v)
  | store.Data.Residues x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
        lane
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.U32
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.Residues ret)
  | store.Data.K x =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) x lane
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ k1 ] : Array k.K 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.K ret)
  | store.Data.F x =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) x lane
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array fq.F 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.F ret)
  | store.Data.Wide _ => ok store.Data.None
  | store.Data.L _ => ok store.Data.None
  | store.Data.Six _ => ok store.Data.None
  | store.Data.P x =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) x lane
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.P ret)
  | store.Data.Large _ => ok store.Data.None

/-- [seed_engine::firm::lanes::less]:
    Source: 'seed-engine/src/firm/lanes.rs' -/
def _root_.seed_engine.firm.lanes.less
  (ring : program.Ring) (term : Std.U32) (claim : store.Data) :
  Result store.Data
  := do
  match claim with
  | store.Data.None => ok store.Data.None
  | store.Data.Words x =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 x
    ok (store.Data.Words v)
  | store.Data.Residues x =>
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Short
    if b
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
          0#usize
      let i1 ← fp.sub term i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U32
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (store.Data.Residues ret)
    else
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
          0#usize
      let i1 ← mldsa.ring.sub term i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U32
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (store.Data.Residues ret)
  | store.Data.K x =>
    let v ← alloc.vec.CloneVec.clone k.K.Insts.CoreCloneClone x
    ok (store.Data.K v)
  | store.Data.F x =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) x
        0#usize
    let f1 ← fq.F.minus fq.F.ZERO f
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array fq.F
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.F ret)
  | store.Data.Wide _ => ok store.Data.None
  | store.Data.L _ => ok store.Data.None
  | store.Data.Six _ => ok store.Data.None
  | store.Data.P x =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) x
        0#usize
    let p1 ← fp.P.minus fp.P.ZERO p
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ p1 ] : Array fp.P
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.P ret)
  | store.Data.Large _ => ok store.Data.None

end seed_engine
