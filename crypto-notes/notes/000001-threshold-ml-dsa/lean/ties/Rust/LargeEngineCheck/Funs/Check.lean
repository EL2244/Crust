-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineCheck.Types
import Rust.LargeEngineCheck.Funs.CheckRows
import Rust.LargeEngineCheck.Funs.CheckSide
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::check::{large_engine::check::One}::new]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.One.new
  (plan : program.Plan) (points1 : Slice base.Data) (i : Std.Usize)
  (me : Std.Usize) (g : Array Std.U8 64#usize) (without : Std.U64) :
  Result check.One
  := do
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
      plan.tests i
  match t.ring with
  | base.Ring.Bit =>
    let s ←
      check.side.Side.new
        base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64
        plan points1 i me g without
    ok (check.One.Bit s)
  | base.Ring.Small =>
    let s ←
      check.side.Side.new
        base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32
        plan points1 i me g without
    ok (check.One.Small s)
  | base.Ring.Wide =>
    let s ←
      check.side.Side.new
        base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
        plan points1 i me g without
    ok (check.One.Wide s)
  | base.Ring.Q =>
    let s ←
      check.side.Side.new base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32
        plan points1 i me g without
    ok (check.One.Q s)
  | base.Ring.Huge =>
    let s ←
      check.side.Side.new
        base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
        plan points1 i me g without
    ok (check.One.Wide s)

/-- [large_engine::check::{large_engine::check::One}::levels]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.One.levels (self : check.One) : Result Std.Usize := do
  match self with
  | check.One.Bit side =>
    check.side.Side.levels
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64
      side
  | check.One.Small side =>
    check.side.Side.levels
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32
      side
  | check.One.Wide side =>
    check.side.Side.levels
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
      side
  | check.One.Q side =>
    check.side.Side.levels base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32
      side

/-- [large_engine::check::{large_engine::check::One}::level]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.One.level
  (self : check.One) (plan : program.Plan) (points1 : Slice base.Data)
  (l : Std.Usize) :
  Result (base.Data × check.One)
  := do
  match self with
  | check.One.Bit side =>
    let (d, side1) ←
      check.side.Side.level
        base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64
        side plan points1 l
    ok (d, check.One.Bit side1)
  | check.One.Small side =>
    let (d, side1) ←
      check.side.Side.level
        base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32
        side plan points1 l
    ok (d, check.One.Small side1)
  | check.One.Wide side =>
    let (d, side1) ←
      check.side.Side.level
        base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
        side plan points1 l
    ok (d, check.One.Wide side1)
  | check.One.Q side =>
    let (d, side1) ←
      check.side.Side.level
        base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32 side plan points1
        l
    ok (d, check.One.Q side1)

/-- [large_engine::check::{large_engine::check::One}::take_level]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.One.take_level
  (self : check.One) (plan : program.Plan) (points1 : Slice base.Data)
  (l : Std.Usize) (sums : base.Data) (g : Array Std.U8 64#usize) :
  Result (Bool × check.One)
  := do
  match self with
  | check.One.Bit side =>
    let (b, side1) ←
      check.side.Side.take_level
        base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64
        side plan points1 l sums g
    ok (b, check.One.Bit side1)
  | check.One.Small side =>
    let (b, side1) ←
      check.side.Side.take_level
        base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32
        side plan points1 l sums g
    ok (b, check.One.Small side1)
  | check.One.Wide side =>
    let (b, side1) ←
      check.side.Side.take_level
        base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
        side plan points1 l sums g
    ok (b, check.One.Wide side1)
  | check.One.Q side =>
    let (b, side1) ←
      check.side.Side.take_level
        base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32 side plan points1
        l sums g
    ok (b, check.One.Q side1)

/-- [large_engine::check::{large_engine::check::One}::form]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.One.form
  (self : check.One) (plan : program.Plan) (points1 : Slice base.Data)
  (g : Array Std.U8 64#usize) :
  Result (base.Data × check.One)
  := do
  match self with
  | check.One.Bit side =>
    let (d, side1) ←
      check.side.Side.form
        base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64
        side plan points1 g
    ok (d, check.One.Bit side1)
  | check.One.Small side =>
    let (d, side1) ←
      check.side.Side.form
        base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32
        side plan points1 g
    ok (d, check.One.Small side1)
  | check.One.Wide side =>
    let (d, side1) ←
      check.side.Side.form
        base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
        side plan points1 g
    ok (d, check.One.Wide side1)
  | check.One.Q side =>
    let (d, side1) ←
      check.side.Side.form base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32
        side plan points1 g
    ok (d, check.One.Q side1)

/-- [large_engine::check::{large_engine::check::One}::open]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.One.open (self : check.One) : Result base.Data := do
  match self with
  | check.One.Bit side =>
    check.side.Side.open
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64
      side
  | check.One.Small side =>
    check.side.Side.open
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32
      side
  | check.One.Wide side =>
    check.side.Side.open
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
      side
  | check.One.Q side =>
    check.side.Side.open base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32
      side

/-- [large_engine::check::{large_engine::check::One}::blind]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.One.blind
  (self : check.One) (plan : program.Plan) (points1 : Slice base.Data)
  (slots : base.Data) :
  Result (base.Data × check.One)
  := do
  match self with
  | check.One.Bit side =>
    let (d, side1) ←
      check.side.Side.blind
        base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64
        side plan points1 slots
    ok (d, check.One.Bit side1)
  | check.One.Small side =>
    let (d, side1) ←
      check.side.Side.blind
        base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32
        side plan points1 slots
    ok (d, check.One.Small side1)
  | check.One.Wide side =>
    let (d, side1) ←
      check.side.Side.blind
        base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
        side plan points1 slots
    ok (d, check.One.Wide side1)
  | check.One.Q side =>
    let (d, side1) ←
      check.side.Side.blind
        base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32 side plan points1
        slots
    ok (d, check.One.Q side1)

/-- [large_engine::check::{large_engine::check::One}::passes]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.One.passes
  (self : check.One) (value : base.Data) (e : base.Data) : Result Bool := do
  match self with
  | check.One.Bit side =>
    check.side.Side.passes
      base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64
      side value e
  | check.One.Small side =>
    check.side.Side.passes
      base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32
      side value e
  | check.One.Wide side =>
    check.side.Side.passes
      base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
      side value e
  | check.One.Q side =>
    check.side.Side.passes base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32
      side value e

/-- [large_engine::check::STACK]
    Source: 'large-engine/src/check.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.check.STACK : Result Std.Usize := 1#usize <<< 18#i32

/-- [large_engine::check::add_turned]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.add_turned_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (k : Std.Usize) (c : Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some d =>
    let i ← d + c
    let (s, plane_mut_back) ←
      base.Planes.plane_mut baseHeldInst.BaseInst long i
    let s1 ← base.Planes.plane baseHeldInst.BaseInst x d
    let s2 ← baseHeldInst.BaseInst.add_lanes s k s1 t 1#usize
    let long1 := plane_mut_back s2
    ok (cont (iter1, long1))

/-- [large_engine::check::add_turned]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.add_turned_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) (k : Std.Usize) (c : Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word) (t : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, long1) => check.add_turned_loop.body baseHeldInst k c x t
      iter1 long1)
    (iter, long)

/-- [large_engine::check::add_turned]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.add_turned
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (long : base.Planes B Clause0_Clause0_Word)
  (p : (Std.Usize × Std.Usize)) (x : base.Planes B Clause0_Clause0_Word)
  (t : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  let (k, c) := p
  check.add_turned_loop baseHeldInst { start := 0#usize, «end» := 8#usize }
    long k c x t

/-- [large_engine::check::add_weighed]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.add_weighed_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (bytes : Array Std.U8 32#usize)
  (x : base.Planes B Clause0_Clause0_Word) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some k =>
    let i ← k / 8#usize
    let i1 ← Array.index_usize bytes i
    let i2 ← k % 8#usize
    let i3 ← i1 >>> i2
    let i4 ← lift (i3 &&& 1#u8)
    if i4 = 1#u8
    then
      let i5 ← k / 8#usize
      let i6 ← k % 8#usize
      let long1 ← check.add_turned baseHeldInst long (i5, i6) x t
      ok (cont (iter1, long1))
    else ok (cont (iter1, long))

/-- [large_engine::check::add_weighed]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.add_weighed_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) (bytes : Array Std.U8 32#usize)
  (x : base.Planes B Clause0_Clause0_Word) (t : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, long1) => check.add_weighed_loop.body baseHeldInst bytes x t
      iter1 long1)
    (iter, long)

/-- [large_engine::check::add_weighed]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.add_weighed
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (long : base.Planes B Clause0_Clause0_Word)
  (bytes : Array Std.U8 32#usize) (x : base.Planes B Clause0_Clause0_Word)
  (t : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  let i ← 8#usize * program.SUMS
  check.add_weighed_loop baseHeldInst { start := 0#usize, «end» := i } long
    bytes x t

/-- [large_engine::check::add_wires]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.add_wires_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (x : base.Planes B Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) (s : mldsa.keccak.Stream)
  (bytes : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word) × mldsa.keccak.Stream × (Array Std.U8 32#usize))
    ((base.Planes B Clause0_Clause0_Word) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (long, s))
  | some t =>
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let bytes1 := to_slice_mut_back s3
    let long1 ← check.add_weighed baseHeldInst long bytes1 x t
    ok (cont (iter1, long1, s2, bytes1))

/-- [large_engine::check::add_wires]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.add_wires_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) (s : mldsa.keccak.Stream)
  (x : base.Planes B Clause0_Clause0_Word) (bytes : Array Std.U8 32#usize) :
  Result ((base.Planes B Clause0_Clause0_Word) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, long1, s1, bytes1) => check.add_wires_loop.body baseHeldInst x
      iter1 long1 s1 bytes1)
    (iter, long, s, bytes)

/-- [large_engine::check::add_wires]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.add_wires
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (long : base.Planes B Clause0_Clause0_Word)
  (s : mldsa.keccak.Stream) (x : base.Planes B Clause0_Clause0_Word)
  (count : Std.Usize) :
  Result ((base.Planes B Clause0_Clause0_Word) × mldsa.keccak.Stream)
  := do
  let bytes := Array.repeat 32#usize 0#u8
  check.add_wires_loop baseHeldInst { start := 0#usize, «end» := count } long s
    x bytes

/-- [large_engine::check::sums]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.sums_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (t : points.Terms) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool)
  (points1 : Slice base.Data) (blind : program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (long : base.Planes B Clause0_Clause0_Word) (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word) × mldsa.keccak.Stream) (base.Planes B
    Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some i1 =>
    let r ← baseHeldInst.BaseInst.RING
    let b2 ←
      check.rows.tested
        {
          terms := t,
          nodes := v,
          steps := v1,
          pools := v2,
          last := i,
          tests := v3,
          groups := b,
          values := b1
        } r blind i1
    if b2
    then
      let d ← Slice.index_usize points1 i1
      let p ← base.seen baseHeldInst d
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) v i1
      let (long1, s1) ← check.add_wires baseHeldInst long s p n.count
      ok (cont (iter1, long1, s1))
    else ok (cont (iter1, long, s))

/-- [large_engine::check::sums]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.sums_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (t : points.Terms) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool)
  (points1 : Slice base.Data) (blind : program.Wire)
  (long : base.Planes B Clause0_Clause0_Word) (s : mldsa.keccak.Stream) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, long1, s1) => check.sums_loop.body baseHeldInst t v v1 v2 i v3
      b b1 points1 blind iter1 long1 s1)
    (iter, long, s)

/-- [large_engine::check::sums]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.sums
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (plan : program.Plan) (points1 : Slice base.Data)
  (test : Std.Usize) (g : Array Std.U8 64#usize) :
  Result base.Data
  := do
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
      plan.tests test
  let long ← base.Planes.new baseHeldInst.BaseInst 15#usize program.SUMS
  let r ← baseHeldInst.BaseInst.RING
  let i := read_discriminant r
  let i1 ← lift (IScalar.hcast .U8 i)
  let s ← lift (Array.to_slice g)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let s3 ← seed_engine.hash.oracle (Rust.toStr "large-engine/sums") s2
  let i2 := alloc.vec.Vec.len plan.nodes
  let long1 ←
    check.sums_loop baseHeldInst { start := 0#usize, «end» := i2 } plan.terms
      plan.nodes plan.steps plan.pools plan.last plan.tests plan.groups
      plan.values points1 t.form long s3
  let out ← points.lower baseHeldInst.BaseInst long1
  let d ← Slice.index_usize points1 t.form
  let p ← base.seen baseHeldInst d
  let out1 ← base.Planes.add_scaled baseHeldInst.BaseInst out p 1#u64
  baseHeldInst.hold out1

/-- [large_engine::check::sums_of]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.sums_of
  (plan : program.Plan) (points1 : Slice base.Data) (test : Std.Usize)
  (g : Array Std.U8 64#usize) :
  Result base.Data
  := do
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
      plan.tests test
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq t.ring base.Ring.Huge
  if b
  then check.sums base.Huge.Insts.Large_engineBaseHeldU128 plan points1 test g
  else
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
        plan.tests test
    match t1.ring with
    | base.Ring.Bit =>
      check.sums base.Bit.Insts.Large_engineBaseHeldU64 plan points1 test g
    | base.Ring.Small =>
      check.sums base.Small.Insts.Large_engineBaseHeldU32 plan points1 test g
    | base.Ring.Wide =>
      check.sums base.Wide.Insts.Large_engineBaseHeldU64 plan points1 test g
    | base.Ring.Q =>
      check.sums base.Q.Insts.Large_engineBaseHeldU32 plan points1 test g
    | base.Ring.Huge =>
      check.sums base.Wide.Insts.Large_engineBaseHeldU64 plan points1 test g

/-- [large_engine::check::{large_engine::check::Prover}::new]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.Prover.new_loop.body
  (t : points.Terms) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool)
  (points1 : Slice base.Data) (me : Std.Usize) (g : Array Std.U8 64#usize)
  (without : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sides : alloc.vec.Vec check.One) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.One)) (alloc.vec.Vec check.One))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sides)
  | some i1 =>
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
        v3 i1
    let b2 := core.option.Option.is_some t1.rows
    if b2
    then
      let o1 ←
        check.One.new
          {
            terms := t,
            nodes := v,
            steps := v1,
            pools := v2,
            last := i,
            tests := v3,
            groups := b,
            values := b1
          } points1 i1 me g without
      let sides1 ← alloc.vec.Vec.push sides o1
      ok (cont (iter1, sides1))
    else ok (cont (iter1, sides))

/-- [large_engine::check::{large_engine::check::Prover}::new]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.Prover.new_loop
  (iter : core.ops.range.Range Std.Usize) (t : points.Terms)
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool)
  (points1 : Slice base.Data) (me : Std.Usize) (g : Array Std.U8 64#usize)
  (without : Std.U64) (sides : alloc.vec.Vec check.One) :
  Result (alloc.vec.Vec check.One)
  := do
  loop
    (fun (iter1, sides1) => check.Prover.new_loop.body t v v1 v2 i v3 b b1
      points1 me g without iter1 sides1)
    (iter, sides)

/-- [large_engine::check::{large_engine::check::Prover}::new]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.Prover.new
  (plan : program.Plan) (points1 : Slice base.Data) (me : Std.Usize)
  (g : Array Std.U8 64#usize) (without : Std.U64) :
  Result check.Prover
  := do
  let i := alloc.vec.Vec.len plan.tests
  let sides := alloc.vec.Vec.with_capacity check.One i
  let i1 := alloc.vec.Vec.len plan.tests
  let sides1 ←
    check.Prover.new_loop { start := 0#usize, «end» := i1 } plan.terms
      plan.nodes plan.steps plan.pools plan.last plan.tests plan.groups
      plan.values points1 me g without sides
  ok { sides := sides1 }

/-- [large_engine::check::{large_engine::check::Prover}::level]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.Prover.level_loop.body
  (plan : program.Plan) (points1 : Slice base.Data) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.One)
  (out : alloc.vec.Vec base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.One) × (alloc.vec.Vec base.Data)) ((alloc.vec.Vec check.One) ×
    (alloc.vec.Vec base.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, out))
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.One) v i
    let i1 ← check.One.levels o1
    if l < i1
    then
      let (o2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          check.One) v i
      let (d, o3) ← check.One.level o2 plan points1 l
      let out1 ← alloc.vec.Vec.push out d
      let v1 := index_mut_back o3
      ok (cont (iter1, v1, out1))
    else ok (cont (iter1, v, out))

/-- [large_engine::check::{large_engine::check::Prover}::level]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.Prover.level_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.One)
  (plan : program.Plan) (points1 : Slice base.Data) (l : Std.Usize)
  (out : alloc.vec.Vec base.Data) :
  Result ((alloc.vec.Vec check.One) × (alloc.vec.Vec base.Data))
  := do
  loop
    (fun (iter1, v1, out1) => check.Prover.level_loop.body plan points1 l iter1
      v1 out1)
    (iter, v, out)

/-- [large_engine::check::{large_engine::check::Prover}::level]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.Prover.level
  (self : check.Prover) (plan : program.Plan) (points1 : Slice base.Data)
  (l : Std.Usize) :
  Result ((alloc.vec.Vec base.Data) × check.Prover)
  := do
  let i := alloc.vec.Vec.len self.sides
  let out := alloc.vec.Vec.with_capacity base.Data i
  let i1 := alloc.vec.Vec.len self.sides
  let (v, out1) ←
    check.Prover.level_loop { start := 0#usize, «end» := i1 } self.sides plan
      points1 l out
  ok (out1, { sides := v })

/-- [large_engine::check::{large_engine::check::Prover}::take_level]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.Prover.take_level_loop.body
  (plan : program.Plan) (points1 : Slice base.Data) (l : Std.Usize)
  (sums : Slice base.Data) (g : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.One)
  («at» : Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.One) × Std.Usize × Bool) ((alloc.vec.Vec check.One) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, good))
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.One) v i
    let i1 ← check.One.levels o1
    if l < i1
    then
      let (o2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          check.One) v i
      let d ← Slice.index_usize sums «at»
      let (b, o3) ← check.One.take_level o2 plan points1 l d g
      let at1 ← «at» + 1#usize
      let v1 := index_mut_back o3
      ok (cont (iter1, v1, at1, good && b))
    else ok (cont (iter1, v, «at», good))

/-- [large_engine::check::{large_engine::check::Prover}::take_level]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.Prover.take_level_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.One)
  (plan : program.Plan) (points1 : Slice base.Data) (l : Std.Usize)
  (sums : Slice base.Data) (g : Array Std.U8 64#usize) («at» : Std.Usize)
  (good : Bool) :
  Result ((alloc.vec.Vec check.One) × Bool)
  := do
  loop
    (fun (iter1, v1, at1, good1) => check.Prover.take_level_loop.body plan
      points1 l sums g iter1 v1 at1 good1)
    (iter, v, «at», good)

/-- [large_engine::check::{large_engine::check::Prover}::take_level]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.Prover.take_level
  (self : check.Prover) (plan : program.Plan) (points1 : Slice base.Data)
  (l : Std.Usize) (sums : Slice base.Data) (g : Array Std.U8 64#usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × check.Prover)
  := do
  let i := alloc.vec.Vec.len self.sides
  let (v, good) ←
    check.Prover.take_level_loop { start := 0#usize, «end» := i } self.sides
      plan points1 l sums g 0#usize true
  if good
  then ok (core.result.Result.Ok (), { sides := v })
  else ok (core.result.Result.Err seed_engine.Abort.Test, { sides := v })

/-- [large_engine::check::{large_engine::check::Prover}::form]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.Prover.form_loop.body
  (t : points.Terms) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool)
  (points1 : Slice base.Data) (g : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (self : check.Prover)
  (out : alloc.vec.Vec base.Data) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.Prover ×
    (alloc.vec.Vec base.Data) × Std.Usize) ((alloc.vec.Vec base.Data) ×
    check.Prover))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i1 =>
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
        v3 i1
    let b2 := core.option.Option.is_none t1.rows
    if b2
    then
      let d ←
        check.sums_of
          {
            terms := t,
            nodes := v,
            steps := v1,
            pools := v2,
            last := i,
            tests := v3,
            groups := b,
            values := b1
          } points1 i1 g
      let out1 ← alloc.vec.Vec.push out d
      ok (cont (iter1, self, out1, «at»))
    else
      let (o1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          check.One) self.sides «at»
      let (d, o2) ←
        check.One.form o1
          {
            terms := t,
            nodes := v,
            steps := v1,
            pools := v2,
            last := i,
            tests := v3,
            groups := b,
            values := b1
          } points1 g
      let out1 ← alloc.vec.Vec.push out d
      let at1 ← «at» + 1#usize
      let v4 := index_mut_back o2
      ok (cont (iter1, { sides := v4 }, out1, at1))

/-- [large_engine::check::{large_engine::check::Prover}::form]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.Prover.form_loop
  (iter : core.ops.range.Range Std.Usize) (self : check.Prover)
  (t : points.Terms) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool)
  (points1 : Slice base.Data) (g : Array Std.U8 64#usize)
  (out : alloc.vec.Vec base.Data) («at» : Std.Usize) :
  Result ((alloc.vec.Vec base.Data) × check.Prover)
  := do
  loop
    (fun (iter1, self1, out1, at1) => check.Prover.form_loop.body t v v1 v2 i
      v3 b b1 points1 g iter1 self1 out1 at1)
    (iter, self, out, «at»)

/-- [large_engine::check::{large_engine::check::Prover}::form]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.Prover.form
  (self : check.Prover) (plan : program.Plan) (points1 : Slice base.Data)
  (g : Array Std.U8 64#usize) :
  Result ((alloc.vec.Vec base.Data) × check.Prover)
  := do
  let i := alloc.vec.Vec.len plan.tests
  let out := alloc.vec.Vec.with_capacity base.Data i
  let i1 := alloc.vec.Vec.len plan.tests
  check.Prover.form_loop { start := 0#usize, «end» := i1 } self plan.terms
    plan.nodes plan.steps plan.pools plan.last plan.tests plan.groups
    plan.values points1 g out 0#usize

/-- [large_engine::check::{large_engine::check::Prover}::open]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.Prover.open_loop.body
  (v : alloc.vec.Vec check.One) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    base.Data)) (alloc.vec.Vec base.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.One) v i
    let d ← check.One.open o1
    let out1 ← alloc.vec.Vec.push out d
    ok (cont (iter1, out1))

/-- [large_engine::check::{large_engine::check::Prover}::open]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.Prover.open_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.One)
  (out : alloc.vec.Vec base.Data) :
  Result (alloc.vec.Vec base.Data)
  := do
  loop
    (fun (iter1, out1) => check.Prover.open_loop.body v iter1 out1)
    (iter, out)

/-- [large_engine::check::{large_engine::check::Prover}::open]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.Prover.open
  (self : check.Prover) (p : program.Plan) :
  Result (alloc.vec.Vec base.Data)
  := do
  let i := alloc.vec.Vec.len self.sides
  let out := alloc.vec.Vec.with_capacity base.Data i
  let i1 := alloc.vec.Vec.len self.sides
  check.Prover.open_loop { start := 0#usize, «end» := i1 } self.sides out

/-- [large_engine::check::{large_engine::check::Prover}::blind]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.Prover.blind_loop.body
  (plan : program.Plan) (points1 : Slice base.Data) (slots : Slice base.Data)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.One)
  (out : alloc.vec.Vec base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.One) × (alloc.vec.Vec base.Data)) ((alloc.vec.Vec check.One) ×
    (alloc.vec.Vec base.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, out))
  | some i =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice check.One)
        v i
    let d ← Slice.index_usize slots i
    let (d1, o2) ← check.One.blind o1 plan points1 d
    let out1 ← alloc.vec.Vec.push out d1
    let v1 := index_mut_back o2
    ok (cont (iter1, v1, out1))

/-- [large_engine::check::{large_engine::check::Prover}::blind]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.Prover.blind_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.One)
  (plan : program.Plan) (points1 : Slice base.Data) (slots : Slice base.Data)
  (out : alloc.vec.Vec base.Data) :
  Result ((alloc.vec.Vec check.One) × (alloc.vec.Vec base.Data))
  := do
  loop
    (fun (iter1, v1, out1) => check.Prover.blind_loop.body plan points1 slots
      iter1 v1 out1)
    (iter, v, out)

/-- [large_engine::check::{large_engine::check::Prover}::blind]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.Prover.blind
  (self : check.Prover) (plan : program.Plan) (points1 : Slice base.Data)
  (slots : Slice base.Data) :
  Result ((alloc.vec.Vec base.Data) × check.Prover)
  := do
  let i := alloc.vec.Vec.len self.sides
  let out := alloc.vec.Vec.with_capacity base.Data i
  let i1 := alloc.vec.Vec.len self.sides
  let (v, out1) ←
    check.Prover.blind_loop { start := 0#usize, «end» := i1 } self.sides plan
      points1 slots out
  ok (out1, { sides := v })

/-- [large_engine::check::{large_engine::check::Prover}::passes]: loop body 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.large_engine.check.Prover.passes_loop.body
  (v : alloc.vec.Vec check.One) (values : Slice base.Data)
  (e : Slice base.Data) (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.One) v i
    let d ← Slice.index_usize values i
    let d1 ← Slice.index_usize e i
    let b ← check.One.passes o1 d d1
    ok (cont (iter1, good && b))

/-- [large_engine::check::{large_engine::check::Prover}::passes]: loop 0:
    Source: 'large-engine/src/check.rs' -/
@[rust_loop]
def _root_.large_engine.check.Prover.passes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.One)
  (values : Slice base.Data) (e : Slice base.Data) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => check.Prover.passes_loop.body v values e iter1
      good1)
    (iter, good)

/-- [large_engine::check::{large_engine::check::Prover}::passes]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.Prover.passes
  (self : check.Prover) (p : program.Plan) (values : Slice base.Data)
  (e : Slice base.Data) :
  Result Bool
  := do
  let i := Slice.len values
  let i1 := alloc.vec.Vec.len self.sides
  let good : Bool ←
    if i = i1
    then let i2 := Slice.len e
         let i3 := Slice.len values
         ok (i2 = i3)
    else ok false
  let i2 ← if good
           then ok (alloc.vec.Vec.len self.sides)
           else ok 0#usize
  check.Prover.passes_loop { start := 0#usize, «end» := i2 } self.sides values
    e good

end large_engine
