-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.IsqrtWords
import Rust.YedomaEngine.Funs.AllocSrcVecMod
import Rust.YedomaEngine.Funs.Deal
import Rust.YedomaEngine.Funs.Gates
import Rust.YedomaEngine.Funs.Sealed
import Rust.YedomaEngine.Funs.SeedEngineSrcProgram
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::layout::number]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.number_loop.body
  {S : Type} (signShownInst : sign.Shown S) («from» : S)
  (digits : Slice seed_engine.program.Public) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ← Slice.index_usize digits i
    let s ← signShownInst.bits «from» p
    let i1 ← lane / 64#usize
    let i2 ← Slice.index_usize s i1
    let i3 ← lane % 64#usize
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u64)
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i6 <<< i
    let out1 ← lift (out ||| i7)
    ok (cont (iter1, out1))

/-- [yedoma::layout::number]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.number_loop
  {S : Type} (signShownInst : sign.Shown S)
  (iter : core.ops.range.Range Std.Usize) («from» : S)
  (digits : Slice seed_engine.program.Public) (lane : Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => layout.number_loop.body signShownInst «from» digits
      lane iter1 out1)
    (iter, out)

/-- [yedoma::layout::number]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.number
  {S : Type} (signShownInst : sign.Shown S) («from» : S)
  (digits : Slice seed_engine.program.Public) (lane : Std.Usize) :
  Result Std.U32
  := do
  let i := Slice.len digits
  layout.number_loop signShownInst { start := 0#usize, «end» := i } «from»
    digits lane 0#u32

/-- [yedoma::layout::rounded]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.rounded
  (p : profile.Profile) (count1 : Std.Usize) (a : Std.Usize) (n : Std.Usize) :
  Result Std.Usize
  := do
  let i ← core.num.Usize.div_ceil profile.LOW p.slots
  let i1 ← n / i
  let (first, len) ← profile.Profile.top p i1
  let i2 ← count1 * first
  let i3 ← a * len
  let i4 ← i2 + i3
  let i5 ← i4 + n
  i5 - first

/-- [yedoma::layout::product]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.product
  (a : seed_engine.program.Wire) (b : seed_engine.program.Wire) :
  Result seed_engine.program.Form
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (a, b) ] : Array
      (seed_engine.program.Wire × seed_engine.program.Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok { products := ret, linear := none, star := none }

/-- [yedoma::layout::raise]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.raise_loop.body
  («have» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : gates.Builder) (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (gates.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out))
  | some i =>
    let i1 ← «have» - 1#usize
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) out i1
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) out i
    let form ← layout.product w w1
    let (w2, p) ←
      seed_engine.program.Program.keep c.program form c.preparers 0#usize
    let out1 ← alloc.vec.Vec.push out w2
    ok (cont (iter1, { c with program := p }, out1))

/-- [yedoma::layout::raise]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.raise_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (out : alloc.vec.Vec seed_engine.program.Wire) («have» : Std.Usize) :
  Result (gates.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, out1) => layout.raise_loop.body «have» iter1 c1 out1)
    (iter, c, out)

/-- [yedoma::layout::raise]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.raise
  (c : gates.Builder) (out : alloc.vec.Vec seed_engine.program.Wire)
  (most : Std.Usize) :
  Result (gates.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  let «have» := alloc.vec.Vec.len out
  let i ← most - «have»
  let i1 ← if «have» < i
           then ok «have»
           else most - «have»
  layout.raise_loop { start := 0#usize, «end» := i1 } c out «have»

/-- [yedoma::layout::powers]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.powers_loop.body
  (bits : Std.Usize) (c : gates.Builder)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow (gates.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)) ((alloc.vec.Vec seed_engine.program.Wire) ×
    gates.Builder))
  := do
  let i := alloc.vec.Vec.len out
  let i1 ← i + 1#usize
  let i2 ← 1#usize <<< bits
  if i1 < i2
  then
    let i3 ← 1#usize <<< bits
    let i4 ← i3 - 1#usize
    let (c1, out1) ← layout.raise c out i4
    ok (cont (c1, out1))
  else ok (done (out, c))

/-- [yedoma::layout::powers]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.powers_loop
  (c : gates.Builder) (bits : Std.Usize)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × gates.Builder)
  := do
  loop
    (fun (c1, out1) => layout.powers_loop.body bits c1 out1)
    (c, out)

/-- [yedoma::layout::powers]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.powers
  (c : gates.Builder) (bits : Std.Usize) (count1 : Std.Usize)
  (ready : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × gates.Builder)
  := do
  if count1 = 0#usize
  then ok (alloc.vec.Vec.new seed_engine.program.Wire, c)
  else
    let (w, p) ←
      seed_engine.program.Program.given c.program
        seed_engine.program.Ring.Short count1 ready 0#u32
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ w ] : Array
        seed_engine.program.Wire 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    layout.powers_loop { c with program := p } bits ret

/-- [yedoma::layout::all_powers]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.all_powers_loop.body
  (counts : Slice (Array Std.Usize 3#usize)) (ready : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire)
  3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize)))
    ((alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize)) ×
    gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some r =>
    let c1 ← gates.Builder.turn_to c r
    let a ← Slice.index_usize counts r
    let i ← Array.index_usize a 0#usize
    let (four, c2) ← layout.powers c1 4#usize i ready
    let a1 ← Slice.index_usize counts r
    let i1 ← Array.index_usize a1 1#usize
    let (five, c3) ← layout.powers c2 5#usize i1 ready
    let a2 ← Slice.index_usize counts r
    let i2 ← Array.index_usize a2 2#usize
    let (six, c4) ← layout.powers c3 6#usize i2 ready
    let out1 ←
      alloc.vec.Vec.push out (Array.make 3#usize [ four, five, six ] : Array
        (alloc.vec.Vec seed_engine.program.Wire) 3#usize)
    ok (cont (iter1, c4, out1))

/-- [yedoma::layout::all_powers]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.all_powers_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (counts : Slice (Array Std.Usize 3#usize)) (ready : Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire)
  3#usize)) :
  Result ((alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire)
    3#usize)) × gates.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => layout.all_powers_loop.body counts ready iter1 c1
      out1)
    (iter, c, out)

/-- [yedoma::layout::all_powers]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.all_powers
  (c : gates.Builder) (counts : Slice (Array Std.Usize 3#usize))
  (ready : Std.Usize) :
  Result ((alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire)
    3#usize)) × gates.Builder)
  := do
  let i := Slice.len counts
  layout.all_powers_loop { start := 0#usize, «end» := i } c counts ready
    (alloc.vec.Vec.new (Array (alloc.vec.Vec seed_engine.program.Wire)
    3#usize))

/-- [yedoma::layout::pick_each]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.pick_each_loop.body
  (all : Slice seed_engine.program.Wire) («by» : seed_engine.program.Picks)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) ((alloc.vec.Vec
    seed_engine.program.Wire) × gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let w ← Slice.index_usize all i
    let s ← lift (Array.to_slice (Array.make 1#usize [ w ]))
    let (w1, p) ← seed_engine.program.Program.pick c.program s «by»
    let out1 ← alloc.vec.Vec.push out w1
    ok (cont (iter1, { c with program := p }, out1))

/-- [yedoma::layout::pick_each]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.pick_each_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (all : Slice seed_engine.program.Wire) («by» : seed_engine.program.Picks)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × gates.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => layout.pick_each_loop.body all «by» iter1 c1
      out1)
    (iter, c, out)

/-- [yedoma::layout::pick_each]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.pick_each
  (c : gates.Builder) (all : Slice seed_engine.program.Wire)
  («by» : seed_engine.program.Picks) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × gates.Builder)
  := do
  let i := Slice.len all
  layout.pick_each_loop { start := 0#usize, «end» := i } c all «by»
    (alloc.vec.Vec.new seed_engine.program.Wire)

/-- [yedoma::layout::sorted_lanes]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.sorted_lanes_loop.body
  (p : profile.Profile) (count1 : Std.Usize) (shape : profile.Shape)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← i / profile.LOW
    let n ← i % profile.LOW
    let i1 ← layout.rounded p count1 a n
    let i2 ← sort.lane shape count1 n a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i2
    let i3 ← lift (UScalar.cast .U32 i1)
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [yedoma::layout::sorted_lanes]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.sorted_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (count1 : Std.Usize) (shape : profile.Shape) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => layout.sorted_lanes_loop.body p count1 shape iter1
      out1)
    (iter, out)

/-- [yedoma::layout::sorted_lanes]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.sorted_lanes
  (p : profile.Profile) (count1 : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let shape ← profile.Kind.shape profile.Kind.Low
  let i ← count1 * profile.LOW
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 ← count1 * profile.LOW
  layout.sorted_lanes_loop { start := 0#usize, «end» := i1 } p count1 shape out

/-- [yedoma::layout::top_runs]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.top_runs_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s1 =>
    let (first, len) ←
      profile.Profile.top
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } s1
    let i6 ← count1 * first
    let i7 ← count1 * len
    let out1 ← alloc.vec.Vec.push out (i6, i7)
    ok (cont (iter1, out1))

/-- [yedoma::layout::top_runs]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.top_runs_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (s : sealed.Seals) (count1 : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => layout.top_runs_loop.body i i1 i2 i3 i4 i5 b b1 b2 s
      count1 iter1 out1)
    (iter, out)

/-- [yedoma::layout::top_runs]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.top_runs
  (p : profile.Profile) (count1 : Std.Usize) (lanes : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let out ←
    layout.top_runs_loop { start := 0#usize, «end» := p.slots } p.n p.f 
      p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals count1
      (alloc.vec.Vec.new (Std.Usize × Std.Usize))
  let i ← count1 * profile.LOW
  if lanes > i
  then
    let i1 ← count1 * profile.LOW
    let i2 ← count1 * profile.LOW
    let i3 ← lanes - i2
    alloc.vec.Vec.push out (i1, i3)
  else ok out

/-- [yedoma::layout::round]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.round
  (c : gates.Builder) (d : deal.Dealing) (p : profile.Profile)
  (r : layout.Rounding) (count1 : Std.Usize) :
  Result ((seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire))
    × gates.Builder × layout.Rounding)
  := do
  let (words, c1) ← deal.Dealing.words d c r.lines
  let i ← deal.Lines.count r.lines
  let v ← layout.top_runs p count1 i
  let c2 ← profile.Profile.code p
  let s := alloc.vec.Vec.deref words
  let (made, c3) ←
    lines.rounding gates.Builder.Insts.YedomaGatesGatesWirePublic
      { c1 with runs := v } c2 s
  let (v1, v2) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec
      seed_engine.program.Wire)) c3.tops
  let v3 ← layout.sorted_lanes p count1
  let («by», c4) ← gates.Builder.fixed { c3 with tops := v2 } v3
  let s1 := alloc.vec.Vec.deref made.payload
  let (payload, c5) ← layout.pick_each c4 s1 «by»
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ made.flag ]))
  let (w, p1) ← seed_engine.program.Program.pick c5.program s2 «by»
  ok ((w, payload), { c5 with program := p1 }, { r with tops := v1 })

/-- [yedoma::layout::rounds_in]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.rounds_in
  (c : gates.Builder) (d : deal.Dealing) (p : profile.Profile)
  (l : layout.Slot) (count1 : Std.Usize)
  (near : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) :
  Result (gates.Builder × layout.Slot × (alloc.vec.Vec
    (seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire))))
  := do
  match l.rounding with
  | none => ok (c, l, near)
  | some r =>
    let (p1, c1, r1) ← layout.round c d p r count1
    let near1 ← alloc.vec.Vec.push near p1
    ok (c1, { l with rounding := (some r1) }, near1)

/-- [yedoma::layout::served]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.served_loop.body
  (mask_of : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize mask_of i
    let i2 ← lift (UScalar.cast .Usize i1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i2
    let i3 ← lift (UScalar.cast .U32 i)
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [yedoma::layout::served]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.served_loop
  (iter : core.ops.range.Range Std.Usize) (mask_of : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => layout.served_loop.body mask_of iter1 out1)
    (iter, out)

/-- [yedoma::layout::served]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.served
  (mask_of : Slice Std.U32) (lines1 : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ←
    alloc.vec.from_elem core.clone.CloneU32 seed_engine.program.NONE lines1
  let i := Slice.len mask_of
  layout.served_loop { start := 0#usize, «end» := i } mask_of out

/-- [yedoma::layout::column]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.column_loop.body
  (payloads : Slice (alloc.vec.Vec seed_engine.program.Wire)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.program.Wire)) (alloc.vec.Vec seed_engine.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let v ← Slice.index_usize payloads g
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, out1))

/-- [yedoma::layout::column]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.column_loop
  (iter : core.ops.range.Range Std.Usize)
  (payloads : Slice (alloc.vec.Vec seed_engine.program.Wire)) (i : Std.Usize)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (alloc.vec.Vec seed_engine.program.Wire)
  := do
  loop
    (fun (iter1, out1) => layout.column_loop.body payloads i iter1 out1)
    (iter, out)

/-- [yedoma::layout::column]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.column
  (payloads : Slice (alloc.vec.Vec seed_engine.program.Wire)) (i : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.program.Wire)
  := do
  let i1 := Slice.len payloads
  layout.column_loop { start := 0#usize, «end» := i1 } payloads i
    (alloc.vec.Vec.new seed_engine.program.Wire)

/-- [yedoma::layout::masked]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.masked_loop.body
  (payloads : Slice (alloc.vec.Vec seed_engine.program.Wire))
  (there : seed_engine.program.Picks) (iter : core.ops.range.Range Std.Usize)
  (c : gates.Builder) (payload : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (gates.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, payload))
  | some i =>
    let v ← layout.column payloads i
    let s := alloc.vec.Vec.deref v
    let (w, p) ← seed_engine.program.Program.pick c.program s there
    let payload1 ← alloc.vec.Vec.push payload w
    ok (cont (iter1, { c with program := p }, payload1))

/-- [yedoma::layout::masked]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.masked_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (payloads : Slice (alloc.vec.Vec seed_engine.program.Wire))
  (there : seed_engine.program.Picks)
  (payload : alloc.vec.Vec seed_engine.program.Wire) :
  Result (gates.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, payload1) => layout.masked_loop.body payloads there iter1
      c1 payload1)
    (iter, c, payload)

/-- [yedoma::layout::masked]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.masked
  (c : gates.Builder) (d : deal.Dealing) (p : profile.Profile)
  (l : layout.Slot) (payloads : Slice (alloc.vec.Vec seed_engine.program.Wire))
  :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × gates.Builder)
  := do
  let s := alloc.vec.Vec.deref l.mask_of
  let i ← deal.Lines.count l.masks
  let v ← layout.served s i
  let (there, c1) ← gates.Builder.fixed c v
  let (c2, payload) ←
    layout.masked_loop { start := 0#usize, «end» := 11#usize } c1 payloads
      there (alloc.vec.Vec.new seed_engine.program.Wire)
  let (words, c3) ← deal.Dealing.words d c2 l.masks
  let c4 ← profile.Profile.code p
  let s1 := alloc.vec.Vec.deref words
  let s2 := alloc.vec.Vec.deref payload
  let (folded, c5) ←
    lines.mask gates.Builder.Insts.YedomaGatesGatesWirePublic c3 c4 s1 s2
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 l.mask_of
  let (here, c6) ← gates.Builder.fixed c5 v1
  let s3 := alloc.vec.Vec.deref folded
  layout.pick_each c6 s3 here

/-- [yedoma::layout::outputs]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.outputs_loop.body
  (all : Slice seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder)
    gates.Builder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let w ← Slice.index_usize all i
    let p ← seed_engine.program.Program.output c.program w
    ok (cont (iter1, { c with program := p }))

/-- [yedoma::layout::outputs]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.outputs_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (all : Slice seed_engine.program.Wire) :
  Result gates.Builder
  := do
  loop
    (fun (iter1, c1) => layout.outputs_loop.body all iter1 c1)
    (iter, c)

/-- [yedoma::layout::outputs]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.outputs
  (c : gates.Builder) (all : Slice seed_engine.program.Wire) :
  Result gates.Builder
  := do
  let i := Slice.len all
  layout.outputs_loop { start := 0#usize, «end» := i } c all

/-- [yedoma::layout::thetas]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.thetas_loop.body
  (place : Slice seed_engine.program.Wire) (v : Slice seed_engine.program.Wire)
  («have» : seed_engine.program.Public) (bare : Bool)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (out : alloc.vec.Vec seed_engine.program.Public) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Public)) ((alloc.vec.Vec
    seed_engine.program.Public) × gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let bit ← Slice.index_usize place i
    let (c1, bit1) ←
      if bare
      then ok (c, bit)
      else
        do
        let (bit2, c2) ←
          gates.Builder.Insts.YedomaGatesGatesWirePublic.and c bit «have»
        ok (c2, bit2)
    let w ← Slice.index_usize v i
    let (sum, c2) ←
      gates.Builder.Insts.YedomaGatesGatesWirePublic.xor c1 bit1 w
    let (p, c3) ←
      gates.Builder.Insts.YedomaGatesGatesWirePublic.open c2 sum 0#usize
    let out1 ← alloc.vec.Vec.push out p
    ok (cont (iter1, c3, out1))

/-- [yedoma::layout::thetas]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.thetas_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (place : Slice seed_engine.program.Wire) (v : Slice seed_engine.program.Wire)
  («have» : seed_engine.program.Public) (bare : Bool)
  (out : alloc.vec.Vec seed_engine.program.Public) :
  Result ((alloc.vec.Vec seed_engine.program.Public) × gates.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => layout.thetas_loop.body place v «have» bare iter1
      c1 out1)
    (iter, c, out)

/-- [yedoma::layout::thetas]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.thetas
  (c : gates.Builder) (place : Slice seed_engine.program.Wire)
  (v : Slice seed_engine.program.Wire) («have» : seed_engine.program.Public)
  (bare : Bool) :
  Result ((alloc.vec.Vec seed_engine.program.Public) × gates.Builder)
  := do
  let i := Slice.len place
  layout.thetas_loop { start := 0#usize, «end» := i } c place v «have» bare
    (alloc.vec.Vec.new seed_engine.program.Public)

/-- [yedoma::layout::{yedoma::layout::Sort}::lanes]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.Sort.lanes (self : layout.Sort) : Result Std.Usize := do
  let s ← profile.Kind.shape self.kind
  s.slots * self.count

/-- [yedoma::layout::sorted]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.sorted
  (c : gates.Builder) (sort1 : layout.Sort)
  (near : (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) (v : Slice seed_engine.program.Wire)
  (bare : Bool) :
  Result (((alloc.vec.Vec seed_engine.program.Wire) × seed_engine.program.Wire)
    × gates.Builder × layout.Sort)
  := do
  let (w, v1) := near
  let s := alloc.vec.Vec.deref v1
  let (made, c1) ←
    sort.sort gates.Builder.Insts.YedomaGatesGatesWirePublic c sort1.kind
      sort1.count w s
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Digits)
      sort1.digits 0#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.program.Wire) made.payload { «end» := 9#usize }
  let payload ←
    alloc.slice.Slice.to_vec seed_engine.program.Wire.Insts.CoreCloneClone s1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.program.Wire) made.place { «end» := d.bits }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.program.Wire) v { «end» := d.bits }
  let d1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Digits)
      sort1.digits 0#usize
  let (v2, c2) ← layout.thetas c1 s2 s3 d1.have bare
  let (d2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      layout.Digits) sort1.digits 0#usize
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.program.Wire) made.place { start := d.bits }
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.program.Wire)
      v { start := d.bits }
  let v3 := index_mut_back { d2 with theta := v2 }
  let d3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Digits)
      v3 1#usize
  let (v4, c3) ← layout.thetas c2 s4 s5 d3.have bare
  let (d4, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      layout.Digits) v3 1#usize
  let b ←
    core.cmp.PartialEq.ne.trait_default profile.Kind.Insts.CoreCmpPartialEqKind
      sort1.kind profile.Kind.Low
  let (c4, v5, payload1) ←
    if b
    then
      do
      let v6 := index_mut_back1 { d4 with theta := v4 }
      let i ← layout.Sort.lanes { sort1 with digits := v6 }
      let (zeros, c5) ←
        gates.Builder.Insts.YedomaGatesGatesWirePublic.zeros c3 i
      let (w1, c6) ←
        gates.Builder.Insts.YedomaGatesGatesWirePublic.not c5 zeros
      let payload2 ← alloc.vec.Vec.push payload w1
      ok (c6, v6, payload2)
    else let v6 := index_mut_back1 { d4 with theta := v4 }
         ok (c3, v6, payload)
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.program.Wire) made.payload { start := 9#usize }
  let payload2 ←
    alloc.vec.Vec.extend_from_slice
      seed_engine.program.Wire.Insts.CoreCloneClone payload1 s6
  let p ← seed_engine.program.Program.output c4.program made.lambda
  ok ((payload2, made.live), { c4 with program := p },
    { sort1 with digits := v5, lambda := (some made.lambda) })

/-- [yedoma::layout::slots]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.slots_loop.body
  (near : Slice (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire)))
  (v : Slice (alloc.vec.Vec seed_engine.program.Wire)) (bare : Bool)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (v1 : alloc.vec.Vec layout.Sort)
  (payloads : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (live : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec layout.Sort) × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire)) × (alloc.vec.Vec (seed_engine.program.Wire ×
    Std.Usize × Std.Usize))) (gates.Builder × (alloc.vec.Vec layout.Sort) ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, v1, payloads, live))
  | some g =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        layout.Sort) v1 g
    let p ← Slice.index_usize near g
    let v2 ← Slice.index_usize v g
    let s1 := alloc.vec.Vec.deref v2
    let ((payload, alive), c1, s2) ← layout.sorted c s p s1 bare
    let payloads1 ← alloc.vec.Vec.push payloads payload
    let v3 := index_mut_back s2
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort)
        v3 g
    let i ← layout.Sort.lanes s3
    let live1 ← alloc.vec.Vec.push live (alive, 0#usize, i)
    ok (cont (iter1, c1, v3, payloads1, live1))

/-- [yedoma::layout::slots]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.slots_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (v : alloc.vec.Vec layout.Sort)
  (near : Slice (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire)))
  (v1 : Slice (alloc.vec.Vec seed_engine.program.Wire)) (bare : Bool)
  (payloads : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (live : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (gates.Builder × (alloc.vec.Vec layout.Sort) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.program.Wire)) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize)))
  := do
  loop
    (fun (iter1, c1, v2, payloads1, live1) => layout.slots_loop.body near v1
      bare iter1 c1 v2 payloads1 live1)
    (iter, c, v, payloads, live)

/-- [yedoma::layout::slots]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.slots
  (c : gates.Builder) (d : deal.Dealing) (p : profile.Profile)
  (l : layout.Slot)
  (near : Slice (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire)))
  (v : Slice (alloc.vec.Vec seed_engine.program.Wire)) (bare : Bool) :
  Result (gates.Builder × layout.Slot)
  := do
  let i := alloc.vec.Vec.len l.sorts
  let (c1, v1, payloads, live) ←
    layout.slots_loop { start := 0#usize, «end» := i } c l.sorts near v bare
      (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.program.Wire))
      (alloc.vec.Vec.new (seed_engine.program.Wire × Std.Usize × Std.Usize))
  let s := alloc.vec.Vec.deref payloads
  let (n, c2) ← layout.masked c1 d p { l with sorts := v1 } s
  let s1 := alloc.vec.Vec.deref live
  let (live1, c3) ← gates.Builder.Insts.YedomaGatesGatesWirePublic.concat c2 s1
  let s2 := alloc.vec.Vec.deref n
  let ((high, low), c4) ←
    sort.tables gates.Builder.Insts.YedomaGatesGatesWirePublic c3 s2 live1
  let s3 := alloc.vec.Vec.deref high
  let c5 ← layout.outputs c4 s3
  let s4 := alloc.vec.Vec.deref low
  let c6 ← layout.outputs c5 s4
  ok (c6, { l with sorts := v1, high, low })

/-- [yedoma::layout::share]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.share
  (p : profile.Profile) (count1 : Std.Usize) (s : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let each ← core.num.Usize.div_ceil count1 p.slots
  let i ← each * s
  let first ← if i < count1
              then each * s
              else ok count1
  let i1 ← first + each
  if i1 < count1
  then ok (first, each)
  else let each1 ← count1 - first
       ok (first, each1)

/-- [yedoma::layout::slot_steps]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.slot_steps
  (c : gates.Builder) (d : deal.Dealing) (p : (profile.Profile × items.Order))
  (p1 : (Std.Usize × layout.Slot))
  (p2 : ((alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) × (Slice (alloc.vec.Vec
  seed_engine.program.Wire)))) (bare : Bool) :
  Result (gates.Builder × layout.Slot × (alloc.vec.Vec
    (seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire))))
  := do
  let (p3, order) := p
  let (s, l) := p1
  let (near, bits) := p2
  let c1 ← gates.Builder.turn_to c s
  let i := alloc.vec.Vec.len order.attempts
  let (_, i1) ← layout.share p3 i s
  let (c2, l1, near1) ← layout.rounds_in c1 d p3 l i1 near
  let s1 := alloc.vec.Vec.deref near1
  let (c3, l2) ← layout.slots c2 d p3 l1 s1 bits bare
  ok (c3, l2, near1)

/-- [yedoma::layout::{yedoma::layout::Sort}::short_slot]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.Sort.short_slot
  (self : layout.Sort) (p : profile.Profile) (order : items.Order)
  (lane : Std.Usize) :
  Result Std.Usize
  := do
  let i ← lane % self.count
  let i1 ← self.first + i
  let i2 ← items.Order.index order self.kind i1
  let i3 ← lane / self.count
  profile.Profile.short_slot p i2 i3

/-- [yedoma::layout::numbered]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.numbered_loop.body
  (p : profile.Profile) (order : items.Order) (sort1 : layout.Sort)
  (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (counts : Slice (Array Std.Usize 3#usize)) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    Std.Usize 3#usize)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize)
    × (Slice (Array Std.Usize 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, counts))
  | some lane =>
    let r ← layout.Sort.short_slot sort1 p order lane
    let i ← bits - 4#usize
    let a ← Slice.index_usize counts r
    let i1 ← Array.index_usize a i
    let out1 ← alloc.vec.Vec.push out i1
    let i2 ← bits - 4#usize
    let a1 ← Slice.index_usize counts r
    let i3 ← Array.index_usize a1 i2
    let i4 ← i3 + 1#usize
    let (a2, index_mut_back) ← Slice.index_mut_usize counts r
    let a3 ← Array.update a2 i2 i4
    let s := index_mut_back a3
    ok (cont (iter1, s, out1))

/-- [yedoma::layout::numbered]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.numbered_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (order : items.Order) (sort1 : layout.Sort) (bits : Std.Usize)
  (counts : Slice (Array Std.Usize 3#usize)) (out : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (Slice (Array Std.Usize 3#usize)))
  := do
  loop
    (fun (iter1, counts1, out1) => layout.numbered_loop.body p order sort1 bits
      iter1 counts1 out1)
    (iter, counts, out)

/-- [yedoma::layout::numbered]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.numbered
  (p : profile.Profile) (order : items.Order) (sort1 : layout.Sort)
  (bits : Std.Usize) (counts : Slice (Array Std.Usize 3#usize)) :
  Result ((alloc.vec.Vec Std.Usize) × (Slice (Array Std.Usize 3#usize)))
  := do
  let i ← layout.Sort.lanes sort1
  layout.numbered_loop { start := 0#usize, «end» := i } p order sort1 bits
    counts (alloc.vec.Vec.new Std.Usize)

/-- [yedoma::layout::number_all]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.number_all_loop.body
  (p : profile.Profile) (order : items.Order)
  (iter : core.ops.range.Range Std.Usize) (sorts : Slice layout.Sort)
  (counts : Slice (Array Std.Usize 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice layout.Sort) ×
    (Slice (Array Std.Usize 3#usize))) ((Slice layout.Sort) × (Slice (Array
    Std.Usize 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sorts, counts))
  | some i =>
    let i1 ← i / 2#usize
    let s ← Slice.index_usize sorts i1
    let i2 ← i / 2#usize
    let s1 ← Slice.index_usize sorts i2
    let i3 ← i % 2#usize
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Digits)
        s1.digits i3
    let («at», counts1) ← layout.numbered p order s d.bits counts
    let i4 ← i / 2#usize
    let (s2, index_mut_back) ← Slice.index_mut_usize sorts i4
    let i5 ← i % 2#usize
    let (d1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        layout.Digits) s2.digits i5
    let v := index_mut_back1 { d1 with «at» }
    let s3 := index_mut_back { s2 with digits := v }
    ok (cont (iter1, s3, counts1))

/-- [yedoma::layout::number_all]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.number_all_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (order : items.Order) (sorts : Slice layout.Sort)
  (counts : Slice (Array Std.Usize 3#usize)) :
  Result ((Slice layout.Sort) × (Slice (Array Std.Usize 3#usize)))
  := do
  loop
    (fun (iter1, sorts1, counts1) => layout.number_all_loop.body p order iter1
      sorts1 counts1)
    (iter, sorts, counts)

/-- [yedoma::layout::number_all]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.number_all
  (p : profile.Profile) (order : items.Order) (sorts : Slice layout.Sort)
  (counts : Slice (Array Std.Usize 3#usize)) :
  Result ((Slice layout.Sort) × (Slice (Array Std.Usize 3#usize)))
  := do
  let i := Slice.len sorts
  let i1 ← 2#usize * i
  layout.number_all_loop { start := 0#usize, «end» := i1 } p order sorts counts

/-- [yedoma::layout::all_slots]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.all_slots_loop.body
  (d : deal.Dealing) (bare : Bool) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (s : sealed.Seals) (order : items.Order)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (all : Slice (Std.Usize × layout.Slot)) (drawn : layout.Drawn)
  (counts : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (Slice (Std.Usize × layout.Slot)) × layout.Drawn × (alloc.vec.Vec (Array
    Std.Usize 3#usize))) ((alloc.vec.Vec (Array Std.Usize 3#usize)) ×
    gates.Builder × (Slice (Std.Usize × layout.Slot))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (counts, c, all))
  | some i6 =>
    let (i7, _) ← Slice.index_usize all i6
    let ((i8, s1), index_mut_back) ← Slice.index_mut_usize all i6
    let (v, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
        seed_engine.program.Wire)))) drawn.near i6
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec seed_engine.program.Wire))) drawn.bits i6
    let s2 := alloc.vec.Vec.deref v1
    let (c1, s3, v2) ←
      layout.slot_steps c d
        ({
           n := i,
           f := i1,
           m := i2,
           t := i3,
           approvers := i4,
           slots := i5,
           fixed := b,
           flat := b1,
           approval := b2,
           seals := s
         }, order) (i7, s1) (v, s2) bare
    let all1 := index_mut_back (i8, s3)
    let ((i9, s4), index_mut_back2) ← Slice.index_mut_usize all1 i6
    let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s4.sorts)
    let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut counts)
    let (s7, s8) ←
      layout.number_all
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } order s5 s6
    let counts1 := deref_mut_back1 s8
    let v3 := deref_mut_back s7
    let v4 := index_mut_back1 v2
    let s9 := index_mut_back2 (i9, { s4 with sorts := v3 })
    ok (cont (iter1, c1, s9, { drawn with near := v4 }, counts1))

/-- [yedoma::layout::all_slots]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.all_slots_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (d : deal.Dealing) (all : Slice (Std.Usize × layout.Slot))
  (drawn : layout.Drawn) (bare : Bool) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (s : sealed.Seals) (order : items.Order)
  (counts : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result ((alloc.vec.Vec (Array Std.Usize 3#usize)) × gates.Builder × (Slice
    (Std.Usize × layout.Slot)))
  := do
  loop
    (fun (iter1, c1, all1, drawn1, counts1) => layout.all_slots_loop.body d
      bare i i1 i2 i3 i4 i5 b b1 b2 s order iter1 c1 all1 drawn1 counts1)
    (iter, c, all, drawn, counts)

/-- [yedoma::layout::all_slots]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.all_slots
  (c : gates.Builder) (d : deal.Dealing) (p : (profile.Profile × items.Order))
  (all : Slice (Std.Usize × layout.Slot)) (drawn : layout.Drawn) (bare : Bool)
  :
  Result ((alloc.vec.Vec (Array Std.Usize 3#usize)) × gates.Builder × (Slice
    (Std.Usize × layout.Slot)))
  := do
  let (p1, order) := p
  let a := Array.repeat 3#usize 0#usize
  let counts ←
    alloc.vec.from_elem (core.clone.CloneArray 3#usize core.clone.CloneUsize) a
      p1.slots
  let i := Slice.len all
  layout.all_slots_loop { start := 0#usize, «end» := i } c d all drawn bare
    p1.n p1.f p1.m p1.t p1.approvers p1.slots p1.fixed p1.flat p1.approval
    p1.seals order counts

/-- [yedoma::layout::pieces]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.pieces_loop.body
  (parts : Std.Usize) (size : Std.Usize) (count1 : Std.Usize)
  (ready : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : gates.Builder)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public)))
    ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public)) ×
    gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some k =>
    let i ← k + 1#usize
    let i1 ← count1 * i
    let i2 ← i1 / parts
    let i3 ← count1 * k
    let i4 ← i3 / parts
    let i5 ← i2 - i4
    let (form, p) ←
      seed_engine.program.Program.given c.program
        seed_engine.program.Ring.Residue i5 ready 0#u32
    let f ← seed_engine.program.Form.impl.linear form
    let i6 ← profile.panel c.preparers k size
    let (p1, p2) ← seed_engine.program.Program.open p f i6 0#usize
    let out1 ← alloc.vec.Vec.push out (form, p1)
    ok (cont (iter1, { c with program := p2 }, out1))

/-- [yedoma::layout::pieces]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.pieces_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (parts : Std.Usize) (size : Std.Usize) (count1 : Std.Usize)
  (ready : Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  :
  Result ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × gates.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => layout.pieces_loop.body parts size count1 ready
      iter1 c1 out1)
    (iter, c, out)

/-- [yedoma::layout::pieces]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.pieces
  (c : gates.Builder) (parts : Std.Usize) (size : Std.Usize)
  (count1 : Std.Usize) (ready : Std.Usize) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × gates.Builder)
  := do
  let out :=
    alloc.vec.Vec.with_capacity (seed_engine.program.Wire ×
      seed_engine.program.Public) parts
  layout.pieces_loop { start := 0#usize, «end» := parts } c parts size count1
    ready out

/-- [yedoma::layout::difference]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.difference
  (c : gates.Builder) (p : profile.Profile) (l : layout.Slot)
  (count1 : Std.Usize) (ready : Std.Usize) :
  Result (gates.Builder × layout.Slot)
  := do
  let parts ← if p.slots > 1#usize
              then ok 1#usize
              else ok p.m
  match l.rounding with
  | none => ok (c, l)
  | some r =>
    let i ← count1 * profile.LOW
    let (v, c1) ← layout.pieces c parts c.narrow i ready
    ok (c1, { l with rounding := (some { r with opened := v }) })

/-- [yedoma::layout::leads]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.leads (p : profile.Profile) : Result Bool := do
  let c ← profile.Profile.code p
  let i ← profile.Code.leaders c
  ok (i > 0#usize)

/-- [yedoma::layout::differences]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.differences_loop.body
  (p : profile.Profile) (order : items.Order) (ready : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (all : Slice (Std.Usize × layout.Slot)) (opens : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (Slice (Std.Usize × layout.Slot)) × Bool) (gates.Builder × (Slice
    (Std.Usize × layout.Slot))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, all))
  | some i =>
    let i1 := alloc.vec.Vec.len order.attempts
    let (i2, _) ← Slice.index_usize all i
    let (_, count1) ← layout.share p i1 i2
    let (i3, _) ← Slice.index_usize all i
    let c1 ← gates.Builder.turn_to c i3
    if opens
    then
      let ((i4, s), index_mut_back) ← Slice.index_mut_usize all i
      let (c2, s1) ← layout.difference c1 p s count1 ready
      let s2 := index_mut_back (i4, s1)
      ok (cont (iter1, c2, s2, true))
    else ok (cont (iter1, c1, all, false))

/-- [yedoma::layout::differences]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.differences_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (p : profile.Profile) (order : items.Order)
  (all : Slice (Std.Usize × layout.Slot)) (ready : Std.Usize) (opens : Bool) :
  Result (gates.Builder × (Slice (Std.Usize × layout.Slot)))
  := do
  loop
    (fun (iter1, c1, all1, opens1) => layout.differences_loop.body p order
      ready iter1 c1 all1 opens1)
    (iter, c, all, opens)

/-- [yedoma::layout::differences]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.differences
  (c : gates.Builder) (p : profile.Profile) (order : items.Order)
  (all : Slice (Std.Usize × layout.Slot)) (ready : Std.Usize) :
  Result (gates.Builder × (Slice (Std.Usize × layout.Slot)))
  := do
  let b ← layout.leads p
  let i := Slice.len all
  layout.differences_loop { start := 0#usize, «end» := i } c p order all ready
    (¬ b)

/-- [yedoma::layout::carries]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.carries (part : items.Named) : Result Std.Usize := do
  match part with
  | items.Named.New _ => ok 0#usize
  | items.Named.Carried _ => ok 1#usize

/-- [yedoma::layout::names_new]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.names_new_loop.body
  (v : alloc.vec.Vec (Array items.Named 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        items.Named 2#usize)) v a
    let kept ← Array.index_usize a1 0#usize
    let fresh ← Array.index_usize a1 1#usize
    let i ← layout.carries kept
    let i1 ← layout.carries fresh
    let i2 ← i + i1
    ok (cont (iter1, out || (i2 < 2#usize)))

/-- [yedoma::layout::names_new]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.names_new_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array items.Named 2#usize)) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => layout.names_new_loop.body v iter1 out1)
    (iter, out)

/-- [yedoma::layout::names_new]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.names_new (order : items.Order) : Result Bool := do
  let i := alloc.vec.Vec.len order.attempts
  layout.names_new_loop { start := 0#usize, «end» := i } order.attempts false

/-- [yedoma::layout::latest]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.latest_loop.body
  (c : gates.Builder) (shown : Slice seed_engine.program.Public)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ← Slice.index_usize shown i
    let ready ← seed_engine.program.Program.ready_public c.program p
    if ready > out
    then ok (cont (iter1, ready))
    else ok (cont (iter1, out))

/-- [yedoma::layout::latest]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.latest_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (shown : Slice seed_engine.program.Public) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => layout.latest_loop.body c shown iter1 out1)
    (iter, out)

/-- [yedoma::layout::latest]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.latest
  (c : gates.Builder) (shown : Slice seed_engine.program.Public) :
  Result Std.Usize
  := do
  let i := Slice.len shown
  layout.latest_loop { start := 0#usize, «end» := i } c shown 0#usize

/-- [yedoma::layout::last_bits]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.last_bits_loop.body
  (c : gates.Builder) (sorts : Slice layout.Sort)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 2#usize
    let s ← Slice.index_usize sorts i1
    let i2 ← i % 2#usize
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Digits)
        s.digits i2
    let s1 := alloc.vec.Vec.deref d.rest
    let ready ← layout.latest c s1
    if ready > out
    then ok (cont (iter1, ready))
    else ok (cont (iter1, out))

/-- [yedoma::layout::last_bits]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.last_bits_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (sorts : Slice layout.Sort) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => layout.last_bits_loop.body c sorts iter1 out1)
    (iter, out)

/-- [yedoma::layout::last_bits]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.last_bits
  (c : gates.Builder) (sorts : Slice layout.Sort) : Result Std.Usize := do
  let i := Slice.len sorts
  let i1 ← 2#usize * i
  layout.last_bits_loop { start := 0#usize, «end» := i1 } c sorts 0#usize

/-- [yedoma::layout::digits_of]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.digits_of_loop.body
  (all : Slice seed_engine.program.Wire) (bits : Std.Usize) (ready : Std.Usize)
  (picks : seed_engine.program.Picks) (iter : core.ops.range.Range Std.Usize)
  (c : gates.Builder) (out : alloc.vec.Vec seed_engine.program.Wire)
  (rest : alloc.vec.Vec seed_engine.program.Public) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire) × (alloc.vec.Vec
    seed_engine.program.Public)) (gates.Builder × (alloc.vec.Vec
    seed_engine.program.Wire) × (alloc.vec.Vec seed_engine.program.Public)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out, rest))
  | some i =>
    let w ← Slice.index_usize all i
    let s ← lift (Array.to_slice (Array.make 1#usize [ w ]))
    let (digit, p) ← seed_engine.program.Program.pick c.program s picks
    if i < bits
    then
      let out1 ← alloc.vec.Vec.push out digit
      ok (cont (iter1, { c with program := p }, out1, rest))
    else
      let (p1, c1) ←
        gates.Builder.Insts.YedomaGatesGatesWirePublic.open
          { c with program := p } digit ready
      let rest1 ← alloc.vec.Vec.push rest p1
      ok (cont (iter1, c1, out, rest1))

/-- [yedoma::layout::digits_of]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.digits_of_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (all : Slice seed_engine.program.Wire) (bits : Std.Usize) (ready : Std.Usize)
  (out : alloc.vec.Vec seed_engine.program.Wire)
  (picks : seed_engine.program.Picks)
  (rest : alloc.vec.Vec seed_engine.program.Public) :
  Result (gates.Builder × (alloc.vec.Vec seed_engine.program.Wire) ×
    (alloc.vec.Vec seed_engine.program.Public))
  := do
  loop
    (fun (iter1, c1, out1, rest1) => layout.digits_of_loop.body all bits ready
      picks iter1 c1 out1 rest1)
    (iter, c, out, rest)

/-- [yedoma::layout::digits_of]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.digits_of
  (c : gates.Builder) (all : Slice seed_engine.program.Wire)
  (t : (Std.Usize × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (layout.Digits × gates.Builder × (alloc.vec.Vec
    seed_engine.program.Wire))
  := do
  let (bits, lanes, ready) := t
  let (picks, p) ← seed_engine.program.Program.picks c.program lanes ready
  let («have», p1) ← seed_engine.program.Program.given_public p lanes ready
  let (c1, out1, rest) ←
    layout.digits_of_loop { start := 0#usize, «end» := 6#usize }
      { c with program := p1 } all bits ready out picks (alloc.vec.Vec.new
      seed_engine.program.Public)
  ok
    ({
       bits,
       picks,
       «have»,
       rest,
       theta := (alloc.vec.Vec.new seed_engine.program.Public),
       «at» := (alloc.vec.Vec.new Std.Usize)
     }, c1, out1)

/-- [yedoma::layout::digits]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.digits
  (c : gates.Builder) (sort1 : layout.Sort)
  (all : Slice seed_engine.program.Wire) (ready : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × gates.Builder ×
    layout.Sort)
  := do
  let shape ← profile.Kind.shape sort1.kind
  let lanes ← layout.Sort.lanes sort1
  let (inner, c1, out) ←
    layout.digits_of c all (shape.inner, lanes, ready) (alloc.vec.Vec.new
      seed_engine.program.Wire)
  let (outer, c2, out1) ←
    layout.digits_of c1 all (shape.outer, lanes, ready) out
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ inner, outer ] : Array
      layout.Digits 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok (out1, c2, { sort1 with digits := ret })

/-- [yedoma::layout::all_digits]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.all_digits_loop.body
  (v : alloc.vec.Vec seed_engine.program.Wire) (ready : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (v1 : alloc.vec.Vec layout.Sort)
  (bits : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec layout.Sort) × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire))) (gates.Builder × (alloc.vec.Vec layout.Sort) ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, v1, bits))
  | some g =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        layout.Sort) v1 g
    let s1 := alloc.vec.Vec.deref v
    let (v2, c1, s2) ← layout.digits c s s1 ready
    let bits1 ← alloc.vec.Vec.push bits v2
    let v3 := index_mut_back s2
    ok (cont (iter1, c1, v3, bits1))

/-- [yedoma::layout::all_digits]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.all_digits_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (v : alloc.vec.Vec layout.Sort)
  (bits : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (v1 : alloc.vec.Vec seed_engine.program.Wire) (ready : Std.Usize) :
  Result (gates.Builder × (alloc.vec.Vec layout.Sort) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.program.Wire)))
  := do
  loop
    (fun (iter1, c1, v2, bits1) => layout.all_digits_loop.body v1 ready iter1
      c1 v2 bits1)
    (iter, c, v, bits)

/-- [yedoma::layout::all_digits]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.all_digits
  (c : gates.Builder) (d : deal.Dealing) (code : profile.Code)
  (l : layout.Slot) :
  Result (((alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) ×
    Std.Usize) × gates.Builder × layout.Slot)
  := do
  let (words, c1) ← deal.Dealing.words d c l.digits
  let s := alloc.vec.Vec.deref words
  let s1 ←
    lift (Array.to_slice
      (Std.Array.empty ((alloc.vec.Vec seed_engine.program.Wire) × Std.U32)))
  let (made, c2) ←
    lines.digit gates.Builder.Insts.YedomaGatesGatesWirePublic c1 code s s1
  let s2 ← lift (Array.to_slice made.top)
  let v ←
    alloc.slice.Slice.to_vec seed_engine.program.Public.Insts.CoreCloneClone s2
  let s3 := alloc.vec.Vec.deref v
  let ready ← layout.latest c2 s3
  let i := alloc.vec.Vec.len l.sorts
  let (c3, v1, bits) ←
    layout.all_digits_loop { start := 0#usize, «end» := i } c2 l.sorts
      (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.program.Wire)) made.digits
      ready
  ok ((bits, ready), c3, { l with sorts := v1, digit_top := v })

/-- [yedoma::layout::flagged]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.flagged
  (c : gates.Builder) (sort1 : layout.Sort)
  (digits : Slice seed_engine.program.Wire) (ready : Std.Usize) :
  Result ((seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire))
    × gates.Builder × layout.Sort)
  := do
  let s ← profile.Kind.shape sort1.kind
  let i ← sort1.count * s.places
  let («by», p) ← seed_engine.program.Program.picks c.program i ready
  let (picked, c1) ← layout.pick_each { c with program := p } digits «by»
  let s1 := alloc.vec.Vec.deref picked
  let (p1, c2) ←
    lines.flag gates.Builder.Insts.YedomaGatesGatesWirePublic c1 s1
  ok (p1, c2, { sort1 with places := (some «by») })

/-- [yedoma::layout::nonces]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.nonces_loop.body
  (v : alloc.vec.Vec seed_engine.program.Wire) (ready : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (v1 : alloc.vec.Vec layout.Sort)
  (flags : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec layout.Sort) × (alloc.vec.Vec (seed_engine.program.Wire ×
    (alloc.vec.Vec seed_engine.program.Wire)))) (gates.Builder × (alloc.vec.Vec
    layout.Sort) × (alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
    seed_engine.program.Wire)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, v1, flags))
  | some g =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort)
        v1 g
    let b ←
      core.cmp.PartialEq.ne.trait_default
        profile.Kind.Insts.CoreCmpPartialEqKind s.kind profile.Kind.Low
    if b
    then
      let (s1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          layout.Sort) v1 g
      let s2 := alloc.vec.Vec.deref v
      let (p, c1, s3) ← layout.flagged c s1 s2 ready
      let flags1 ← alloc.vec.Vec.push flags p
      let v2 := index_mut_back s3
      ok (cont (iter1, c1, v2, flags1))
    else ok (cont (iter1, c, v1, flags))

/-- [yedoma::layout::nonces]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.nonces_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (v : alloc.vec.Vec layout.Sort)
  (flags : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) (v1 : alloc.vec.Vec seed_engine.program.Wire)
  (ready : Std.Usize) :
  Result (gates.Builder × (alloc.vec.Vec layout.Sort) × (alloc.vec.Vec
    (seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire))))
  := do
  loop
    (fun (iter1, c1, v2, flags1) => layout.nonces_loop.body v1 ready iter1 c1
      v2 flags1)
    (iter, c, v, flags)

/-- [yedoma::layout::nonces]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.nonces
  (c : gates.Builder) (d : deal.Dealing) (code : profile.Code)
  (l : layout.Slot) :
  Result (((alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
    seed_engine.program.Wire))) × Std.Usize) × gates.Builder × layout.Slot)
  := do
  let (words, c1) ← deal.Dealing.words d c l.nonces
  let s := alloc.vec.Vec.deref words
  let (made, c2) ←
    lines.nonce gates.Builder.Insts.YedomaGatesGatesWirePublic
      seed_engine.program.Public.Insts.CoreMarkerCopy c1 code s
  let s1 ← lift (Array.to_slice made.top)
  let v ←
    alloc.slice.Slice.to_vec seed_engine.program.Public.Insts.CoreCloneClone s1
  let s2 := alloc.vec.Vec.deref v
  let ready ← layout.latest c2 s2
  let i := alloc.vec.Vec.len l.sorts
  let (c3, v1, flags) ←
    layout.nonces_loop { start := 0#usize, «end» := i } c2 l.sorts
      (alloc.vec.Vec.new (seed_engine.program.Wire × (alloc.vec.Vec
      seed_engine.program.Wire))) made.digits ready
  ok ((flags, ready), c3, { l with sorts := v1, top := v })

/-- [yedoma::layout::draw]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.draw
  (c : gates.Builder) (d : deal.Dealing) (code : profile.Code)
  (l : layout.Slot) (out : layout.Drawn) :
  Result (gates.Builder × layout.Slot × layout.Drawn)
  := do
  let (c1, l1, i, flags) ←
    if l.nonces.groups > 0#usize
    then
      do
      let ((flags1, i1), c2, l2) ← layout.nonces c d code l
      ok (c2, l2, i1, flags1)
    else
      ok (c, l, out.nonces, alloc.vec.Vec.new (seed_engine.program.Wire ×
        (alloc.vec.Vec seed_engine.program.Wire)))
  let ((bits, ready), c2, l2) ← layout.all_digits c1 d code l1
  let (c3, l3, b) ←
    if out.nonces = 0#usize
    then
      do
      let b1 : Bool ←
        if out.digits = 0#usize
        then ok true
        else ok (out.digits = ready)
      ok (c2, l2, b1)
    else
      if out.nonces = i
      then
        do
        let b1 : Bool ←
          if out.digits = 0#usize
          then ok true
          else ok (out.digits = ready)
        ok (c2, l2, b1)
      else ok (c2, l2, false)
  let s := alloc.vec.Vec.deref l3.sorts
  let i1 ← layout.last_bits c3 s
  let i2 ← ready + 1#usize
  let v ← alloc.vec.Vec.push out.near flags
  let v1 ← alloc.vec.Vec.push out.bits bits
  ok (c3, l3,
    {
      near := v,
      bits := v1,
      nonces := i,
      digits := ready,
      steady := ((out.steady && b) && (i1 <= i2))
    })

/-- [yedoma::layout::all_drawn]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.all_drawn_loop.body
  (d : deal.Dealing) (code : profile.Code)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (all : Slice (Std.Usize × layout.Slot)) (out : layout.Drawn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (Slice (Std.Usize × layout.Slot)) × layout.Drawn) (layout.Drawn ×
    gates.Builder × (Slice (Std.Usize × layout.Slot))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c, all))
  | some i =>
    let (i1, _) ← Slice.index_usize all i
    let c1 ← gates.Builder.turn_to c i1
    let ((i2, s), index_mut_back) ← Slice.index_mut_usize all i
    let (c2, s1, out1) ← layout.draw c1 d code s out
    let s2 := index_mut_back (i2, s1)
    ok (cont (iter1, c2, s2, out1))

/-- [yedoma::layout::all_drawn]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.all_drawn_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (d : deal.Dealing) (code : profile.Code)
  (all : Slice (Std.Usize × layout.Slot)) (out : layout.Drawn) :
  Result (layout.Drawn × gates.Builder × (Slice (Std.Usize × layout.Slot)))
  := do
  loop
    (fun (iter1, c1, all1, out1) => layout.all_drawn_loop.body d code iter1 c1
      all1 out1)
    (iter, c, all, out)

/-- [yedoma::layout::all_drawn]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.all_drawn
  (c : gates.Builder) (d : deal.Dealing) (code : profile.Code)
  (all : Slice (Std.Usize × layout.Slot)) :
  Result (layout.Drawn × gates.Builder × (Slice (Std.Usize × layout.Slot)))
  := do
  let i := Slice.len all
  layout.all_drawn_loop { start := 0#usize, «end» := i } c d code all
    {
      near :=
        (alloc.vec.Vec.new
          (alloc.vec.Vec
          (seed_engine.program.Wire
          ×
          (alloc.vec.Vec
          seed_engine.program.Wire)))),
      bits :=
        (alloc.vec.Vec.new
          (alloc.vec.Vec
          (alloc.vec.Vec
          seed_engine.program.Wire))),
      nonces := 0#usize,
      digits := 0#usize,
      steady := true
    }

/-- [yedoma::layout::serve]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.serve_loop.body
  (sorts : Slice layout.Sort) (list : Slice (Std.Usize × Std.Usize))
  (masks : deal.Lines) (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (mask_of : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask_of)
  | some i =>
    let i1 ← deal.Lines.lane masks r i
    let (i2, _) ← Slice.index_usize list i
    let s ← Slice.index_usize sorts i2
    let (_, i3) ← Slice.index_usize list i
    let i4 ← s.from + i3
    let i5 ← lift (UScalar.cast .U32 i1)
    let s1 ← Slice.update mask_of i4 i5
    ok (cont (iter1, s1))

/-- [yedoma::layout::serve]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.serve_loop
  (iter : core.ops.range.Range Std.Usize) (sorts : Slice layout.Sort)
  (list : Slice (Std.Usize × Std.Usize)) (masks : deal.Lines) (r : Std.Usize)
  (mask_of : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, mask_of1) => layout.serve_loop.body sorts list masks r iter1
      mask_of1)
    (iter, mask_of)

/-- [yedoma::layout::serve]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.serve
  (sorts : Slice layout.Sort) (list : Slice (Std.Usize × Std.Usize))
  (masks : deal.Lines) (r : Std.Usize) (mask_of : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len list
  layout.serve_loop { start := 0#usize, «end» := i } sorts list masks r mask_of

/-- [yedoma::layout::needs_of]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.needs_of_loop.body
  (p : profile.Profile) (order : items.Order) (k : profile.Kind)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option seed_engine.program.Picks)
  (v : alloc.vec.Vec layout.Digits) (i2 : Std.Usize)
  (o1 : Option seed_engine.program.Wire) (g : Std.Usize) (r : Std.Usize)
  (slots : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some i3 =>
    let i4 ← i3 % slots
    let i5 ← i4 * i1
    let i6 ← i3 / slots
    let lane ← i5 + i6
    let i7 ←
      layout.Sort.short_slot
        {
          kind := k,
          first := i,
          count := i1,
          places := o,
          digits := v,
          «from» := i2,
          lambda := o1
        } p order lane
    if i7 = r
    then let out1 ← alloc.vec.Vec.push out (g, lane)
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [yedoma::layout::needs_of]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.needs_of_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (order : items.Order) (k : profile.Kind) (i : Std.Usize) (i1 : Std.Usize)
  (o : Option seed_engine.program.Picks) (v : alloc.vec.Vec layout.Digits)
  (i2 : Std.Usize) (o1 : Option seed_engine.program.Wire) (g : Std.Usize)
  (r : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize))
  (slots : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => layout.needs_of_loop.body p order k i i1 o v i2 o1 g
      r slots iter1 out1)
    (iter, out)

/-- [yedoma::layout::needs_of]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.needs_of
  (p : profile.Profile) (order : items.Order) (sort1 : layout.Sort)
  (g : Std.Usize) (r : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize))
  :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let s ← profile.Kind.shape sort1.kind
  let i ← sort1.count * s.slots
  layout.needs_of_loop { start := 0#usize, «end» := i } p order sort1.kind
    sort1.first sort1.count sort1.places sort1.digits sort1.from sort1.lambda g
    r out s.slots

/-- [yedoma::layout::needs]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.needs_loop.body
  (p : profile.Profile) (order : items.Order) (sorts : Slice layout.Sort)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let s ← Slice.index_usize sorts g
    let out1 ← layout.needs_of p order s g r out
    ok (cont (iter1, out1))

/-- [yedoma::layout::needs]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.needs_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (order : items.Order) (sorts : Slice layout.Sort) (r : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => layout.needs_loop.body p order sorts r iter1 out1)
    (iter, out)

/-- [yedoma::layout::needs]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.needs
  (p : profile.Profile) (order : items.Order) (sorts : Slice layout.Sort)
  (r : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i := Slice.len sorts
  layout.needs_loop { start := 0#usize, «end» := i } p order sorts r
    (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [yedoma::layout::short_lines]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.short_lines (count1 : Std.Usize) : Result Std.Usize := do
  if count1 = 0#usize
  then ok 0#usize
  else
    let i ← core.num.Usize.isqrt count1
    let i1 ← count1 + i
    let i2 ← i1 + 2#usize
    let i3 ← i2 * 1021#usize
    core.num.Usize.div_ceil i3 960#usize

/-- [yedoma::layout::short_pools]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.short_pools_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals) (order : items.Order) (sorts : Slice layout.Sort)
  (less : Bool) (iter : core.ops.range.Range Std.Usize)
  (digits : alloc.vec.Vec deal.Pool) (masks : alloc.vec.Vec deal.Pool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    deal.Pool) × (alloc.vec.Vec deal.Pool)) ((alloc.vec.Vec deal.Pool) ×
    (alloc.vec.Vec deal.Pool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (digits, masks))
  | some r =>
    let v ←
      layout.needs
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } order sorts r
    let count1 := alloc.vec.Vec.len v
    let i6 ← 2#usize * count1
    let i7 ← layout.short_lines i6
    let i8 ← lift (UScalar.cast_fromBool .Usize less)
    let i9 ← 2#usize * count1
    let i10 ← i9 / 3#usize
    let i11 ← i8 * i10
    let lines1 ← i7 - i11
    let digits1 ←
      alloc.vec.Vec.push digits ({ lines := lines1, slot := r, turn := none } :
        deal.Pool)
    let masks1 ←
      alloc.vec.Vec.push masks ({ lines := count1, slot := r, turn := none } :
        deal.Pool)
    ok (cont (iter1, digits1, masks1))

/-- [yedoma::layout::short_pools]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.short_pools_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (s : sealed.Seals) (order : items.Order)
  (sorts : Slice layout.Sort) (less : Bool) (digits : alloc.vec.Vec deal.Pool)
  (masks : alloc.vec.Vec deal.Pool) :
  Result ((alloc.vec.Vec deal.Pool) × (alloc.vec.Vec deal.Pool))
  := do
  loop
    (fun (iter1, digits1, masks1) => layout.short_pools_loop.body i i1 i2 i3 i4
      i5 b b1 b2 s order sorts less iter1 digits1 masks1)
    (iter, digits, masks)

/-- [yedoma::layout::short_pools]:
    Source: 'yedoma/src/layout.rs' -/
@[reducible]
def _root_.yedoma.layout.short_pools
  (p : profile.Profile) (order : items.Order) (sorts : Slice layout.Sort)
  (less : Bool) :
  Result ((alloc.vec.Vec deal.Pool) × (alloc.vec.Vec deal.Pool))
  := do
  layout.short_pools_loop { start := 0#usize, «end» := p.slots } p.n 
    p.f p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals order
    sorts less (alloc.vec.Vec.new deal.Pool) (alloc.vec.Vec.new deal.Pool)

/-- [yedoma::layout::shorten]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.shorten_loop.body
  (iter : core.ops.range.Range Std.Usize) (pools : Slice deal.Pool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice deal.Pool))
    (Slice deal.Pool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pools)
  | some i =>
    let p ← Slice.index_usize pools i
    let i1 ← p.lines / 10#usize
    let p1 ← Slice.index_usize pools i
    let i2 ← p1.lines - i1
    let (p2, index_mut_back) ← Slice.index_mut_usize pools i
    let s := index_mut_back { p2 with lines := i2 }
    ok (cont (iter1, s))

/-- [yedoma::layout::shorten]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.shorten_loop
  (iter : core.ops.range.Range Std.Usize) (pools : Slice deal.Pool) :
  Result (Slice deal.Pool)
  := do
  loop
    (fun (iter1, pools1) => layout.shorten_loop.body iter1 pools1)
    (iter, pools)

/-- [yedoma::layout::shorten]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.shorten (pools : Slice deal.Pool) : Result (Slice deal.Pool) := do
  let i := Slice.len pools
  layout.shorten_loop { start := 0#usize, «end» := i } pools

/-- [yedoma::layout::IN_BATCH]
    Source: 'yedoma/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.layout.IN_BATCH : Array profile.Kind 3#usize :=
  Array.make 3#usize [
    profile.Kind.Kept, profile.Kind.Fresh, profile.Kind.Low
    ]

/-- [yedoma::layout::sorts_in]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.sorts_in_loop.body
  (p : profile.Profile) (s : Std.Usize) (counts : Array Std.Usize 3#usize)
  (iter : core.ops.range.Range Std.Usize) (sorts : alloc.vec.Vec layout.Sort)
  («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    layout.Sort) × Std.Usize) ((alloc.vec.Vec layout.Sort) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sorts, «from»))
  | some g =>
    let i ← Array.index_usize counts g
    let (first, count1) ← layout.share p i s
    if count1 > 0#usize
    then
      let kind ← Array.index_usize layout.IN_BATCH g
      let sorts1 ←
        alloc.vec.Vec.push sorts
          ({
             kind,
             first,
             count := count1,
             places := none,
             digits := (alloc.vec.Vec.new layout.Digits),
             «from»,
             lambda := none
           } : layout.Sort)
      let s1 ← profile.Kind.shape kind
      let i1 ← s1.slots * count1
      let from1 ← «from» + i1
      ok (cont (iter1, sorts1, from1))
    else ok (cont (iter1, sorts, «from»))

/-- [yedoma::layout::sorts_in]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.sorts_in_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile) (s : Std.Usize)
  (sorts : alloc.vec.Vec layout.Sort) («from» : Std.Usize)
  (counts : Array Std.Usize 3#usize) :
  Result ((alloc.vec.Vec layout.Sort) × Std.Usize)
  := do
  loop
    (fun (iter1, sorts1, from1) => layout.sorts_in_loop.body p s counts iter1
      sorts1 from1)
    (iter, sorts, «from»)

/-- [yedoma::layout::sorts_in]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.sorts_in
  (p : profile.Profile) (order : items.Order) (s : Std.Usize) :
  Result ((alloc.vec.Vec layout.Sort) × Std.Usize)
  := do
  let i := alloc.vec.Vec.len order.kept
  let i1 := alloc.vec.Vec.len order.fresh
  let i2 := alloc.vec.Vec.len order.attempts
  layout.sorts_in_loop { start := 0#usize, «end» := 3#usize } p s
    (alloc.vec.Vec.new layout.Sort) 0#usize (Array.make 3#usize [ i, i1, i2 ])

/-- [yedoma::layout::by_top]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.by_top_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i6 =>
    let i7 ← i6 / count1
    let (first, len) ←
      profile.Profile.top
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } i7
    let i8 ← i6 % count1
    let i9 ← i8 * profile.LOW
    let i10 ← i9 + first
    let out1 ← alloc.vec.Vec.push out (i10, len)
    ok (cont (iter1, out1))

/-- [yedoma::layout::by_top]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.by_top_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (s : sealed.Seals) (count1 : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => layout.by_top_loop.body i i1 i2 i3 i4 i5 b b1 b2 s
      count1 iter1 out1)
    (iter, out)

/-- [yedoma::layout::by_top]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.by_top
  (p : profile.Profile) (count1 : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i ← p.slots * count1
  layout.by_top_loop { start := 0#usize, «end» := i } p.n p.f p.m p.t
    p.approvers p.slots p.fixed p.flat p.approval p.seals count1
    (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [yedoma::layout::entries_of]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.entries_of_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × Std.Usize × Std.Usize))) v w
    let (i, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.Usize)) v1 k
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [yedoma::layout::entries_of]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.entries_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (k : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => layout.entries_of_loop.body v k iter1 out1)
    (iter, out)

/-- [yedoma::layout::entries_of]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.entries_of
  (lines1 : deal.Lines) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := alloc.vec.Vec.len lines1.words
  layout.entries_of_loop { start := 0#usize, «end» := i } lines1.words k
    (alloc.vec.Vec.new Std.Usize)

/-- [yedoma::layout::stretches]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.stretches_loop.body
  (i : Std.Usize) (turns : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let (out1, iter2) ←
      if a = i
      then do
           let out2 ← alloc.vec.Vec.push out (a, 0#usize)
           ok (out2, iter1)
      else
        do
        let i1 ← Slice.index_usize turns a
        let i2 ← a - 1#usize
        let i3 ← Slice.index_usize turns i2
        let v ←
          if i1 != i3
          then alloc.vec.Vec.push out (a, 0#usize)
          else ok out
        ok (v, iter1)
    let i1 := alloc.vec.Vec.len out1
    let last ← i1 - 1#usize
    let ((i2, i3), index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.Usize
        × Std.Usize)) out1 last
    let i4 ← i3 + 1#usize
    let out2 := index_mut_back (i2, i4)
    ok (cont (iter2, out2))

/-- [yedoma::layout::stretches]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.stretches_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (turns : Slice Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => layout.stretches_loop.body i turns iter1 out1)
    (iter, out)

/-- [yedoma::layout::stretches]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.stretches
  (low : layout.Sort) (turns : Slice Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i ← low.first + low.count
  layout.stretches_loop { start := low.first, «end» := i } low.first turns
    (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [yedoma::layout::led_lines]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.led_lines_loop0.body
  (turns : Slice Std.Usize) (all : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (pools : alloc.vec.Vec deal.Pool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    deal.Pool)) (alloc.vec.Vec deal.Pool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pools)
  | some k =>
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) all k
    let i1 ← i * profile.LOW
    let (i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) all k
    let i3 ← Slice.index_usize turns i2
    let pools1 ←
      alloc.vec.Vec.push pools
        ({ lines := i1, slot := 0#usize, turn := (some i3) } : deal.Pool)
    ok (cont (iter1, pools1))

/-- [yedoma::layout::led_lines]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.led_lines_loop0
  (iter : core.ops.range.Range Std.Usize) (turns : Slice Std.Usize)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize))
  (pools : alloc.vec.Vec deal.Pool) :
  Result (alloc.vec.Vec deal.Pool)
  := do
  loop
    (fun (iter1, pools1) => layout.led_lines_loop0.body turns all iter1 pools1)
    (iter, pools)

/-- [yedoma::layout::led_lines]: loop body 1:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.led_lines_loop1.body
  (all : alloc.vec.Vec (Std.Usize × Std.Usize)) (lines1 : deal.Lines)
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize)))) (alloc.vec.Vec
    (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some k =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) all k
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) all k
    let v ← layout.entries_of lines1 k
    let runs1 ← alloc.vec.Vec.push runs (i, i1, v)
    ok (cont (iter1, runs1))

/-- [yedoma::layout::led_lines]: loop 1:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.led_lines_loop1
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize))
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize)))
  (lines1 : deal.Lines) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize)))
  := do
  loop
    (fun (iter1, runs1) => layout.led_lines_loop1.body all lines1 iter1 runs1)
    (iter, runs)

/-- [yedoma::layout::led_lines]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.led_lines
  (c : gates.Builder) (d : deal.Dealing) (p : profile.Profile) (s : Std.Usize)
  (low : layout.Sort) (turns : Slice Std.Usize) :
  Result (layout.Rounding × gates.Builder × deal.Dealing)
  := do
  let all ← layout.stretches low turns
  let i := alloc.vec.Vec.len all
  let pools ←
    layout.led_lines_loop0 { start := 0#usize, «end» := i } turns all
      (alloc.vec.Vec.new deal.Pool)
  let s1 := alloc.vec.Vec.deref pools
  let (lines1, d1, c1) ← deal.Dealing.lines d c s true s1 deal.Late.All
  let i1 := alloc.vec.Vec.len all
  let runs ←
    layout.led_lines_loop1 { start := 0#usize, «end» := i1 } all
      (alloc.vec.Vec.new (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize)))
      lines1
  let lines2 ←
    if p.slots > 1#usize
    then
      do
      let v ← layout.by_top p low.count
      let s2 := alloc.vec.Vec.deref v
      deal.Lines.reorder lines1 s2
    else ok lines1
  ok
    ({
       lines := lines2,
       runs,
       opened :=
         (alloc.vec.Vec.new
           (seed_engine.program.Wire
           ×
           seed_engine.program.Public)),
       tops := (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.program.Wire))
     }, c1, d1)

/-- [yedoma::layout::rounding_lines]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.rounding_lines
  (c : gates.Builder) (d : deal.Dealing) (p : profile.Profile) (s : Std.Usize)
  (low : layout.Sort) (turns : Slice Std.Usize) :
  Result (layout.Rounding × gates.Builder × deal.Dealing)
  := do
  let b ← layout.leads p
  if b
  then layout.led_lines c d p s low turns
  else
    let i ← low.count * profile.LOW
    let s1 ←
      lift (Array.to_slice
        (Array.make 1#usize [
          ({ lines := i, slot := s, turn := none } : deal.Pool)
          ]))
    let (lines1, d1, c1) ← deal.Dealing.lines d c s true s1 deal.Late.First
    ok
      ({
         lines := lines1,
         runs :=
           (alloc.vec.Vec.new
             (Std.Usize
             ×
             Std.Usize
             ×
             (alloc.vec.Vec
             Std.Usize))),
         opened :=
           (alloc.vec.Vec.new
             (seed_engine.program.Wire
             ×
             seed_engine.program.Public)),
         tops := (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.program.Wire))
       }, c1, d1)

/-- [yedoma::layout::places_of]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.places_of_loop.body
  (sorts : Slice layout.Sort) (parts : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (i, _) ← Slice.index_usize parts k
    let s ← Slice.index_usize sorts i
    let s1 ← profile.Kind.shape s.kind
    let out1 ← out + s1.places
    ok (cont (iter1, out1))

/-- [yedoma::layout::places_of]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.places_of_loop
  (iter : core.ops.range.Range Std.Usize) (sorts : Slice layout.Sort)
  (parts : Slice (Std.Usize × Std.Usize)) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => layout.places_of_loop.body sorts parts iter1 out1)
    (iter, out)

/-- [yedoma::layout::places_of]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.places_of
  (sorts : Slice layout.Sort) (parts : Slice (Std.Usize × Std.Usize)) :
  Result Std.Usize
  := do
  let i := Slice.len parts
  layout.places_of_loop { start := 0#usize, «end» := i } sorts parts 0#usize

/-- [yedoma::layout::place_of]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.place_of_loop.body
  (keys : Slice items.New) (new : items.New)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let n ← Slice.index_usize keys i
    let b ← items.New.Insts.CoreCmpPartialEqNew.eq n new
    if b
    then ok (cont (iter1, i))
    else ok (cont (iter1, «at»))

/-- [yedoma::layout::place_of]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice items.New)
  (new : items.New) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => layout.place_of_loop.body keys new iter1 at1)
    (iter, «at»)

/-- [yedoma::layout::place_of]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.place_of
  (keys : Slice items.New) (new : items.New) : Result Std.Usize := do
  let «at» := Slice.len keys
  let i := Slice.len keys
  layout.place_of_loop { start := 0#usize, «end» := i } keys new «at»

/-- [yedoma::layout::new_part]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.new_part
  (order : items.Order) (kind : profile.Kind) (i : Std.Usize) :
  Result items.New
  := do
  let b ← profile.Kind.Insts.CoreCmpPartialEqKind.eq kind profile.Kind.Kept
  if b
  then
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.New)
      order.kept i
  else
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.New)
      order.fresh i

/-- [yedoma::layout::file]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.file_loop.body
  (order : items.Order) (k : profile.Kind) (i : Std.Usize) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (keys : alloc.vec.Vec items.New)
  (parts : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.New) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize))))
    ((alloc.vec.Vec items.New) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
    Std.Usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, parts))
  | some a =>
    let i1 ← i + a
    let new ← layout.new_part order k i1
    let s := alloc.vec.Vec.deref keys
    let «at» ← layout.place_of s new
    let i2 := alloc.vec.Vec.len keys
    let (keys1, parts1) ←
      if «at» = i2
      then
        do
        let keys2 ← alloc.vec.Vec.push keys new
        let parts2 ←
          alloc.vec.Vec.push parts (alloc.vec.Vec.new (Std.Usize × Std.Usize))
        ok (keys2, parts2)
      else ok (keys, parts)
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Std.Usize × Std.Usize))) parts1 «at»
    let v1 ← alloc.vec.Vec.push v (g, a)
    let parts2 := index_mut_back v1
    ok (cont (iter1, keys1, parts2))

/-- [yedoma::layout::file]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.file_loop
  (iter : core.ops.range.Range Std.Usize) (order : items.Order)
  (k : profile.Kind) (i : Std.Usize) (g : Std.Usize)
  (keys : alloc.vec.Vec items.New)
  (parts : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize))) :
  Result ((alloc.vec.Vec items.New) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize
    × Std.Usize))))
  := do
  loop
    (fun (iter1, keys1, parts1) => layout.file_loop.body order k i g iter1
      keys1 parts1)
    (iter, keys, parts)

/-- [yedoma::layout::file]:
    Source: 'yedoma/src/layout.rs' -/
@[reducible]
def _root_.yedoma.layout.file
  (order : items.Order) (sort1 : layout.Sort) (g : Std.Usize)
  (keys : alloc.vec.Vec items.New)
  (parts : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize))) :
  Result ((alloc.vec.Vec items.New) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize
    × Std.Usize))))
  := do
  layout.file_loop { start := 0#usize, «end» := sort1.count } order sort1.kind
    sort1.first g keys parts

/-- [yedoma::layout::long_lines]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.long_lines (count1 : Std.Usize) : Result Std.Usize := do
  let i ← core.num.Usize.isqrt count1
  let i1 ← count1 + i
  let i2 ← lift (UScalar.cast .Usize mldsa.ring.Q)
  let i3 ← i1 * i2
  let i4 ← 7#usize <<< 20#i32
  core.num.Usize.div_ceil i3 i4

/-- [yedoma::layout::nonce_pools]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.nonce_pools_loop0.body
  (order : items.Order) (sorts : Slice layout.Sort)
  (iter : core.ops.range.Range Std.Usize) (keys : alloc.vec.Vec items.New)
  (parts : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.New) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize))))
    ((alloc.vec.Vec items.New) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
    Std.Usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, parts))
  | some g =>
    let s ← Slice.index_usize sorts g
    let b ←
      core.cmp.PartialEq.ne.trait_default
        profile.Kind.Insts.CoreCmpPartialEqKind s.kind profile.Kind.Low
    if b
    then
      let s1 ← Slice.index_usize sorts g
      let (keys1, parts1) ← layout.file order s1 g keys parts
      ok (cont (iter1, keys1, parts1))
    else ok (cont (iter1, keys, parts))

/-- [yedoma::layout::nonce_pools]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.nonce_pools_loop0
  (iter : core.ops.range.Range Std.Usize) (order : items.Order)
  (sorts : Slice layout.Sort) (keys : alloc.vec.Vec items.New)
  (parts : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize))) :
  Result ((alloc.vec.Vec items.New) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize
    × Std.Usize))))
  := do
  loop
    (fun (iter1, keys1, parts1) => layout.nonce_pools_loop0.body order sorts
      iter1 keys1 parts1)
    (iter, keys, parts)

/-- [yedoma::layout::nonce_pools]: loop body 1:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.nonce_pools_loop1.body
  (sorts : Slice layout.Sort) (keys : alloc.vec.Vec items.New)
  (parts : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec deal.Pool)
  (leaders : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    deal.Pool) × Bool) (alloc.vec.Vec deal.Pool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × Std.Usize))) parts i
    let s := alloc.vec.Vec.deref v
    let i1 ← layout.places_of sorts s
    let lines1 ← layout.long_lines i1
    let new ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.New)
        keys i
    if leaders
    then
      let out1 ←
        alloc.vec.Vec.push out
          ({ lines := lines1, slot := new.slot, turn := (some new.turn) } :
          deal.Pool)
      ok (cont (iter1, out1, true))
    else
      let out1 ←
        alloc.vec.Vec.push out
          ({ lines := lines1, slot := new.slot, turn := none } : deal.Pool)
      ok (cont (iter1, out1, false))

/-- [yedoma::layout::nonce_pools]: loop 1:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.nonce_pools_loop1
  (iter : core.ops.range.Range Std.Usize) (sorts : Slice layout.Sort)
  (keys : alloc.vec.Vec items.New)
  (parts : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize)))
  (out : alloc.vec.Vec deal.Pool) (leaders : Bool) :
  Result (alloc.vec.Vec deal.Pool)
  := do
  loop
    (fun (iter1, out1, leaders1) => layout.nonce_pools_loop1.body sorts keys
      parts iter1 out1 leaders1)
    (iter, out, leaders)

/-- [yedoma::layout::nonce_pools]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.nonce_pools
  (p : profile.Profile) (order : items.Order) (sorts : Slice layout.Sort) :
  Result ((alloc.vec.Vec deal.Pool) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize
    × Std.Usize))))
  := do
  let leaders ← layout.leads p
  let i := Slice.len sorts
  let (keys, parts) ←
    layout.nonce_pools_loop0 { start := 0#usize, «end» := i } order sorts
      (alloc.vec.Vec.new items.New) (alloc.vec.Vec.new (alloc.vec.Vec
      (Std.Usize × Std.Usize)))
  let i1 := alloc.vec.Vec.len keys
  let out ←
    layout.nonce_pools_loop1 { start := 0#usize, «end» := i1 } sorts keys parts
      (alloc.vec.Vec.new deal.Pool) leaders
  ok (out, parts)

/-- [yedoma::layout::sources]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.sources_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals) (order : items.Order) (sorts : alloc.vec.Vec layout.Sort)
  (masks : deal.Lines) (iter : core.ops.range.Range Std.Usize)
  (mask_of : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask_of)
  | some r =>
    let s1 := alloc.vec.Vec.deref sorts
    let s2 := alloc.vec.Vec.deref sorts
    let v ←
      layout.needs
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } order s2 r
    let s3 := alloc.vec.Vec.deref v
    let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut mask_of)
    let s5 ← layout.serve s1 s3 masks r s4
    let mask_of1 := deref_mut_back s5
    ok (cont (iter1, mask_of1))

/-- [yedoma::layout::sources]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.sources_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (s : sealed.Seals) (order : items.Order)
  (sorts : alloc.vec.Vec layout.Sort) (masks : deal.Lines)
  (mask_of : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, mask_of1) => layout.sources_loop.body i i1 i2 i3 i4 i5 b b1 b2
      s order sorts masks iter1 mask_of1)
    (iter, mask_of)

/-- [yedoma::layout::sources]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.sources
  (c : gates.Builder) (d : deal.Dealing) (p : profile.Profile)
  (order : items.Order) (s : Std.Usize) (turns : Slice Std.Usize)
  (without : Std.U64) :
  Result (layout.Slot × gates.Builder × deal.Dealing)
  := do
  let (sorts, lanes) ← layout.sorts_in p order s
  let s1 := alloc.vec.Vec.deref sorts
  let (long, pools) ← layout.nonce_pools p order s1
  let a ← rule.POOLS
  let i ← Array.index_usize a 0#usize
  let i1 ← lift (without &&& i)
  let long1 ←
    if i1 != 0#u64
    then
      do
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut long)
      let s3 ← layout.shorten s2
      ok (deref_mut_back s3)
    else ok long
  let s2 := alloc.vec.Vec.deref long1
  let (nonces, d1, c1) ← deal.Dealing.lines d c s true s2 deal.Late.No
  let b ← alloc.vec.Vec.is_empty Global sorts
  let (c2, d2, rounding) ←
    if b
    then ok (c1, d1, none)
    else
      do
      let i2 := alloc.vec.Vec.len sorts
      let i3 ← i2 - 1#usize
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort)
          sorts i3
      let b1 ←
        profile.Kind.Insts.CoreCmpPartialEqKind.eq s3.kind profile.Kind.Low
      if b1
      then
        let i4 := alloc.vec.Vec.len sorts
        let i5 ← i4 - 1#usize
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            layout.Sort) sorts i5
        let (r, c3, d3) ← layout.rounding_lines c1 d1 p s s4 turns
        ok (c3, d3, some r)
      else ok (c1, d1, none)
  let s3 := alloc.vec.Vec.deref sorts
  let a1 ← rule.POOLS
  let i2 ← Array.index_usize a1 1#usize
  let i3 ← lift (without &&& i2)
  let (digit_pools, mask_pools) ← layout.short_pools p order s3 (i3 != 0#u64)
  let s4 := alloc.vec.Vec.deref digit_pools
  let (digits, d3, c3) ← deal.Dealing.lines d2 c2 s false s4 deal.Late.No
  let s5 := alloc.vec.Vec.deref mask_pools
  let (masks, d4, c4) ← deal.Dealing.lines d3 c3 s false s5 deal.Late.No
  let mask_of ← alloc.vec.from_elem core.clone.CloneU32 0#u32 lanes
  let mask_of1 ←
    layout.sources_loop { start := 0#usize, «end» := p.slots } p.n p.f 
      p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals order sorts
      masks mask_of
  ok
    ({
       sorts,
       nonces,
       pools,
       top := (alloc.vec.Vec.new seed_engine.program.Public),
       rounding,
       digits,
       digit_top := (alloc.vec.Vec.new seed_engine.program.Public),
       masks,
       mask_of := mask_of1,
       high := (alloc.vec.Vec.new seed_engine.program.Wire),
       low := (alloc.vec.Vec.new seed_engine.program.Wire)
     }, c4, d4)

/-- [yedoma::layout::all_sources]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.all_sources_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals) (order : items.Order) (turns : Slice Std.Usize)
  (without : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (c : gates.Builder) (d : deal.Dealing)
  (all : alloc.vec.Vec (Std.Usize × layout.Slot)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    deal.Dealing × (alloc.vec.Vec (Std.Usize × layout.Slot))) ((alloc.vec.Vec
    (Std.Usize × layout.Slot)) × gates.Builder × deal.Dealing))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, c, d))
  | some s1 =>
    let (slot, c1, d1) ←
      layout.sources c d
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } order s1 turns without
    let b3 ← alloc.vec.Vec.is_empty Global slot.sorts
    if b3
    then ok (cont (iter1, c1, d1, all))
    else
      let all1 ← alloc.vec.Vec.push all (s1, slot)
      ok (cont (iter1, c1, d1, all1))

/-- [yedoma::layout::all_sources]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.all_sources_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (d : deal.Dealing) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool)
  (b2 : Bool) (s : sealed.Seals) (order : items.Order)
  (turns : Slice Std.Usize) (without : Std.U64)
  (all : alloc.vec.Vec (Std.Usize × layout.Slot)) :
  Result ((alloc.vec.Vec (Std.Usize × layout.Slot)) × gates.Builder ×
    deal.Dealing)
  := do
  loop
    (fun (iter1, c1, d1, all1) => layout.all_sources_loop.body i i1 i2 i3 i4 i5
      b b1 b2 s order turns without iter1 c1 d1 all1)
    (iter, c, d, all)

/-- [yedoma::layout::all_sources]:
    Source: 'yedoma/src/layout.rs' -/
@[reducible]
def _root_.yedoma.layout.all_sources
  (c : gates.Builder) (d : deal.Dealing) (p : profile.Profile)
  (order : items.Order) (turns : Slice Std.Usize) (without : Std.U64) :
  Result ((alloc.vec.Vec (Std.Usize × layout.Slot)) × gates.Builder ×
    deal.Dealing)
  := do
  layout.all_sources_loop { start := 0#usize, «end» := p.slots } c d 
    p.n p.f p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals order
    turns without (alloc.vec.Vec.new (Std.Usize × layout.Slot))

/-- [yedoma::layout::gate_bits]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.gate_bits_loop.body
  (family : seed_engine.program.Family) (lanes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) ((alloc.vec.Vec
    seed_engine.program.Wire) × gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some _ =>
    let (w, p) ←
      seed_engine.program.Program.source c.program family
        seed_engine.program.Ring.Bit lanes
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, { c with program := p }, out1))

/-- [yedoma::layout::gate_bits]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.gate_bits_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (family : seed_engine.program.Family) (lanes : Std.Usize)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × gates.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => layout.gate_bits_loop.body family lanes iter1 c1
      out1)
    (iter, c, out)

/-- [yedoma::layout::gate_bits]:
    Source: 'yedoma/src/layout.rs' -/
@[reducible]
def _root_.yedoma.layout.gate_bits
  (c : gates.Builder) (family : seed_engine.program.Family) (lanes : Std.Usize)
  :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × gates.Builder)
  := do
  layout.gate_bits_loop { start := 0#usize, «end» := profile.GATE_BITS } c
    family lanes (alloc.vec.Vec.new seed_engine.program.Wire)

/-- [yedoma::layout::gate_run]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.gate_run_loop0.body
  (lanes : Std.Usize) (senders : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder) (set : Std.U32)
  (bits : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    Std.U32 × (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)))
    (gates.Builder × Std.U32 × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, set, bits))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        senders i
    let (v, c1) ←
      layout.gate_bits c (seed_engine.program.Family.Known i1 set) lanes
    let bits1 ← alloc.vec.Vec.push bits v
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        senders i
    let i3 ← 1#u32 <<< i2
    let set1 ← lift (set ||| i3)
    ok (cont (iter1, c1, set1, bits1))

/-- [yedoma::layout::gate_run]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.gate_run_loop0
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (lanes : Std.Usize) (senders : alloc.vec.Vec Std.Usize) (set : Std.U32)
  (bits : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (gates.Builder × Std.U32 × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  loop
    (fun (iter1, c1, set1, bits1) => layout.gate_run_loop0.body lanes senders
      iter1 c1 set1 bits1)
    (iter, c, set, bits)

/-- [yedoma::layout::gate_run]: loop body 1:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.gate_run_loop1.body
  (senders : alloc.vec.Vec Std.Usize)
  (bits : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (tie : seed_engine.program.Tie) (iter : core.ops.range.Range Std.Usize)
  (p : seed_engine.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program) seed_engine.program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        senders i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        seed_engine.program.Wire)) bits i
    let s := alloc.vec.Vec.deref v
    let v1 ← deal.weighed s
    let s1 := alloc.vec.Vec.deref v1
    let p1 ←
      seed_engine.program.Program.numbers p i1 s1
        (seed_engine.program.Factors.Direct tie 1#u32)
    ok (cont (iter1, p1))

/-- [yedoma::layout::gate_run]: loop 1:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.gate_run_loop1
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (senders : alloc.vec.Vec Std.Usize)
  (bits : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (tie : seed_engine.program.Tie) :
  Result seed_engine.program.Program
  := do
  loop
    (fun (iter1, p1) => layout.gate_run_loop1.body senders bits tie iter1 p1)
    (iter, p)

/-- [yedoma::layout::gate_run]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.gate_run
  (c : gates.Builder) (f : Std.Usize) (t : Std.Usize) (lanes : Std.Usize) :
  Result (layout.GateRun × gates.Builder)
  := do
  let i ← f + 1#usize
  let senders ← profile.in_turn c.preparers t i
  let (c1, set, bits) ←
    layout.gate_run_loop0 { start := 0#usize, «end» := f } c lanes senders
      0#u32 (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.program.Wire))
  let (v, c2) ← layout.gate_bits c1 (seed_engine.program.Family.One set) lanes
  let bits1 ← alloc.vec.Vec.push bits v
  let (mu, p) ←
    seed_engine.program.Program.source c2.program
      seed_engine.program.Family.All seed_engine.program.Ring.Residue lanes
  let i1 ← f + 1#usize
  let i2 ← profile.panel c2.preparers t i1
  let (sum, p1) ← seed_engine.program.Program.sum p i2 lanes 1#usize
  let (side, p2) ←
    seed_engine.program.Program.given p1 seed_engine.program.Ring.Residue lanes
      1#usize 0#u32
  let (tie, p3) ← seed_engine.program.Program.tie p2 side
  let p4 ←
    layout.gate_run_loop1 { start := 0#usize, «end» := f } p3 senders bits1 tie
  ok ({ senders, set, bits := bits1, mu, sum, side },
    { c2 with program := p4 })

/-- [yedoma::layout::gates]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.gates_loop.body
  (f : Std.Usize) (count1 : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (out : alloc.vec.Vec layout.GateRun) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec layout.GateRun)) ((alloc.vec.Vec layout.GateRun) ×
    gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some t =>
    let i ← count1 * profile.LOW
    let i1 ← t + 1#usize
    let i2 ← i * i1
    let i3 ← i2 / m
    let i4 ← count1 * profile.LOW
    let i5 ← i4 * t
    let i6 ← i5 / m
    let i7 ← i3 - i6
    let (gr, c1) ← layout.gate_run c f t i7
    let out1 ← alloc.vec.Vec.push out gr
    ok (cont (iter1, c1, out1))

/-- [yedoma::layout::gates]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.gates_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder) (f : Std.Usize)
  (count1 : Std.Usize) (m : Std.Usize) (out : alloc.vec.Vec layout.GateRun) :
  Result ((alloc.vec.Vec layout.GateRun) × gates.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => layout.gates_loop.body f count1 m iter1 c1 out1)
    (iter, c, out)

/-- [yedoma::layout::gates]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.gates
  (c : gates.Builder) (f : Std.Usize) (count1 : Std.Usize) :
  Result ((alloc.vec.Vec layout.GateRun) × gates.Builder)
  := do
  let i ← core.num.U32.count_ones c.preparers
  let m ← lift (UScalar.cast .Usize i)
  let c1 ← gates.Builder.turn_to c 0#usize
  if count1 = 0#usize
  then ok (alloc.vec.Vec.new layout.GateRun, c1)
  else
    layout.gates_loop { start := 0#usize, «end» := m } c1 f count1 m
      (alloc.vec.Vec.new layout.GateRun)

/-- [yedoma::layout::turn_of]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.turn_of
  (order : items.Order) (carried : Slice items.New) (part : items.Named)
  (used : Std.Usize) :
  Result Std.Usize
  := do
  match part with
  | items.Named.New i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.New)
        order.kept i
    ok n.turn
  | items.Named.Carried _ => let n ← Slice.index_usize carried used
                             ok n.turn

/-- [yedoma::layout::turns]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.turns_loop.body
  (i : Std.U32) (v : alloc.vec.Vec items.New) (v1 : alloc.vec.Vec items.New)
  (v2 : alloc.vec.Vec (Array items.Named 2#usize)) (i1 : Std.Usize)
  (carried : Slice items.New) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (used : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        items.Named 2#usize)) v2 a
    let kept ← Array.index_usize a1 0#usize
    let fresh ← Array.index_usize a1 1#usize
    let i2 ←
      layout.turn_of
        { online := i, kept := v, fresh := v1, attempts := v2, gates := i1 }
        carried kept used
    let out1 ← alloc.vec.Vec.push out i2
    let i3 ← layout.carries kept
    let i4 ← layout.carries fresh
    let i5 ← i3 + i4
    let used1 ← used + i5
    ok (cont (iter1, out1, used1))

/-- [yedoma::layout::turns]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.turns_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec items.New) (v1 : alloc.vec.Vec items.New)
  (v2 : alloc.vec.Vec (Array items.Named 2#usize)) (i1 : Std.Usize)
  (carried : Slice items.New) (out : alloc.vec.Vec Std.Usize)
  (used : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1, used1) => layout.turns_loop.body i v v1 v2 i1 carried
      iter1 out1 used1)
    (iter, out, used)

/-- [yedoma::layout::turns]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.turns
  (order : items.Order) (carried : Slice items.New) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := alloc.vec.Vec.len order.attempts
  layout.turns_loop { start := 0#usize, «end» := i } order.online order.kept
    order.fresh order.attempts order.gates carried (alloc.vec.Vec.new
    Std.Usize) 0#usize

/-- [yedoma::layout::{yedoma::layout::Layout}::new]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.Layout.new
  (p : profile.Profile) (terms : seed_engine.keys.Terms) (preparers : Std.U32)
  (order : items.Order) (carried : Slice items.New) (without : Std.U64) :
  Result (core.result.Result (layout.Layout × seed_engine.program.Plan)
    seed_engine.Abort)
  := do
  let b ← profile.Profile.valid p
  if b
  then
    let b1 ← profile.Profile.fits p terms
    if b1
    then
      let i ← core.num.U32.count_ones preparers
      let i1 ← lift (UScalar.cast .Usize i)
      if i1 != p.m
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let r ← items.Order.fits order p carried
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i2 ← p.f + 1#usize
          let narrow ← profile.panel preparers 0#usize i2
          let code ← profile.Profile.code p
          let turns ← layout.turns order carried
          let guards ←
            if order.online = 0#u32
            then ok preparers
            else ok order.online
          let parties ←
            sealed.Profile.guarded p
              {
                preparers,
                outsiders := 0#u32,
                wide := preparers,
                narrow,
                folds := (¬ p.flat)
              } guards
          let c ← gates.Builder.new terms parties
          let d ← deal.Dealing.new code preparers
          let c1 ← sealed.Profile.guard p c guards
          let s := alloc.vec.Vec.deref turns
          let (all, c2, d1) ← layout.all_sources c1 d p order s 0#u64
          let (d2, c3) ← deal.Dealing.open d1 c2 false 1#usize
          let (gates1, c4) ← layout.gates c3 p.f order.gates
          let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
          let (drawn, c5, s2) ← layout.all_drawn c4 d2 code s1
          if drawn.steady
          then
            let b2 ← layout.names_new order
            let (all1, after) ←
              if b2
              then let all2 := deref_mut_back s2
                   ok (all2, drawn.nonces)
              else let all2 := deref_mut_back s2
                   ok (all2, 0#usize)
            let i3 ← drawn.digits + 1#usize
            let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut all1)
            let (c6, s4) ← layout.differences c5 p order s3 after
            let i4 ← after + 1#usize
            let b3 ← layout.leads p
            let i5 ← lift (UScalar.cast_fromBool .Usize (¬ b3))
            let i6 ← i4 + i5
            let (d3, c7) ← deal.Dealing.open d2 c6 true i6
            let all2 := deref_mut_back1 s4
            let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut all2)
            let i7 ← rule.LACKING
            let i8 ← lift (0#u64 &&& i7)
            let (counts, c8, s6) ←
              layout.all_slots c7 d3 (p, order) s5 drawn (i8 != 0#u64)
            let s7 := alloc.vec.Vec.deref counts
            let i9 ←
              Array.index_usize
                (Array.make 4#usize [ drawn.nonces, after, drawn.digits, i3 ])
                3#usize
            let (powers, c9) ← layout.all_powers c8 s7 i9
            let order1 ← items.Order.Insts.CoreCloneClone.clone order
            let all3 := deref_mut_back2 s6
            let r1 ← seed_engine.program.Program.finish c9.program
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              ok (core.result.Result.Ok
                ({
                   profile := p,
                   order := order1,
                   dealing := d3,
                   slots := all3,
                   powers,
                   gates := gates1,
                   lists := c9.lists,
                   rounds :=
                     (Array.make 4#usize [
                       drawn.nonces, after, drawn.digits, i3
                       ])
                 }, val))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (layout.Layout × seed_engine.program.Plan)
                (core.convert.FromSame seed_engine.Abort) residual
          else ok (core.result.Result.Err seed_engine.Abort.Order)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (layout.Layout × seed_engine.program.Plan) (core.convert.FromSame
            seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::layout::hand_digits]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.hand_digits_loop.body
  (list : Slice (Std.Usize × Std.Usize)) (lanes : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    (alloc.vec.Vec Std.U32) 2#usize))) (Slice (Array (alloc.vec.Vec Std.U32)
    2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 2#usize
    let (g, lane) ← Slice.index_usize list i1
    let i2 ← Slice.index_usize lanes i
    let i3 ← i % 2#usize
    let (a, index_mut_back) ← Slice.index_mut_usize out g
    let (v, index_mut_back1) ← Array.index_mut_usize a i3
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        lane
    let v1 := index_mut_back2 i2
    let a1 := index_mut_back1 v1
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [yedoma::layout::hand_digits]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.hand_digits_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (Std.Usize × Std.Usize)) (lanes : Slice Std.U32)
  (out : Slice (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (Slice (Array (alloc.vec.Vec Std.U32) 2#usize))
  := do
  loop
    (fun (iter1, out1) => layout.hand_digits_loop.body list lanes iter1 out1)
    (iter, out)

/-- [yedoma::layout::hand_digits]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.hand_digits
  (list : Slice (Std.Usize × Std.Usize)) (lanes : Slice Std.U32)
  (out : Slice (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (Slice (Array (alloc.vec.Vec Std.U32) 2#usize))
  := do
  let i := Slice.len lanes
  layout.hand_digits_loop { start := 0#usize, «end» := i } list lanes out

/-- [yedoma::layout::kept]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.kept_loop.body
  {S : Type} (signShownInst : sign.Shown S) («from» : S) (b : Bool)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (top : Slice seed_engine.program.Public) (pool1 : Std.Usize)
  (count1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let lane ←
      deal.Lines.lane
        { long := b, groups := i, each := i1, pools := v, words := v1 } pool1
        i2
    let i3 := alloc.vec.Vec.len out
    if i3 < count1
    then
      let i4 ← layout.number signShownInst «from» top lane
      if i4 != 0#u32
      then
        let i5 ← lift (UScalar.cast .U32 lane)
        let out1 ← alloc.vec.Vec.push out i5
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [yedoma::layout::kept]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.kept_loop
  {S : Type} (signShownInst : sign.Shown S)
  (iter : core.ops.range.Range Std.Usize) («from» : S) (b : Bool)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)))
  (top : Slice seed_engine.program.Public) (pool1 : Std.Usize)
  (count1 : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => layout.kept_loop.body signShownInst «from» b i i1 v
      v1 top pool1 count1 iter1 out1)
    (iter, out)

/-- [yedoma::layout::kept]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.kept
  {S : Type} (signShownInst : sign.Shown S) («from» : S) (lines1 : deal.Lines)
  (top : Slice seed_engine.program.Public) (pool1 : Std.Usize)
  (count1 : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 count1
  let (_, i) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      Std.Usize)) lines1.pools pool1
  let i1 ← i * lines1.each
  let out1 ←
    layout.kept_loop signShownInst { start := 0#usize, «end» := i1 } «from»
      lines1.long lines1.groups lines1.each lines1.pools lines1.words top pool1
      count1 out
  alloc.vec.Vec.resize core.clone.CloneU32 out1 count1 seed_engine.program.NONE

/-- [yedoma::layout::{yedoma::layout::Slot}::picked]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.Slot.picked_loop0.body
  (v : alloc.vec.Vec layout.Sort) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (alloc.vec.Vec Std.U32) 2#usize))) (alloc.vec.Vec (Array (alloc.vec.Vec
    Std.U32) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort) v
        g
    let lanes ← layout.Sort.lanes s
    let v1 ←
      alloc.vec.from_elem core.clone.CloneU32 seed_engine.program.NONE lanes
    let v2 ←
      alloc.vec.from_elem core.clone.CloneU32 seed_engine.program.NONE lanes
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ v1, v2 ] : Array
        (alloc.vec.Vec Std.U32) 2#usize)
    ok (cont (iter1, out1))

/-- [yedoma::layout::{yedoma::layout::Slot}::picked]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.Slot.picked_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec layout.Sort)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize))
  := do
  loop
    (fun (iter1, out1) => layout.Slot.picked_loop0.body v iter1 out1)
    (iter, out)

/-- [yedoma::layout::{yedoma::layout::Slot}::picked]: loop body 1:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.Slot.picked_loop1.body
  {S : Type} (signShownInst : sign.Shown S) (v : alloc.vec.Vec layout.Sort)
  (l : deal.Lines) (v1 : alloc.vec.Vec seed_engine.program.Public)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals) (order : items.Order) («from» : S)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (alloc.vec.Vec Std.U32) 2#usize))) (alloc.vec.Vec (Array (alloc.vec.Vec
    Std.U32) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let s1 := alloc.vec.Vec.deref v
    let list ←
      layout.needs
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } order s1 r
    let s2 := alloc.vec.Vec.deref v1
    let i6 := alloc.vec.Vec.len list
    let i7 ← 2#usize * i6
    let lanes ← layout.kept signShownInst «from» l s2 r i7
    let s3 := alloc.vec.Vec.deref list
    let s4 := alloc.vec.Vec.deref lanes
    let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s6 ← layout.hand_digits s3 s4 s5
    let out1 := deref_mut_back s6
    ok (cont (iter1, out1))

/-- [yedoma::layout::{yedoma::layout::Slot}::picked]: loop 1:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.Slot.picked_loop1
  {S : Type} (signShownInst : sign.Shown S)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec layout.Sort)
  (l : deal.Lines) (v1 : alloc.vec.Vec seed_engine.program.Public)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals) (order : items.Order) («from» : S)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize))
  := do
  loop
    (fun (iter1, out1) => layout.Slot.picked_loop1.body signShownInst v l v1 i
      i1 i2 i3 i4 i5 b b1 b2 s order «from» iter1 out1)
    (iter, out)

/-- [yedoma::layout::{yedoma::layout::Slot}::picked]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.Slot.picked
  {S : Type} (signShownInst : sign.Shown S) (self : layout.Slot)
  (p : profile.Profile) (order : items.Order) («from» : S) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize))
  := do
  let i := alloc.vec.Vec.len self.sorts
  let out ←
    layout.Slot.picked_loop0 { start := 0#usize, «end» := i } self.sorts
      (alloc.vec.Vec.new (Array (alloc.vec.Vec Std.U32) 2#usize))
  layout.Slot.picked_loop1 signShownInst { start := 0#usize, «end» := p.slots }
    self.sorts self.digits self.digit_top p.n p.f p.m p.t p.approvers 
    p.slots p.fixed p.flat p.approval p.seals order «from» out

/-- [yedoma::layout::opened]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.opened_loop.body
  (run : seed_engine.run.Run)
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (_, p) ← Slice.index_usize pieces k
    let s ← seed_engine.run.Run.public_residues run p
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [yedoma::layout::opened]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.opened_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => layout.opened_loop.body run pieces iter1 out1)
    (iter, out)

/-- [yedoma::layout::opened]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.opened
  (run : seed_engine.run.Run)
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len pieces
  layout.opened_loop { start := 0#usize, «end» := i } run pieces
    (alloc.vec.Vec.new Std.U32)

/-- [yedoma::layout::give_pieces]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.give_pieces_loop.body
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (form : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (run : seed_engine.run.Run) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    Std.Usize) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some k =>
    let p ← seed_engine.run.Run.impl.plan run
    let (w, _) ← Slice.index_usize pieces k
    let len ← seed_engine.program.Plan.count p w
    let (w1, _) ← Slice.index_usize pieces k
    let i ← «at» + len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) form { start := «at», «end» := i }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let run1 ← seed_engine.run.Run.give_residues run w1 v
    let at1 ← «at» + len
    ok (cont (iter1, run1, at1))

/-- [yedoma::layout::give_pieces]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.give_pieces_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (form : Slice Std.U32) («at» : Std.Usize) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, at1) => layout.give_pieces_loop.body pieces form iter1
      run1 at1)
    (iter, run, «at»)

/-- [yedoma::layout::give_pieces]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.give_pieces
  (run : seed_engine.run.Run)
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (form : Slice Std.U32) :
  Result seed_engine.run.Run
  := do
  let i := Slice.len pieces
  layout.give_pieces_loop { start := 0#usize, «end» := i } run pieces form
    0#usize

/-- [yedoma::layout::room]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.room (sort1 : layout.Sort) : Result Std.Usize := do
  let b := core.option.Option.is_some sort1.places
  if b
  then let s ← profile.Kind.shape sort1.kind
       sort1.count * s.places
  else ok 0#usize

/-- [yedoma::layout::hand]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.hand_loop.body
  (sorts : Slice layout.Sort) (parts : Slice (Std.Usize × Std.Usize))
  (list : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U32)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U32)) × Std.Usize) (Slice (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (g, a) ← Slice.index_usize parts i
    let s ← Slice.index_usize sorts g
    let s1 ← profile.Kind.shape s.kind
    let (v, index_mut_back) ← Slice.index_mut_usize out g
    let i1 ← a * s1.places
    let i2 ← a + 1#usize
    let i3 ← i2 * s1.places
    let (s2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i1, «end» := i3 }
    let i4 ← «at» + s1.places
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) list { start := «at», «end» := i4 }
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s2 s3
    let at1 ← «at» + s1.places
    let v1 := index_mut_back1 s4
    let s5 := index_mut_back v1
    ok (cont (iter1, s5, at1))

/-- [yedoma::layout::hand]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.hand_loop
  (iter : core.ops.range.Range Std.Usize) (sorts : Slice layout.Sort)
  (parts : Slice (Std.Usize × Std.Usize)) (list : Slice Std.U32)
  (out : Slice (alloc.vec.Vec Std.U32)) («at» : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1, at1) => layout.hand_loop.body sorts parts list iter1
      out1 at1)
    (iter, out, «at»)

/-- [yedoma::layout::hand]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.hand
  (sorts : Slice layout.Sort) (parts : Slice (Std.Usize × Std.Usize))
  (list : Slice Std.U32) (out : Slice (alloc.vec.Vec Std.U32)) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len parts
  layout.hand_loop { start := 0#usize, «end» := i } sorts parts list out
    0#usize

/-- [yedoma::layout::{yedoma::layout::Slot}::places]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.Slot.places_loop0.body
  (v : alloc.vec.Vec layout.Sort) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort) v
        g
    let i ← layout.room s
    let v1 ← alloc.vec.from_elem core.clone.CloneU32 seed_engine.program.NONE i
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [yedoma::layout::{yedoma::layout::Slot}::places]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.Slot.places_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec layout.Sort)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => layout.Slot.places_loop0.body v iter1 out1)
    (iter, out)

/-- [yedoma::layout::{yedoma::layout::Slot}::places]: loop body 1:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.Slot.places_loop1.body
  {S : Type} (signShownInst : sign.Shown S) (v : alloc.vec.Vec layout.Sort)
  (l : deal.Lines) (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize)))
  (v2 : alloc.vec.Vec seed_engine.program.Public) («from» : S)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let s := alloc.vec.Vec.deref v2
    let s1 := alloc.vec.Vec.deref v
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × Std.Usize))) v1 k
    let s2 := alloc.vec.Vec.deref v3
    let i ← layout.places_of s1 s2
    let list ← layout.kept signShownInst «from» l s k i
    let s3 := alloc.vec.Vec.deref v
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × Std.Usize))) v1 k
    let s4 := alloc.vec.Vec.deref v4
    let s5 := alloc.vec.Vec.deref list
    let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s7 ← layout.hand s3 s4 s5 s6
    let out1 := deref_mut_back s7
    ok (cont (iter1, out1))

/-- [yedoma::layout::{yedoma::layout::Slot}::places]: loop 1:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.Slot.places_loop1
  {S : Type} (signShownInst : sign.Shown S)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec layout.Sort)
  (l : deal.Lines) (v1 : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize)))
  (v2 : alloc.vec.Vec seed_engine.program.Public) («from» : S)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => layout.Slot.places_loop1.body signShownInst v l v1 v2
      «from» iter1 out1)
    (iter, out)

/-- [yedoma::layout::{yedoma::layout::Slot}::places]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.Slot.places
  {S : Type} (signShownInst : sign.Shown S) (self : layout.Slot) («from» : S) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len self.sorts
  let out ←
    layout.Slot.places_loop0 { start := 0#usize, «end» := i } self.sorts
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
  let i1 := alloc.vec.Vec.len self.pools
  layout.Slot.places_loop1 signShownInst { start := 0#usize, «end» := i1 }
    self.sorts self.nonces self.pools self.top «from» out

/-- [yedoma::layout::side]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.side (kind : profile.Kind) : Result Std.Usize := do
  match kind with
  | profile.Kind.Low => ok 2#usize
  | profile.Kind.Kept => ok 0#usize
  | profile.Kind.Fresh => ok 1#usize

/-- [yedoma::layout::lack_digits]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.lack_digits_loop.body
  (sort1 : layout.Sort) (picked : Array (alloc.vec.Vec Std.U32) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (good : Slice Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool)) (Slice
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some lane =>
    let v ← Array.index_usize picked 0#usize
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        lane
    let b : Bool ←
      if i != seed_engine.program.NONE
      then
        do
        let v1 ← Array.index_usize picked 1#usize
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            v1 lane
        ok (i1 != seed_engine.program.NONE)
      else ok false
    let i1 ← lane % sort1.count
    let i2 ← sort1.first + i1
    let b1 ← Slice.index_usize good i2
    let s ← Slice.update good i2 (b1 && b)
    ok (cont (iter1, s))

/-- [yedoma::layout::lack_digits]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.lack_digits_loop
  (iter : core.ops.range.Range Std.Usize) (sort1 : layout.Sort)
  (picked : Array (alloc.vec.Vec Std.U32) 2#usize) (good : Slice Bool) :
  Result (Slice Bool)
  := do
  loop
    (fun (iter1, good1) => layout.lack_digits_loop.body sort1 picked iter1
      good1)
    (iter, good)

/-- [yedoma::layout::lack_digits]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.lack_digits
  (sort1 : layout.Sort) (picked : Array (alloc.vec.Vec Std.U32) 2#usize)
  (good : Slice Bool) :
  Result (Slice Bool)
  := do
  let i ← layout.Sort.lanes sort1
  layout.lack_digits_loop { start := 0#usize, «end» := i } sort1 picked good

/-- [yedoma::layout::lack_places]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.lack_places_loop.body
  (i : Std.Usize) (places : Slice Std.U32) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Slice Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool)) (Slice
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some n =>
    let i1 ← Slice.index_usize places n
    let i2 ← n / each
    let i3 ← i + i2
    let b ← Slice.index_usize good i3
    let s ← Slice.update good i3 (b && (i1 != seed_engine.program.NONE))
    ok (cont (iter1, s))

/-- [yedoma::layout::lack_places]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.lack_places_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (places : Slice Std.U32) (good : Slice Bool) (each : Std.Usize) :
  Result (Slice Bool)
  := do
  loop
    (fun (iter1, good1) => layout.lack_places_loop.body i places each iter1
      good1)
    (iter, good)

/-- [yedoma::layout::lack_places]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.lack_places
  (sort1 : layout.Sort) (places : Slice Std.U32) (good : Slice Bool) :
  Result (Slice Bool)
  := do
  let s ← profile.Kind.shape sort1.kind
  let i := Slice.len places
  layout.lack_places_loop { start := 0#usize, «end» := i } sort1.first places
    good s.places

/-- [yedoma::layout::{yedoma::layout::Layout}::lacking]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.Layout.lacking_loop.body
  (v : alloc.vec.Vec layout.Sort)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (picked : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Bool) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Bool) 3#usize)) (Array (alloc.vec.Vec Bool) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort) v
        g
    let «at» ← layout.side s.kind
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort) v
        g
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) places g
    let s2 := alloc.vec.Vec.deref v1
    let (v2, index_mut_back) ← Array.index_mut_usize out «at»
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
    let s4 ← layout.lack_places s1 s2 s3
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Sort) v
        g
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec Std.U32) 2#usize)) picked g
    let v3 := deref_mut_back s4
    let out1 := index_mut_back v3
    let (v4, index_mut_back1) ← Array.index_mut_usize out1 «at»
    let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let s7 ← layout.lack_digits s5 a s6
    let v5 := deref_mut_back1 s7
    let a1 := index_mut_back1 v5
    ok (cont (iter1, a1))

/-- [yedoma::layout::{yedoma::layout::Layout}::lacking]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.Layout.lacking_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Bool) 3#usize) (v : alloc.vec.Vec layout.Sort)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (picked : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (Array (alloc.vec.Vec Bool) 3#usize)
  := do
  loop
    (fun (iter1, out1) => layout.Layout.lacking_loop.body v places picked iter1
      out1)
    (iter, out)

/-- [yedoma::layout::{yedoma::layout::Layout}::lacking]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.Layout.lacking
  {S : Type} (signShownInst : sign.Shown S) (self : layout.Layout)
  (i : Std.Usize) («from» : S) (out : Array (alloc.vec.Vec Bool) 3#usize) :
  Result (Array (alloc.vec.Vec Bool) 3#usize)
  := do
  let (_, l) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      layout.Slot)) self.slots i
  let places ← layout.Slot.places signShownInst l «from»
  let picked ←
    layout.Slot.picked signShownInst l self.profile self.order «from»
  let i1 := alloc.vec.Vec.len l.sorts
  layout.Layout.lacking_loop { start := 0#usize, «end» := i1 } out l.sorts
    places picked

/-- [yedoma::layout::{yedoma::layout::Layout}::all_lacking]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.Layout.all_lacking_loop.body
  {S : Type} (signShownInst : sign.Shown S) (p : profile.Profile)
  (o : items.Order) (d : deal.Dealing)
  (v : alloc.vec.Vec (Std.Usize × layout.Slot))
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize))
  (v2 : alloc.vec.Vec layout.GateRun)
  (v3 : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32)))
  (a : Array Std.Usize 4#usize) («from» : S)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Bool) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Bool) 3#usize)) (Array (alloc.vec.Vec Bool) 3#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some i =>
    let out1 ←
      layout.Layout.lacking signShownInst
        {
          profile := p,
          order := o,
          dealing := d,
          slots := v,
          powers := v1,
          gates := v2,
          lists := v3,
          rounds := a
        } i «from» out
    ok (cont (iter1, out1))

/-- [yedoma::layout::{yedoma::layout::Layout}::all_lacking]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.Layout.all_lacking_loop
  {S : Type} (signShownInst : sign.Shown S)
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (o : items.Order) (d : deal.Dealing)
  (v : alloc.vec.Vec (Std.Usize × layout.Slot))
  (v1 : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire) 3#usize))
  (v2 : alloc.vec.Vec layout.GateRun)
  (v3 : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32)))
  (a : Array Std.Usize 4#usize) («from» : S)
  (out : Array (alloc.vec.Vec Bool) 3#usize) :
  Result (Array (alloc.vec.Vec Bool) 3#usize)
  := do
  loop
    (fun (iter1, out1) => layout.Layout.all_lacking_loop.body signShownInst p o
      d v v1 v2 v3 a «from» iter1 out1)
    (iter, out)

/-- [yedoma::layout::{yedoma::layout::Layout}::all_lacking]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.Layout.all_lacking
  {S : Type} (signShownInst : sign.Shown S) (self : layout.Layout) («from» : S)
  (out : Array (alloc.vec.Vec Bool) 3#usize) :
  Result (Array (alloc.vec.Vec Bool) 3#usize)
  := do
  let i := alloc.vec.Vec.len self.slots
  layout.Layout.all_lacking_loop signShownInst { start := 0#usize, «end» := i }
    self.profile self.order self.dealing self.slots self.powers self.gates
    self.lists self.rounds «from» out

/-- [yedoma::layout::stands]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.stands (part : items.Named) (made : Slice Bool) : Result Bool := do
  match part with
  | items.Named.New i => Slice.index_usize made i
  | items.Named.Carried _ => ok true

/-- [yedoma::layout::{yedoma::layout::Layout}::whole]: loop body 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop_body]
def _root_.yedoma.layout.Layout.whole_loop.body
  (v : alloc.vec.Vec (Array items.Named 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Bool) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Bool) 3#usize)) (Array (alloc.vec.Vec Bool) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        items.Named 2#usize)) v a
    let kept ← Array.index_usize a1 0#usize
    let fresh ← Array.index_usize a1 1#usize
    let v1 ← Array.index_usize out 0#usize
    let s := alloc.vec.Vec.deref v1
    let b ← layout.stands kept s
    let v2 ← Array.index_usize out 1#usize
    let s1 := alloc.vec.Vec.deref v2
    let b1 ← layout.stands fresh s1
    let (v3, index_mut_back) ← Array.index_mut_usize out 2#usize
    let (b2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v3 a
    let v4 := index_mut_back1 (b2 && (b && b1))
    let a2 := index_mut_back v4
    ok (cont (iter1, a2))

/-- [yedoma::layout::{yedoma::layout::Layout}::whole]: loop 0:
    Source: 'yedoma/src/layout.rs' -/
@[rust_loop]
def _root_.yedoma.layout.Layout.whole_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array items.Named 2#usize))
  (out : Array (alloc.vec.Vec Bool) 3#usize) :
  Result (Array (alloc.vec.Vec Bool) 3#usize)
  := do
  loop
    (fun (iter1, out1) => layout.Layout.whole_loop.body v iter1 out1)
    (iter, out)

/-- [yedoma::layout::{yedoma::layout::Layout}::whole]:
    Source: 'yedoma/src/layout.rs' -/
def _root_.yedoma.layout.Layout.whole
  {S : Type} (signShownInst : sign.Shown S) (self : layout.Layout) («from» : S)
  :
  Result (Array (alloc.vec.Vec Bool) 3#usize)
  := do
  let i := alloc.vec.Vec.len self.order.kept
  let v ← alloc.vec.from_elem core.clone.CloneBool true i
  let i1 := alloc.vec.Vec.len self.order.fresh
  let v1 ← alloc.vec.from_elem core.clone.CloneBool true i1
  let i2 := alloc.vec.Vec.len self.order.attempts
  let v2 ← alloc.vec.from_elem core.clone.CloneBool true i2
  let out ←
    layout.Layout.all_lacking signShownInst self «from»
      (Array.make 3#usize [ v, v1, v2 ])
  let i3 := alloc.vec.Vec.len self.order.attempts
  layout.Layout.whole_loop { start := 0#usize, «end» := i3 }
    self.order.attempts out

end yedoma
