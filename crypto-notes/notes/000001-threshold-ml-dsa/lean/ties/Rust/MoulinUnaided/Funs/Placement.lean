-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::placement::DIGIT_ROWS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.DIGIT_ROWS : Std.Usize := 256#usize

/-- [moulin_unaided::placement::GRAM]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.GRAM : Std.Usize := 128#usize

/-- [moulin_unaided::placement::SLOTS_OF_U]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.SLOTS_OF_U : Std.Usize := 256#usize

/-- [moulin_unaided::placement::TEST_ROW_MASKS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.TEST_ROW_MASKS : Result Std.Usize := do
  let i ← moulin_core.dist.COORDINATES + placement.SLOTS_OF_U
  let i1 ← i + placement.GRAM
  i1 + 1#usize

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::slots]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.slots_loop.body
  (slots : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some i =>
    let i1 ← Slice.index_usize slots i
    let wires1 ← alloc.vec.Vec.push wires i1
    ok (cont (iter1, wires1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::slots]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.slots_loop
  (iter : core.ops.range.Range Std.Usize) (slots : Slice Std.U32)
  (wires : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, wires1) => placement.Placement.slots_loop.body slots iter1
      wires1)
    (iter, wires)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::slots]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.slots
  (program : moulin_mpc.program.Program) (slots : Slice Std.U32) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i := Slice.len slots
  let wires := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire i
  let i1 := Slice.len slots
  let wires1 ←
    placement.Placement.slots_loop { start := 0#usize, «end» := i1 } slots
      wires
  let s := alloc.vec.Vec.deref wires1
  moulin_mpc.program.Program.list program s

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::free]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.impl.free
  (self : placement.Placement) (program : moulin_mpc.program.Program)
  (region : Std.Usize) (first : Std.Usize) (count : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.free_starts region
  let start ← i + first
  let i1 ← start + count
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
      self.free { start, «end» := i1 }
  placement.Placement.slots program s

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::block_run]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.block_run
  (self : placement.Placement) (program : moulin_mpc.program.Program)
  (block : Std.Usize) (j : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← moulin_core.dist.BLOCK
  let i1 ← i * j
  let i2 ← moulin_core.dist.BLOCK
  placement.Placement.impl.free self program block i1 i2

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::twins]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.impl.twins_loop.body
  (v : alloc.vec.Vec (Array Std.U32 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec moulin_mpc.program.Wire)
  (right : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire) × (alloc.vec.Vec moulin_mpc.program.Wire))
    ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec
    moulin_mpc.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right))
  | some v1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        2#usize)) v v1
    let i ← Array.index_usize a 0#usize
    let left1 ← alloc.vec.Vec.push left i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        2#usize)) v v1
    let i1 ← Array.index_usize a1 1#usize
    let right1 ← alloc.vec.Vec.push right i1
    ok (cont (iter1, left1, right1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::twins]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.impl.twins_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 2#usize))
  (left : alloc.vec.Vec moulin_mpc.program.Wire)
  (right : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec
    moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, left1, right1) => placement.Placement.impl.twins_loop.body v
      iter1 left1 right1)
    (iter, left, right)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::twins]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.impl.twins
  (self : placement.Placement) (program : moulin_mpc.program.Program)
  (region : Std.Usize) (count : Std.Usize) :
  Result ((Array moulin_mpc.program.Wires 2#usize) ×
    moulin_mpc.program.Program)
  := do
  let left := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire count
  let right := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire count
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.twin_starts region
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.twin_starts region
  let i2 ← i1 + count
  let (left1, right1) ←
    placement.Placement.impl.twins_loop { start := i, «end» := i2 } self.twins
      left right
  let s := alloc.vec.Vec.deref left1
  let (w, program1) ← moulin_mpc.program.Program.list program s
  let s1 := alloc.vec.Vec.deref right1
  let (w1, program2) ← moulin_mpc.program.Program.list program1 s1
  ok (Array.make 2#usize [ w, w1 ], program2)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::attempts]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.attempts
  (self : placement.Placement) : Result Std.Usize := do
  ok self.layout.attempts

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::last_signs]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.last_signs
  (self : placement.Placement) (program : moulin_mpc.program.Program)
  (block : Std.Usize) :
  Result ((Array moulin_mpc.program.Wires 2#usize) ×
    moulin_mpc.program.Program)
  := do
  let i ← placement.Placement.attempts self
  let i1 ← moulin_core.dist.ATTEMPTS
  let i2 ← i / i1
  let i3 ← i2 + block
  let i4 ← moulin_core.dist.BLOCK
  placement.Placement.impl.twins self program i3 i4

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::entry_masks]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.entry_masks
  (self : placement.Placement) (program : moulin_mpc.program.Program)
  (block : Std.Usize) :
  Result ((Array moulin_mpc.program.Wires 2#usize) ×
    moulin_mpc.program.Program)
  := do
  let i ← moulin_core.dist.BLOCK
  placement.Placement.impl.twins self program block i

/-- [moulin_unaided::placement::BLOCK_RUNS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.BLOCK_RUNS : Result Std.Usize :=
  moulin_core.dist.SIGNS + moulin_core.dist.BITS

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::noise_masks]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.noise_masks
  (self : placement.Placement) (program : moulin_mpc.program.Program)
  (a : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← placement.Placement.attempts self
  let i1 ← moulin_core.dist.ATTEMPTS
  let i2 ← i / i1
  let i3 ← 2#usize * a
  let i4 ← i2 + i3
  let i5 ← i4 + 1#usize
  placement.Placement.impl.free self program i5 0#usize
    moulin_mpc.gadgets.NOISE_MASKS

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::attempt_bits]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.attempt_bits
  (self : placement.Placement) (program : moulin_mpc.program.Program)
  (a : Std.Usize) (first : Std.Usize) (count : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← placement.Placement.attempts self
  let i1 ← moulin_core.dist.ATTEMPTS
  let i2 ← i / i1
  let i3 ← 2#usize * a
  let i4 ← i2 + i3
  placement.Placement.impl.free self program i4 first count

/-- [moulin_unaided::placement::COVER_ROWS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.COVER_ROWS : Std.Usize := 429#usize

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::first_copy]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.first_copy
  (self : placement.Placement) (a : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← moulin_mpc.layout.SLOTS * j
  let i1 ← 3#usize * a
  let i2 ← 1#usize + i1
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets i2
  let i3 ← moulin_mpc.mac.Placed.place p 0#usize j
  let i4 ← i3 % moulin_mpc.layout.SLOTS
  let i5 ← i + i4
  let i6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.copy_numbers i5
  ok (UScalar.cast .Usize i6)

/-- [moulin_unaided::placement::UNMET]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.UNMET : Std.U32 := core.num.U32.MAX

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::copies]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.impl.copies_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (copies : alloc.vec.Vec moulin_mpc.program.Wire)
  (met : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec
    moulin_mpc.program.Wire) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (copies, met))
  | some «at» =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    if i1 != placement.UNMET
    then
      let i2 ← moulin_mpc.layout.SLOTS * i
      let i3 ← i2 + «at»
      let w ← moulin_mpc.program.Wire.slot i3
      let copies1 ← alloc.vec.Vec.push copies w
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
          «at»
      let i5 ← lift (UScalar.cast .Usize i4)
      let met1 ← alloc.vec.Vec.push met i5
      ok (cont (iter1, copies1, met1))
    else ok (cont (iter1, copies, met))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::copies]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.impl.copies_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (copies : alloc.vec.Vec moulin_mpc.program.Wire)
  (met : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, copies1, met1) => placement.Placement.impl.copies_loop.body i
      v iter1 copies1 met1)
    (iter, copies, met)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::copies]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.impl.copies
  (self : placement.Placement) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.met
  placement.Placement.impl.copies_loop { start := 0#usize, «end» := i }
    self.copies self.met (alloc.vec.Vec.new moulin_mpc.program.Wire)
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::plain]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.impl.plain
  (self : placement.Placement) (program : moulin_mpc.program.Program)
  (first : Std.Usize) (count : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← first + count
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
      self.plain { start := first, «end» := i }
  placement.Placement.slots program s

/-- [moulin_unaided::placement::KEY_VECTOR]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.KEY_VECTOR : Std.Usize := 2946#usize

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::mac_masks]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.mac_masks
  (self : placement.Placement) (program : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i := alloc.vec.Vec.len self.plain
  let i1 ← i - placement.KEY_VECTOR
  placement.Placement.impl.plain self program i1 placement.KEY_VECTOR

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::rows]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.rows
  (self : placement.Placement) :
  Result (alloc.vec.Vec moulin_mpc.mac.Placed)
  := do
  alloc.vec.CloneVec.clone moulin_mpc.mac.Placed.Insts.CoreCloneClone self.sets

/-- [moulin_unaided::placement::BATCH_KEY]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.BATCH_KEY : Std.Usize := 0#usize

/-- [moulin_unaided::placement::KEY_ROWS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.KEY_ROWS : Result Std.Usize := placement.KEY_VECTOR / 3#usize

/-- [moulin_unaided::placement::KEY_WITH_MACS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.KEY_WITH_MACS : Result Std.Usize := do
  let i ← 2#usize * placement.KEY_VECTOR
  i + 3#usize

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::layout]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.impl.layout
  (self : placement.Placement) : Result moulin_mpc.layout.Layout := do
  ok self.layout

/-- [moulin_unaided::placement::pairs]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.pairs_loop0.body
  («stacks» : moulin_mpc.mac.Stacks) (copies : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some sj =>
    let s ← sj / moulin_mpc.mac.MASKS
    let j ← sj % moulin_mpc.mac.MASKS
    let i ← moulin_mpc.layout.SLOTS * s
    let i1 ← moulin_mpc.mac.Stacks.masks_at «stacks» i
    if i1 = moulin_mpc.mac.MASKS
    then
      let i2 ← moulin_mpc.mac.Stacks.impl.first «stacks» s
      let i3 ← i2 + moulin_mpc.mac.KEYS
      let i4 ← i3 + j
      let i5 ← copies + j
      let pairs1 ←
        alloc.vec.Vec.push pairs (Array.make 2#usize [ i4, i5 ] : Array
          Std.Usize 2#usize)
      ok (cont (iter1, pairs1))
    else ok (cont (iter1, pairs))

/-- [moulin_unaided::placement::pairs]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.pairs_loop0
  (iter : core.ops.range.Range Std.Usize) («stacks» : moulin_mpc.mac.Stacks)
  (copies : Std.Usize) (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => placement.pairs_loop0.body «stacks» copies iter1
      pairs1)
    (iter, pairs)

/-- [moulin_unaided::placement::pairs]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.pairs_loop1.body
  (twins : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← twins + i1
    let i3 ← 2#usize * i
    let i4 ← twins + i3
    let i5 ← i4 + 1#usize
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ i2, i5 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, pairs1))

/-- [moulin_unaided::placement::pairs]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.pairs_loop1
  (iter : core.ops.range.Range Std.Usize) (twins : Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => placement.pairs_loop1.body twins iter1 pairs1)
    (iter, pairs)

/-- [moulin_unaided::placement::pairs]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.pairs
  («stacks» : moulin_mpc.mac.Stacks) (copies : Std.Usize) (twins : Std.Usize)
  («end» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  let pairs ← moulin_mpc.mac.Stacks.pairs «stacks»
  let i ← moulin_mpc.mac.Stacks.count «stacks»
  let i1 ← twins - copies
  let i2 ← i * i1
  let pairs1 ←
    placement.pairs_loop0 { start := 0#usize, «end» := i2 } «stacks» copies
      pairs
  let i3 ← «end» - twins
  let i4 ← i3 / 2#usize
  placement.pairs_loop1 { start := 0#usize, «end» := i4 } twins pairs1

/-- [moulin_unaided::placement::{moulin_unaided::placement::Taken}::take]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Taken.take_loop.body
  («at» : Std.Usize) (self : placement.Taken) :
  Result (ControlFlow placement.Taken (alloc.vec.Vec Bool))
  := do
  let i := alloc.vec.Vec.len self
  if i <= «at»
  then let v ← alloc.vec.Vec.push self false
       ok (cont v)
  else ok (done self)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Taken}::take]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Taken.take_loop
  (self : placement.Taken) («at» : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun self1 => placement.Taken.take_loop.body «at» self1)
    self

/-- [moulin_unaided::placement::{moulin_unaided::placement::Taken}::take]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Taken.take
  (self : placement.Taken) («at» : Std.Usize) : Result placement.Taken := do
  let v ← placement.Taken.take_loop self «at»
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v «at»
  massert (¬ b)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v «at»
  let v1 := index_mut_back true
  ok v1

/-- [moulin_unaided::placement::{impl core::cmp::PartialEq<moulin_unaided::placement::Square> for moulin_unaided::placement::Square}::eq]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Square.Insts.CoreCmpPartialEqSquare.eq
  (self : placement.Square) (other : placement.Square) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [moulin_unaided::placement::free_squares]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.free_squares_loop0_loop0.body
  (free : Slice Std.U32) (square : placement.Square)
  (iter : core.ops.range.Range Std.Usize) («open» : placement.Taken)
  (v : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken ×
    Std.Usize) (placement.Taken × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («open», v))
  | some _ =>
    let b ←
      placement.Square.Insts.CoreCmpPartialEqSquare.eq square
        placement.Square.Opened
    let open1 ←
      if b
      then
        do
        let i ← Slice.index_usize free v
        let i1 ← lift (UScalar.cast .Usize i)
        placement.Taken.take «open» i1
      else ok «open»
    let v1 ← v + 1#usize
    ok (cont (iter1, open1, v1))

/-- [moulin_unaided::placement::free_squares]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.free_squares_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (free : Slice Std.U32)
  («open» : placement.Taken) (v : Std.Usize) (square : placement.Square) :
  Result (placement.Taken × Std.Usize)
  := do
  loop
    (fun (iter1, open1, v1) => placement.free_squares_loop0_loop0.body free
      square iter1 open1 v1)
    (iter, «open», v)

/-- [moulin_unaided::placement::free_squares]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.free_squares_loop0.body
  (regions : Slice placement.Region) (free : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) («open» : placement.Taken)
  (v : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken ×
    Std.Usize) placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «open»)
  | some i =>
    let r ← Slice.index_usize regions i
    let r1 ← Slice.index_usize regions i
    let (open1, v1) ←
      placement.free_squares_loop0_loop0
        { start := 0#usize, «end» := r1.count } free «open» v r.square
    ok (cont (iter1, open1, v1))

/-- [moulin_unaided::placement::free_squares]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.free_squares_loop0
  (iter : core.ops.range.Range Std.Usize) (regions : Slice placement.Region)
  (free : Slice Std.U32) («open» : placement.Taken) (v : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, open1, v1) => placement.free_squares_loop0.body regions free
      iter1 open1 v1)
    (iter, «open», v)

/-- [moulin_unaided::placement::free_squares]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.free_squares
  (regions : Slice placement.Region) (free : Slice Std.U32)
  («open» : placement.Taken) :
  Result placement.Taken
  := do
  let i := Slice.len regions
  placement.free_squares_loop0 { start := 0#usize, «end» := i } regions free
    «open» 0#usize

/-- [moulin_unaided::placement::{moulin_unaided::placement::Taken}::free]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Taken.free
  (self : placement.Taken) («at» : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self
  if «at» >= i
  then ok true
  else
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) self
        «at»
    ok (¬ b)

/-- [moulin_unaided::placement::free_slots]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.free_slots_loop0_loop0.body
  (slots : placement.Taken) (need : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (free : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some «at» =>
    let b ← placement.Taken.free slots «at»
    if b
    then
      let i := alloc.vec.Vec.len free
      if i < need
      then
        let i1 ← lift (UScalar.cast .U32 «at»)
        let free1 ← alloc.vec.Vec.push free i1
        ok (cont (iter1, free1))
      else ok (cont (iter1, free))
    else ok (cont (iter1, free))

/-- [moulin_unaided::placement::free_slots]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.free_slots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (need : Std.Usize) (free : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, free1) => placement.free_slots_loop0_loop0.body slots need
      iter1 free1)
    (iter, free)

/-- [moulin_unaided::placement::free_slots]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.free_slots_loop0.body
  (slots : placement.Taken) (squared : Slice Std.Usize) (need : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (free : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some i =>
    let i1 ← Slice.index_usize squared i
    let i2 ← moulin_mpc.layout.SLOTS * i1
    let i3 ← Slice.index_usize squared i
    let i4 ← i3 + 1#usize
    let i5 ← moulin_mpc.layout.SLOTS * i4
    let free1 ←
      placement.free_slots_loop0_loop0 { start := i2, «end» := i5 } slots need
        free
    ok (cont (iter1, free1))

/-- [moulin_unaided::placement::free_slots]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.free_slots_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (squared : Slice Std.Usize) (need : Std.Usize) (free : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, free1) => placement.free_slots_loop0.body slots squared need
      iter1 free1)
    (iter, free)

/-- [moulin_unaided::placement::free_slots]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.free_slots
  (slots : placement.Taken) (squared : Slice Std.Usize) (need : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let free := alloc.vec.Vec.with_capacity Std.U32 need
  let i := Slice.len squared
  placement.free_slots_loop0 { start := 0#usize, «end» := i } slots squared
    need free

/-- [moulin_unaided::placement::twin_squares]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.twin_squares_loop0_loop0.body
  (twins : Slice (Array Std.U32 2#usize)) (square : placement.Square)
  (iter : core.ops.range.Range Std.Usize) (asked : Slice Bool)
  («open» : placement.Taken) (v : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool) ×
    placement.Taken × Std.Usize) ((Slice Bool) × placement.Taken × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (asked, «open», v))
  | some _ =>
    let b ←
      placement.Square.Insts.CoreCmpPartialEqSquare.eq square
        placement.Square.Held
    let (asked1, open1, iter2) ←
      if b
      then
        do
        let a ← Slice.index_usize twins v
        let i ← Array.index_usize a 1#usize
        let i1 ← lift (UScalar.cast .Usize i)
        let i2 ← i1 / moulin_mpc.layout.SLOTS
        let s ← Slice.update asked i2 true
        ok (s, «open», iter1)
      else
        do
        let b1 ←
          placement.Square.Insts.CoreCmpPartialEqSquare.eq square
            placement.Square.Opened
        let (s, t) ←
          if b1
          then
            do
            let a ← Slice.index_usize twins v
            let i ← Array.index_usize a 0#usize
            let i1 ← lift (UScalar.cast .Usize i)
            let i2 ← i1 / moulin_mpc.layout.SLOTS
            let s1 ← Slice.update asked i2 true
            let a1 ← Slice.index_usize twins v
            let i3 ← Array.index_usize a1 0#usize
            let i4 ← lift (UScalar.cast .Usize i3)
            let open2 ← placement.Taken.take «open» i4
            ok (s1, open2)
          else ok (asked, «open»)
        ok (s, t, iter1)
    let v1 ← v + 1#usize
    ok (cont (iter2, asked1, open1, v1))

/-- [moulin_unaided::placement::twin_squares]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.twin_squares_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (twins : Slice (Array Std.U32 2#usize)) (asked : Slice Bool)
  («open» : placement.Taken) (v : Std.Usize) (square : placement.Square) :
  Result ((Slice Bool) × placement.Taken × Std.Usize)
  := do
  loop
    (fun (iter1, asked1, open1, v1) => placement.twin_squares_loop0_loop0.body
      twins square iter1 asked1 open1 v1)
    (iter, asked, «open», v)

/-- [moulin_unaided::placement::twin_squares]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.twin_squares_loop0.body
  (regions : Slice placement.Region) (twins : Slice (Array Std.U32 2#usize))
  (iter : core.ops.range.Range Std.Usize) (asked : Slice Bool)
  («open» : placement.Taken) (v : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool) ×
    placement.Taken × Std.Usize) ((Slice Bool) × placement.Taken))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (asked, «open»))
  | some i =>
    let r ← Slice.index_usize regions i
    let r1 ← Slice.index_usize regions i
    let (asked1, open1, v1) ←
      placement.twin_squares_loop0_loop0
        { start := 0#usize, «end» := r1.count } twins asked «open» v 
        r.square
    ok (cont (iter1, asked1, open1, v1))

/-- [moulin_unaided::placement::twin_squares]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.twin_squares_loop0
  (iter : core.ops.range.Range Std.Usize) (regions : Slice placement.Region)
  (twins : Slice (Array Std.U32 2#usize)) (asked : Slice Bool)
  («open» : placement.Taken) (v : Std.Usize) :
  Result ((Slice Bool) × placement.Taken)
  := do
  loop
    (fun (iter1, asked1, open1, v1) => placement.twin_squares_loop0.body
      regions twins iter1 asked1 open1 v1)
    (iter, asked, «open», v)

/-- [moulin_unaided::placement::twin_squares]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.twin_squares
  (regions : Slice placement.Region) (twins : Slice (Array Std.U32 2#usize))
  (asked : Slice Bool) («open» : placement.Taken) :
  Result ((Slice Bool) × placement.Taken)
  := do
  let i := Slice.len regions
  placement.twin_squares_loop0 { start := 0#usize, «end» := i } regions twins
    asked «open» 0#usize

/-- [moulin_unaided::placement::take_copies]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.take_copies_loop.body
  (met : Slice Std.U32) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (numbers : alloc.vec.Vec Std.U32) (count : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken ×
    (alloc.vec.Vec Std.U32) × Std.U32) ((alloc.vec.Vec Std.U32) ×
    placement.Taken))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numbers, slots))
  | some «at» =>
    let i ← Slice.index_usize met «at»
    if i != placement.UNMET
    then
      let i1 ← moulin_mpc.layout.SLOTS * first
      let i2 ← i1 + «at»
      let slots1 ← placement.Taken.take slots i2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          numbers «at»
      let count1 ← count + 1#u32
      let numbers1 := index_mut_back count
      ok (cont (iter1, slots1, numbers1, count1))
    else ok (cont (iter1, slots, numbers, count))

/-- [moulin_unaided::placement::take_copies]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.take_copies_loop
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (met : Slice Std.U32) (first : Std.Usize) (numbers : alloc.vec.Vec Std.U32)
  (count : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × placement.Taken)
  := do
  loop
    (fun (iter1, slots1, numbers1, count1) => placement.take_copies_loop.body
      met first iter1 slots1 numbers1 count1)
    (iter, slots, numbers, count)

/-- [moulin_unaided::placement::take_copies]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.take_copies
  (slots : placement.Taken) (met : Slice Std.U32) (first : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × placement.Taken)
  := do
  let i := Slice.len met
  let numbers ← alloc.vec.from_elem core.clone.CloneU32 placement.UNMET i
  let i1 := Slice.len met
  placement.take_copies_loop { start := 0#usize, «end» := i1 } slots met first
    numbers 0#u32

/-- [moulin_unaided::placement::met]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.met_loop.body
  (sets : Slice moulin_mpc.mac.Placed) (iter : core.ops.range.Range Std.Usize)
  (met : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done met)
  | some an =>
    let a ← an / moulin_core.dist.COORDINATES
    let n ← an % moulin_core.dist.COORDINATES
    let i ← n % moulin_mpc.mac.MASKS
    let i1 ← moulin_mpc.layout.SLOTS * i
    let i2 ← 3#usize * a
    let i3 ← 1#usize + i2
    let p ← Slice.index_usize sets i3
    let i4 ← moulin_mpc.mac.Placed.place p 0#usize n
    let i5 ← i4 % moulin_mpc.layout.SLOTS
    let «at» ← i1 + i5
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) met
        «at»
    let iter2 ←
      if i6 = placement.UNMET
      then ok iter1
      else
        do
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            met «at»
        let i8 ← lift (UScalar.cast .U32 n)
        massert (i7 = i8)
        ok iter1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        met «at»
    let i7 ← lift (UScalar.cast .U32 n)
    let met1 := index_mut_back i7
    ok (cont (iter2, met1))

/-- [moulin_unaided::placement::met]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.met_loop
  (iter : core.ops.range.Range Std.Usize) (sets : Slice moulin_mpc.mac.Placed)
  (met : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, met1) => placement.met_loop.body sets iter1 met1)
    (iter, met)

/-- [moulin_unaided::placement::met]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.met
  (sets : Slice moulin_mpc.mac.Placed) (attempts : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ←
    if attempts > 0#usize
    then moulin_mpc.layout.SLOTS * moulin_mpc.mac.MASKS
    else ok 0#usize
  let met ← alloc.vec.from_elem core.clone.CloneU32 placement.UNMET i
  let i1 ← attempts * moulin_core.dist.COORDINATES
  placement.met_loop { start := 0#usize, «end» := i1 } sets met

/-- [moulin_unaided::placement::opened_squares]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.opened_squares_loop0_loop0.body
  («open» : placement.Taken) (first_pair : Std.Usize) (i : Std.Usize)
  (base : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  (start : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (core.ops.range.Range Std.Usize))) × Std.Usize) (alloc.vec.Vec
    (Std.Usize × (core.ops.range.Range Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some c =>
    let opens : Bool ←
      if c < moulin_mpc.layout.SLOTS
      then do
           let i1 ← base + c
           let b ← placement.Taken.free «open» i1
           ok (¬ b)
      else ok false
    let start1 ←
      if opens
      then if start = moulin_mpc.layout.SLOTS
           then ok c
           else ok start
      else ok start
    if opens
    then ok (cont (iter1, runs, start1))
    else
      if start1 != moulin_mpc.layout.SLOTS
      then
        let i1 ← first_pair + i
        let runs1 ←
          alloc.vec.Vec.push runs (i1, ({ start := start1, «end» := c } :
            core.ops.range.Range Std.Usize))
        ok (cont (iter1, runs1, moulin_mpc.layout.SLOTS))
      else ok (cont (iter1, runs, start1))

/-- [moulin_unaided::placement::opened_squares]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.opened_squares_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («open» : placement.Taken)
  (first_pair : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  (i : Std.Usize) (base : Std.Usize) (start : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  := do
  loop
    (fun (iter1, runs1, start1) => placement.opened_squares_loop0_loop0.body
      «open» first_pair i base iter1 runs1 start1)
    (iter, runs, start)

/-- [moulin_unaided::placement::opened_squares]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.opened_squares_loop0.body
  («open» : placement.Taken) (squared : Slice Std.Usize)
  (first_pair : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (core.ops.range.Range Std.Usize)))) (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some i =>
    let i1 ← Slice.index_usize squared i
    let base ← moulin_mpc.layout.SLOTS * i1
    let i2 ← moulin_mpc.layout.SLOTS + 1#usize
    let runs1 ←
      placement.opened_squares_loop0_loop0 { start := 0#usize, «end» := i2 }
        «open» first_pair runs i base moulin_mpc.layout.SLOTS
    ok (cont (iter1, runs1))

/-- [moulin_unaided::placement::opened_squares]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.opened_squares_loop0
  (iter : core.ops.range.Range Std.Usize) («open» : placement.Taken)
  (squared : Slice Std.Usize) (first_pair : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result (alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  := do
  loop
    (fun (iter1, runs1) => placement.opened_squares_loop0.body «open» squared
      first_pair iter1 runs1)
    (iter, runs)

/-- [moulin_unaided::placement::opened_squares]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.opened_squares
  («open» : placement.Taken) (squared : Slice Std.Usize)
  (first_pair : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  := do
  let i := Slice.len squared
  placement.opened_squares_loop0 { start := 0#usize, «end» := i } «open»
    squared first_pair (alloc.vec.Vec.new (Std.Usize × (core.ops.range.Range
    Std.Usize)))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Taken}::empty]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Taken.empty_loop.body
  (self : placement.Taken) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some «at» =>
    let b ← placement.Taken.free self «at»
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Taken}::empty]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Taken.empty_loop
  (iter : core.ops.range.Range Std.Usize) (self : placement.Taken)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => placement.Taken.empty_loop.body self iter1 count1)
    (iter, count)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Taken}::empty]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Taken.empty
  (self : placement.Taken) (k : Std.Usize) : Result Std.Usize := do
  let i ← moulin_mpc.layout.SLOTS * k
  let i1 ← k + 1#usize
  let i2 ← moulin_mpc.layout.SLOTS * i1
  placement.Taken.empty_loop { start := i, «end» := i2 } self 0#usize

/-- [moulin_unaided::placement::SQUARED_EMPTY]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.SQUARED_EMPTY : Std.Usize := 5461#usize

/-- [moulin_unaided::placement::squared]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.squared_loop0.body
  (slots : placement.Taken) (asked : Slice Bool) (need : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (squared : alloc.vec.Vec Std.Usize)
  («have» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) ((alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (squared, «have»))
  | some k =>
    let empty ← placement.Taken.empty slots k
    let b ← Slice.index_usize asked k
    if b
    then
      let squared1 ← alloc.vec.Vec.push squared k
      let have1 ← «have» + empty
      ok (cont (iter1, squared1, have1))
    else
      if empty >= placement.SQUARED_EMPTY
      then
        if «have» < need
        then
          let squared1 ← alloc.vec.Vec.push squared k
          let have1 ← «have» + empty
          ok (cont (iter1, squared1, have1))
        else ok (cont (iter1, squared, «have»))
      else ok (cont (iter1, squared, «have»))

/-- [moulin_unaided::placement::squared]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.squared_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (asked : Slice Bool) (need : Std.Usize) (squared : alloc.vec.Vec Std.Usize)
  («have» : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, squared1, have1) => placement.squared_loop0.body slots asked
      need iter1 squared1 have1)
    (iter, squared, «have»)

/-- [moulin_unaided::placement::squared]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.squared_loop1.body
  (need : Std.Usize) (squared : alloc.vec.Vec Std.Usize) («have» : Std.Usize)
  (next : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize)
    (alloc.vec.Vec Std.Usize))
  := do
  if «have» < need
  then
    let squared1 ← alloc.vec.Vec.push squared next
    let next1 ← next + 1#usize
    let have1 ← «have» + moulin_mpc.layout.SLOTS
    ok (cont (squared1, have1, next1))
  else ok (done squared)

/-- [moulin_unaided::placement::squared]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.squared_loop1
  (need : Std.Usize) (squared : alloc.vec.Vec Std.Usize) («have» : Std.Usize)
  (next : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (squared1, have1, next1) => placement.squared_loop1.body need squared1
      have1 next1)
    (squared, «have», next)

/-- [moulin_unaided::placement::squared]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.squared
  (slots : placement.Taken) (asked : Slice Bool) (need : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len asked
  let (squared, «have») ←
    placement.squared_loop0 { start := 0#usize, «end» := i } slots asked need
      (alloc.vec.Vec.new Std.Usize) 0#usize
  let next := Slice.len asked
  placement.squared_loop1 need squared «have» next

/-- [moulin_unaided::placement::total]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.total_loop.body
  (regions : Slice placement.Region) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let r ← Slice.index_usize regions i
    let sum1 ← sum + r.count
    ok (cont (iter1, sum1))

/-- [moulin_unaided::placement::total]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.total_loop
  (iter : core.ops.range.Range Std.Usize) (regions : Slice placement.Region)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => placement.total_loop.body regions iter1 sum1)
    (iter, sum)

/-- [moulin_unaided::placement::total]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.total (regions : Slice placement.Region) : Result Std.Usize := do
  let i := Slice.len regions
  placement.total_loop { start := 0#usize, «end» := i } regions 0#usize

/-- Trait implementation: [moulin_unaided::placement::{impl core::cmp::PartialEq<moulin_unaided::placement::Square> for moulin_unaided::placement::Square}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
impl_def placement.Square.Insts.CoreCmpPartialEqSquare : core.cmp.PartialEq
  placement.Square placement.Square := {
  eq := placement.Square.Insts.CoreCmpPartialEqSquare.eq
  ne := core.cmp.PartialEq.ne.trait_default
    placement.Square.Insts.CoreCmpPartialEqSquare
}

/-- [moulin_unaided::placement::twin_slots]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.twin_slots_loop0.body
  (twins : Slice placement.Region) (iter : core.ops.range.Range Std.Usize)
  (unasked : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done unasked)
  | some i =>
    let r ← Slice.index_usize twins i
    let b ←
      core.cmp.PartialEq.ne.trait_default
        placement.Square.Insts.CoreCmpPartialEqSquare r.square
        placement.Square.Opened
    if b
    then
      let r1 ← Slice.index_usize twins i
      let unasked1 ← unasked + r1.count
      ok (cont (iter1, unasked1))
    else ok (cont (iter1, unasked))

/-- [moulin_unaided::placement::twin_slots]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.twin_slots_loop0
  (iter : core.ops.range.Range Std.Usize) (twins : Slice placement.Region)
  (unasked : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, unasked1) => placement.twin_slots_loop0.body twins iter1
      unasked1)
    (iter, unasked)

/-- [moulin_unaided::placement::twin_slots]: loop body 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.twin_slots_loop1_loop0.body
  («stacks» : moulin_mpc.mac.Stacks) (unasked : Std.Usize) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 2#usize))) (alloc.vec.Vec (Array Std.U32 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some l =>
    let i := alloc.vec.Vec.len slots
    if i < unasked
    then
      let i1 ← moulin_mpc.mac.Stacks.key «stacks» place l
      let i2 ← lift (UScalar.cast .U32 i1)
      let i3 ← moulin_mpc.mac.Stacks.mask «stacks» place l
      let i4 ← lift (UScalar.cast .U32 i3)
      let slots1 ←
        alloc.vec.Vec.push slots (Array.make 2#usize [ i2, i4 ] : Array Std.U32
          2#usize)
      ok (cont (iter1, slots1))
    else ok (cont (iter1, slots))

/-- [moulin_unaided::placement::twin_slots]: loop 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.twin_slots_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) («stacks» : moulin_mpc.mac.Stacks)
  (unasked : Std.Usize) (slots : alloc.vec.Vec (Array Std.U32 2#usize))
  (place : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, slots1) => placement.twin_slots_loop1_loop0.body «stacks»
      unasked place iter1 slots1)
    (iter, slots)

/-- [moulin_unaided::placement::twin_slots]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.twin_slots_loop1.body
  («stacks» : moulin_mpc.mac.Stacks) (places : placement.Taken)
  (unasked : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 2#usize))) (alloc.vec.Vec (Array Std.U32 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some place =>
    let b ← placement.Taken.free places place
    if b
    then
      let i ← moulin_mpc.mac.Stacks.masks_at «stacks» place
      let slots1 ←
        placement.twin_slots_loop1_loop0 { start := 0#usize, «end» := i }
          «stacks» unasked slots place
      ok (cont (iter1, slots1))
    else ok (cont (iter1, slots))

/-- [moulin_unaided::placement::twin_slots]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.twin_slots_loop1
  (iter : core.ops.range.Range Std.Usize) («stacks» : moulin_mpc.mac.Stacks)
  (places : placement.Taken) (unasked : Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, slots1) => placement.twin_slots_loop1.body «stacks» places
      unasked iter1 slots1)
    (iter, slots)

/-- [moulin_unaided::placement::twin_slots]: loop body 3:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.twin_slots_loop2.body
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 2#usize))) (alloc.vec.Vec (Array Std.U32 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some v =>
    let i ← v / moulin_mpc.layout.SLOTS
    let i1 ← 2#usize * i
    let i2 ← first + i1
    let i3 ← moulin_mpc.layout.SLOTS * i2
    let i4 ← v % moulin_mpc.layout.SLOTS
    let left ← i3 + i4
    let i5 ← lift (UScalar.cast .U32 left)
    let i6 ← left + moulin_mpc.layout.SLOTS
    let i7 ← lift (UScalar.cast .U32 i6)
    let slots1 ←
      alloc.vec.Vec.push slots (Array.make 2#usize [ i5, i7 ] : Array Std.U32
        2#usize)
    ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::twin_slots]: loop 3:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.twin_slots_loop2
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, slots1) => placement.twin_slots_loop2.body first iter1 slots1)
    (iter, slots)

/-- [moulin_unaided::placement::twin_slots]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.twin_slots
  (twins : Slice placement.Region) («stacks» : moulin_mpc.mac.Stacks)
  (places : placement.Taken) (first : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U32 2#usize)) × Std.Usize)
  := do
  let i := Slice.len twins
  let unasked ←
    placement.twin_slots_loop0 { start := 0#usize, «end» := i } twins 0#usize
  let i1 ← moulin_mpc.mac.Stacks.count «stacks»
  let i2 ← moulin_mpc.layout.SLOTS * i1
  let slots ←
    placement.twin_slots_loop1 { start := 0#usize, «end» := i2 } «stacks»
      places unasked (alloc.vec.Vec.new (Array Std.U32 2#usize))
  let i3 ← placement.total twins
  let i4 := alloc.vec.Vec.len slots
  let rest ← i3 - i4
  let slots1 ←
    placement.twin_slots_loop2 { start := 0#usize, «end» := rest } first slots
  let i5 ← core.num.Usize.div_ceil rest moulin_mpc.layout.SLOTS
  let i6 ← 2#usize * i5
  ok (slots1, i6)

/-- [moulin_unaided::placement::take_rows]: loop body 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.take_rows_loop0_loop0_loop0.body
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some l =>
    let w ← moulin_mpc.mac.Placed.key_beside set r k l
    let i ← lift (UScalar.cast .Usize w)
    let slots1 ← placement.Taken.take slots i
    ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::take_rows]: loop 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.take_rows_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) (k : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.take_rows_loop0_loop0_loop0.body set r k
      iter1 slots1)
    (iter, slots)

/-- [moulin_unaided::placement::take_rows]: loop body 3:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.take_rows_loop0_loop0_loop1.body
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some l =>
    let w ← moulin_mpc.mac.Placed.key_beside set r k l
    let i ← lift (UScalar.cast .Usize w)
    let slots1 ← placement.Taken.take slots i
    ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::take_rows]: loop 3:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.take_rows_loop0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) (k : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.take_rows_loop0_loop0_loop1.body set r k
      iter1 slots1)
    (iter, slots)

/-- [moulin_unaided::placement::take_rows]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.take_rows_loop0_loop0.body
  (set : moulin_mpc.mac.Placed) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some k =>
    let w ← moulin_mpc.mac.Placed.mask set r k
    let i ← lift (UScalar.cast .Usize w)
    let slots1 ← placement.Taken.take slots i
    if k = 0#usize
    then
      let slots2 ←
        placement.take_rows_loop0_loop0_loop0
          { start := 0#usize, «end» := moulin_mpc.mac.KEYS } slots1 set r k
      ok (cont (iter1, slots2))
    else
      let i1 ← moulin_mpc.mac.Placed.place set r k
      let i2 ← k - 1#usize
      let i3 ← moulin_mpc.mac.Placed.place set r i2
      if i1 != i3
      then
        let slots2 ←
          placement.take_rows_loop0_loop0_loop1
            { start := 0#usize, «end» := moulin_mpc.mac.KEYS } slots1 set r k
        ok (cont (iter1, slots2))
      else ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::take_rows]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.take_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.take_rows_loop0_loop0.body set r iter1
      slots1)
    (iter, slots)

/-- [moulin_unaided::placement::take_rows]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.take_rows_loop0.body
  (set : moulin_mpc.mac.Placed) (iter : core.ops.range.Range Std.Usize)
  (slots : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some r =>
    let i ← moulin_mpc.mac.Placed.impl.masks set
    let slots1 ←
      placement.take_rows_loop0_loop0 { start := 0#usize, «end» := i } slots
        set r
    ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::take_rows]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.take_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (set : moulin_mpc.mac.Placed) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.take_rows_loop0.body set iter1 slots1)
    (iter, slots)

/-- [moulin_unaided::placement::take_rows]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.take_rows
  (slots : placement.Taken) (set : moulin_mpc.mac.Placed) :
  Result placement.Taken
  := do
  let i ← moulin_mpc.mac.Placed.impl.rows set
  placement.take_rows_loop0 { start := 0#usize, «end» := i } slots set

/-- [moulin_unaided::placement::places_for]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.places_for
  (set : placement.Set) (masks : Std.Usize) : Result Std.Usize := do
  let i ← core.num.Usize.div_ceil set.masks masks
  set.rows * i

/-- [moulin_unaided::placement::ATTEMPT_PLACES]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.ATTEMPT_PLACES : Result Std.Usize := do
  let i ← placement.TEST_ROW_MASKS
  let i1 ← i / moulin_mpc.mac.MASKS
  let i2 ← moulin_core.dist.CELLS / moulin_mpc.mac.MASKS
  let i3 ← i1 + i2
  i3 + placement.DIGIT_ROWS

/-- [moulin_unaided::placement::grid]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.grid (i : Std.Usize) : Result Std.Usize := do
  let i1 ← placement.KEY_ROWS
  let i2 ← 3#usize * i1
  let i3 ← placement.ATTEMPT_PLACES
  let i4 ← core.num.Usize.div_ceil i2 i3
  let run ← i4 + i
  let i5 ← placement.ATTEMPT_PLACES
  let runs ← moulin_mpc.layout.SLOTS / i5
  let i6 ← run / runs
  let i7 ← moulin_mpc.layout.SLOTS * i6
  let i8 ← run % runs
  let i9 ← placement.ATTEMPT_PLACES
  let i10 ← i9 * i8
  i7 + i10

/-- [moulin_unaided::placement::{moulin_unaided::placement::Taken}::first]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Taken.first_loop.body
  (count : Std.Usize) (self : placement.Taken) (found : alloc.vec.Vec Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow (placement.Taken × (alloc.vec.Vec Std.U32) × Std.Usize)
    ((alloc.vec.Vec Std.U32) × placement.Taken))
  := do
  let i := alloc.vec.Vec.len found
  if i < count
  then
    let b ← placement.Taken.free self «at»
    let (self1, found1) ←
      if b
      then
        do
        let self2 ← placement.Taken.take self «at»
        let i1 ← lift (UScalar.cast .U32 «at»)
        let found2 ← alloc.vec.Vec.push found i1
        ok (self2, found2)
      else ok (self, found)
    let at1 ← «at» + 1#usize
    ok (cont (self1, found1, at1))
  else ok (done (found, self))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Taken}::first]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Taken.first_loop
  (self : placement.Taken) (count : Std.Usize) (found : alloc.vec.Vec Std.U32)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × placement.Taken)
  := do
  loop
    (fun (self1, found1, at1) => placement.Taken.first_loop.body count self1
      found1 at1)
    (self, found, «at»)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Taken}::first]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Taken.first
  (self : placement.Taken) (first : Std.Usize) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × placement.Taken)
  := do
  let found := alloc.vec.Vec.with_capacity Std.U32 count
  placement.Taken.first_loop self count found first

/-- [moulin_unaided::placement::fixed_places]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.fixed_places_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec placement.Set)
  (iter : core.ops.range.Range Std.Usize) (taken : placement.Taken)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Std.Usize) (placement.Taken ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (taken, places, next))
  | some s =>
    let set ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice placement.Set)
        v s
    let (least, count) ←
      match set.at with
      | placement.At.Next =>
        do
        let i1 ← placement.places_for set i
        ok (0#usize, i1)
      | placement.At.Grid i1 =>
        do
        let i2 ← placement.grid i1
        let i3 ← placement.places_for set i
        ok (i2, i3)
      | placement.At.Spare => ok (0#usize, 0#usize)
    let next1 ← if least > next
                then ok least
                else ok next
    let (v1, taken1) ← placement.Taken.first taken next1 count
    let places1 ← alloc.vec.Vec.push places v1
    let next2 ← next1 + count
    ok (cont (iter1, taken1, places1, next2))

/-- [moulin_unaided::placement::fixed_places]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.fixed_places_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec placement.Set) (taken : placement.Taken)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (next : Std.Usize) :
  Result (placement.Taken × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, taken1, places1, next1) => placement.fixed_places_loop.body i
      v iter1 taken1 places1 next1)
    (iter, taken, places, next)

/-- [moulin_unaided::placement::fixed_places]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.fixed_places
  (needs : placement.Needs) (taken : placement.Taken) :
  Result (((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Std.Usize) ×
    placement.Taken)
  := do
  let i := alloc.vec.Vec.len needs.sets
  let places := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i
  let i1 := alloc.vec.Vec.len needs.sets
  let (taken1, places1, next) ←
    placement.fixed_places_loop { start := 0#usize, «end» := i1 } needs.masks
      needs.sets taken places 0#usize
  ok ((places1, next), taken1)

/-- [moulin_unaided::placement::place]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.place_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec placement.Set) (fixed : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (taken : placement.Taken)
  (spare : Std.Usize) (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken ×
    Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (placement.Taken ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (taken, places))
  | some s =>
    let set ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice placement.Set)
        v s
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) places s
    let b ← alloc.vec.Vec.is_empty Global v1
    if b
    then
      let i1 ← placement.places_for set i
      let (v2, taken1) ← placement.Taken.first taken spare i1
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) places s
      let places1 := index_mut_back v2
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) places1 s
      let v4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) places1 s
      let i2 := alloc.vec.Vec.len v4
      let i3 ← i2 - 1#usize
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v3
          i3
      let i5 ← lift (UScalar.cast .Usize i4)
      let spare1 ← i5 + 1#usize
      if set.masks = 1#usize
      then ok (cont (iter1, taken1, spare1, places1))
      else
        let i6 ← moulin_mpc.layout.SLOTS * fixed
        massert (spare1 <= i6)
        ok (cont (iter1, taken1, spare1, places1))
    else ok (cont (iter1, taken, spare, places))

/-- [moulin_unaided::placement::place]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.place_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec placement.Set) (taken : placement.Taken)
  (spare : Std.Usize) (places : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (fixed : Std.Usize) :
  Result (placement.Taken × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, taken1, spare1, places1) => placement.place_loop0.body i v
      fixed iter1 taken1 spare1 places1)
    (iter, taken, spare, places)

/-- [moulin_unaided::placement::place]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.place_loop1.body
  (i : Std.Usize) (fixed : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (masks : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some stack =>
    if stack < fixed
    then let masks1 ← alloc.vec.Vec.push masks i
         ok (cont (iter1, masks1))
    else
      let masks1 ← alloc.vec.Vec.push masks 1#usize
      ok (cont (iter1, masks1))

/-- [moulin_unaided::placement::place]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.place_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (fixed : Std.Usize)
  (masks : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, masks1) => placement.place_loop1.body i fixed iter1 masks1)
    (iter, masks)

/-- [moulin_unaided::placement::place]: loop body 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.place_loop2.body
  (v : alloc.vec.Vec placement.Set)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  («stacks» : moulin_mpc.mac.Stacks) (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec moulin_mpc.mac.Placed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.mac.Placed)) (alloc.vec.Vec moulin_mpc.mac.Placed))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some s =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) places s
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice placement.Set)
        v s
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice placement.Set)
        v s
    let p ← moulin_mpc.mac.Placed.new «stacks» v2 s1.rows s2.masks
    let sets1 ← alloc.vec.Vec.push sets p
    ok (cont (iter1, sets1))

/-- [moulin_unaided::placement::place]: loop 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.place_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec placement.Set)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  («stacks» : moulin_mpc.mac.Stacks)
  (sets : alloc.vec.Vec moulin_mpc.mac.Placed) :
  Result (alloc.vec.Vec moulin_mpc.mac.Placed)
  := do
  loop
    (fun (iter1, sets1) => placement.place_loop2.body v places «stacks» iter1
      sets1)
    (iter, sets)

/-- [moulin_unaided::placement::place]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.place
  (needs : placement.Needs) :
  Result ((alloc.vec.Vec moulin_mpc.mac.Placed) × moulin_mpc.mac.Stacks ×
    placement.Taken)
  := do
  let ((places, «end»), taken) ←
    placement.fixed_places needs (alloc.vec.Vec.new Bool)
  let fixed ← core.num.Usize.div_ceil «end» moulin_mpc.layout.SLOTS
  let i := alloc.vec.Vec.len needs.sets
  let (taken1, places1) ←
    placement.place_loop0 { start := 0#usize, «end» := i } needs.masks
      needs.sets taken 0#usize places fixed
  let i1 := alloc.vec.Vec.len taken1
  let i2 ← core.num.Usize.div_ceil i1 moulin_mpc.layout.SLOTS
  let masks ←
    placement.place_loop1 { start := 0#usize, «end» := i2 } needs.masks fixed
      (alloc.vec.Vec.new Std.Usize)
  let s := alloc.vec.Vec.deref masks
  let «stacks» ← moulin_mpc.mac.Stacks.new s
  let i3 := alloc.vec.Vec.len needs.sets
  let sets := alloc.vec.Vec.with_capacity moulin_mpc.mac.Placed i3
  let i4 := alloc.vec.Vec.len needs.sets
  let sets1 ←
    placement.place_loop2 { start := 0#usize, «end» := i4 } needs.sets places1
      «stacks» sets
  ok (sets1, «stacks», taken1)

/-- [moulin_unaided::placement::starts]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.starts_loop.body
  (regions : Slice placement.Region) (iter : core.ops.range.Range Std.Usize)
  (starts : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done starts)
  | some i =>
    let starts1 ← alloc.vec.Vec.push starts next
    let r ← Slice.index_usize regions i
    let next1 ← next + r.count
    ok (cont (iter1, starts1, next1))

/-- [moulin_unaided::placement::starts]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.starts_loop
  (iter : core.ops.range.Range Std.Usize) (regions : Slice placement.Region)
  (starts : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, starts1, next1) => placement.starts_loop.body regions iter1
      starts1 next1)
    (iter, starts, next)

/-- [moulin_unaided::placement::starts]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.starts
  (regions : Slice placement.Region) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len regions
  let starts := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len regions
  placement.starts_loop { start := 0#usize, «end» := i1 } regions starts
    0#usize

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::new]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.new_loop0.body
  (sets : alloc.vec.Vec moulin_mpc.mac.Placed)
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) sets s
    let slots1 ← placement.take_rows slots p
    ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::new]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec moulin_mpc.mac.Placed) (slots : placement.Taken) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.Placement.new_loop0.body sets iter1
      slots1)
    (iter, slots)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::new]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.new_loop1.body
  (twins : alloc.vec.Vec (Array Std.U32 2#usize))
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some v =>
    let i ← v / 2#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        2#usize)) twins i
    let i1 ← v % 2#usize
    let i2 ← Array.index_usize a i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let slots1 ← placement.Taken.take slots i3
    ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::new]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.new_loop1
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (twins : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.Placement.new_loop1.body twins iter1
      slots1)
    (iter, slots)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::new]: loop body 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.new_loop2.body
  (squared : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) (ciphertexts : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.Usize 2#usize))
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, ciphertexts))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        squared i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        squared i
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ i1, i2 ] : Array Std.Usize
        2#usize)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        squared i
    if i3 >= ciphertexts
    then
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          squared i
      let ciphertexts1 ← i4 + 1#usize
      ok (cont (iter1, pairs1, ciphertexts1))
    else ok (cont (iter1, pairs1, ciphertexts))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::new]: loop 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.new_loop2
  (iter : core.ops.range.Range Std.Usize) (squared : alloc.vec.Vec Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) (ciphertexts : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, pairs1, ciphertexts1) => placement.Placement.new_loop2.body
      squared iter1 pairs1 ciphertexts1)
    (iter, pairs, ciphertexts)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::new]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.new
  (needs : placement.Needs) : Result placement.Placement := do
  let (sets, «stacks», places) ← placement.place needs
  let copies ← moulin_mpc.mac.Stacks.ciphertexts «stacks»
  let i := alloc.vec.Vec.len sets
  let slots ←
    placement.Placement.new_loop0 { start := 0#usize, «end» := i } sets
      (alloc.vec.Vec.new Bool)
  let s := alloc.vec.Vec.deref sets
  let met ← placement.met s needs.attempts
  let s1 := alloc.vec.Vec.deref met
  let (copy_numbers, slots1) ← placement.take_copies slots s1 copies
  let i1 := alloc.vec.Vec.len met
  let i2 ← i1 / moulin_mpc.layout.SLOTS
  let first_twin ← copies + i2
  let s2 := alloc.vec.Vec.deref needs.twins
  let (twins, twin_ciphertexts) ←
    placement.twin_slots s2 «stacks» places first_twin
  let i3 := alloc.vec.Vec.len twins
  let i4 ← 2#usize * i3
  let slots2 ←
    placement.Placement.new_loop1 { start := 0#usize, «end» := i4 } slots1
      twins
  let fixed ← first_twin + twin_ciphertexts
  let (plain, slots3) ← placement.Taken.first slots2 0#usize needs.plain
  let i5 := alloc.vec.Vec.len slots3
  let i6 ← moulin_mpc.layout.SLOTS * fixed
  massert (i5 <= i6)
  let asked ← alloc.vec.from_elem core.clone.CloneBool false fixed
  let s3 := alloc.vec.Vec.deref needs.free
  let need ← placement.total s3
  let s4 := alloc.vec.Vec.deref needs.twins
  let s5 := alloc.vec.Vec.deref twins
  let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut asked)
  let (s7, «open») ← placement.twin_squares s4 s5 s6 (alloc.vec.Vec.new Bool)
  let asked1 := deref_mut_back s7
  let s8 := alloc.vec.Vec.deref asked1
  let squared ← placement.squared slots3 s8 need
  let s9 := alloc.vec.Vec.deref squared
  let free ← placement.free_slots slots3 s9 need
  let s10 := alloc.vec.Vec.deref needs.free
  let s11 := alloc.vec.Vec.deref free
  let open1 ← placement.free_squares s10 s11 «open»
  let pairs ← placement.pairs «stacks» copies first_twin fixed
  let s12 := alloc.vec.Vec.deref squared
  let i7 := alloc.vec.Vec.len pairs
  let opened ← placement.opened_squares open1 s12 i7
  let i8 := alloc.vec.Vec.len squared
  let (pairs1, ciphertexts) ←
    placement.Placement.new_loop2 { start := 0#usize, «end» := i8 } squared
      pairs fixed
  let s13 := alloc.vec.Vec.deref pairs1
  let s14 := alloc.vec.Vec.deref opened
  let layout ←
    moulin_mpc.layout.Layout.new ciphertexts s13 s14 needs.tosses
      needs.attempts
  let s15 := alloc.vec.Vec.deref needs.twins
  let twin_starts ← placement.starts s15
  let s16 := alloc.vec.Vec.deref needs.free
  let free_starts ← placement.starts s16
  ok
    {
      layout,
      sets,
      copies,
      met,
      copy_numbers,
      twins,
      plain,
      free,
      twin_starts,
      free_starts
    }

/-- [moulin_unaided::placement::region]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.region
  (count : Std.Usize) (square : placement.Square) :
  Result placement.Region
  := do
  ok { count, square }

/-- [moulin_unaided::placement::set]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.set
  (rows : Std.Usize) (masks : Std.Usize) («at» : placement.At) :
  Result placement.Set
  := do
  ok { rows, masks, «at» }

/-- [moulin_unaided::placement::ATTEMPT_SIGNS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.ATTEMPT_SIGNS : Result Std.Usize := do
  let i ← moulin_core.dist.NUMBERS * moulin_core.dist.NUMBER_BITS
  let i1 ← i + moulin_core.dist.NOISE_BITS
  let i2 ← moulin_core.dist.CANDIDATES * moulin_core.dist.CANDIDATE_BITS
  i1 + i2

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.batch_loop0.body
  (iter : core.ops.range.Range Std.Usize) (sets : alloc.vec.Vec placement.Set)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    placement.Set)) (alloc.vec.Vec placement.Set))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some i =>
    let i1 ← placement.TEST_ROW_MASKS
    let s ← placement.set 1#usize i1 (placement.At.Grid i)
    let sets1 ← alloc.vec.Vec.push sets s
    let s1 ← placement.set 1#usize moulin_core.dist.CELLS (placement.At.Grid i)
    let sets2 ← alloc.vec.Vec.push sets1 s1
    let s2 ← placement.set placement.DIGIT_ROWS 3#usize (placement.At.Grid i)
    let sets3 ← alloc.vec.Vec.push sets2 s2
    ok (cont (iter1, sets3))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.batch_loop0
  (iter : core.ops.range.Range Std.Usize) (sets : alloc.vec.Vec placement.Set)
  :
  Result (alloc.vec.Vec placement.Set)
  := do
  loop
    (fun (iter1, sets1) => placement.Placement.batch_loop0.body iter1 sets1)
    (iter, sets)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.batch_loop1.body
  (iter : core.ops.range.Range Std.Usize) (sets : alloc.vec.Vec placement.Set)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    placement.Set)) (alloc.vec.Vec placement.Set))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some _ =>
    let s ← placement.set placement.COVER_ROWS 1#usize placement.At.Spare
    let sets1 ← alloc.vec.Vec.push sets s
    ok (cont (iter1, sets1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.batch_loop1
  (iter : core.ops.range.Range Std.Usize) (sets : alloc.vec.Vec placement.Set)
  :
  Result (alloc.vec.Vec placement.Set)
  := do
  loop
    (fun (iter1, sets1) => placement.Placement.batch_loop1.body iter1 sets1)
    (iter, sets)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]: loop body 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.batch_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (twins : alloc.vec.Vec placement.Region)
  (free : alloc.vec.Vec placement.Region) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    placement.Region) × (alloc.vec.Vec placement.Region)) ((alloc.vec.Vec
    placement.Region) × (alloc.vec.Vec placement.Region)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (twins, free))
  | some _ =>
    let i ← moulin_core.dist.BLOCK
    let r ← placement.region i placement.Square.Unasked
    let twins1 ← alloc.vec.Vec.push twins r
    let i1 ← placement.BLOCK_RUNS
    let i2 ← moulin_core.dist.BLOCK
    let i3 ← i1 * i2
    let r1 ← placement.region i3 placement.Square.Opened
    let free1 ← alloc.vec.Vec.push free r1
    ok (cont (iter1, twins1, free1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]: loop 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.batch_loop2
  (iter : core.ops.range.Range Std.Usize)
  (twins : alloc.vec.Vec placement.Region)
  (free : alloc.vec.Vec placement.Region) :
  Result ((alloc.vec.Vec placement.Region) × (alloc.vec.Vec placement.Region))
  := do
  loop
    (fun (iter1, twins1, free1) => placement.Placement.batch_loop2.body iter1
      twins1 free1)
    (iter, twins, free)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]: loop body 3:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.batch_loop3.body
  (iter : core.ops.range.Range Std.Usize)
  (twins : alloc.vec.Vec placement.Region) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    placement.Region)) (alloc.vec.Vec placement.Region))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done twins)
  | some _ =>
    let i ← moulin_core.dist.BLOCK
    let r ← placement.region i placement.Square.Opened
    let twins1 ← alloc.vec.Vec.push twins r
    ok (cont (iter1, twins1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]: loop 3:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.batch_loop3
  (iter : core.ops.range.Range Std.Usize)
  (twins : alloc.vec.Vec placement.Region) :
  Result (alloc.vec.Vec placement.Region)
  := do
  loop
    (fun (iter1, twins1) => placement.Placement.batch_loop3.body iter1 twins1)
    (iter, twins)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]: loop body 4:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.batch_loop4.body
  (iter : core.ops.range.Range Std.Usize)
  (free : alloc.vec.Vec placement.Region) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    placement.Region)) (alloc.vec.Vec placement.Region))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some _ =>
    let i ← placement.ATTEMPT_SIGNS
    let r ← placement.region i placement.Square.Opened
    let free1 ← alloc.vec.Vec.push free r
    let r1 ←
      placement.region moulin_mpc.gadgets.NOISE_MASKS placement.Square.Held
    let free2 ← alloc.vec.Vec.push free1 r1
    ok (cont (iter1, free2))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]: loop 4:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.batch_loop4
  (iter : core.ops.range.Range Std.Usize)
  (free : alloc.vec.Vec placement.Region) :
  Result (alloc.vec.Vec placement.Region)
  := do
  loop
    (fun (iter1, free1) => placement.Placement.batch_loop4.body iter1 free1)
    (iter, free)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.batch
  (attempts : Std.Usize) : Result placement.Placement := do
  massert (attempts > 0#usize)
  let i ← moulin_core.dist.ATTEMPTS
  let i1 ← attempts / i
  let i2 ← moulin_core.dist.ATTEMPTS
  let i3 ← i1 * i2
  massert (i3 = attempts)
  let i4 ← placement.KEY_ROWS
  let s ← placement.set i4 9#usize placement.At.Next
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array placement.Set
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let sets ←
    placement.Placement.batch_loop0 { start := 0#usize, «end» := attempts } ret
  let s1 ← placement.set 1#usize placement.KEY_VECTOR placement.At.Spare
  let sets1 ← alloc.vec.Vec.push sets s1
  let sets2 ←
    placement.Placement.batch_loop1 { start := 0#usize, «end» := attempts }
      sets1
  let i5 ← moulin_core.dist.ATTEMPTS
  let i6 ← attempts / i5
  let (twins, free) ←
    placement.Placement.batch_loop2 { start := 0#usize, «end» := i6 }
      (alloc.vec.Vec.new placement.Region) (alloc.vec.Vec.new placement.Region)
  let i7 ← moulin_core.dist.ATTEMPTS
  let i8 ← attempts / i7
  let twins1 ←
    placement.Placement.batch_loop3 { start := 0#usize, «end» := i8 } twins
  let free1 ←
    placement.Placement.batch_loop4 { start := 0#usize, «end» := attempts }
      free
  placement.Placement.new
    {
      masks := moulin_mpc.mac.MASKS,
      sets := sets2,
      twins := twins1,
      plain := placement.KEY_VECTOR,
      free := free1,
      tosses := 3#usize,
      attempts
    }

/-- [moulin_unaided::placement::DEAL_SUMS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.DEAL_SUMS : Std.Usize := 6#usize

/-- [moulin_unaided::placement::T_MASKS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.T_MASKS : Std.Usize := 8#usize

/-- [moulin_unaided::placement::T_ROWS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.T_ROWS : Std.Usize := 512#usize

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::candidate_bits]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.candidate_bits
  (self : placement.Placement) (program : moulin_mpc.program.Program)
  (c : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← moulin_core.dist.CANDIDATE_BITS * c
  placement.Placement.impl.free self program 2#usize i
    moulin_core.dist.CANDIDATE_BITS

/-- [moulin_unaided::placement::KEY_CANDIDATES]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.KEY_CANDIDATES : Std.Usize := 6#usize

/-- [moulin_unaided::placement::KEY_TEST_MASKS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.KEY_TEST_MASKS : Std.Usize := 649#usize

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::test_masks]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.test_masks
  (self : placement.Placement) (program : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  placement.Placement.impl.free self program 3#usize 0#usize
    placement.KEY_TEST_MASKS

/-- [moulin_unaided::placement::QUOTIENT_BITS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.QUOTIENT_BITS : Std.Usize := 20#usize

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::quotient_bits]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.quotient_bits
  (self : placement.Placement) (program : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← 1536#usize * placement.QUOTIENT_BITS
  placement.Placement.impl.free self program 1#usize 0#usize i

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::key_signs]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.key_signs
  (self : placement.Placement) (program : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  placement.Placement.impl.free self program 0#usize 0#usize
    moulin_core.params.WIDE_KEY_SIGNS

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::sum_masks]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.sum_masks
  (self : placement.Placement) (program : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i := alloc.vec.Vec.len self.plain
  let i1 ← placement.KEY_WITH_MACS
  if i > i1
  then
    let i2 ← placement.KEY_WITH_MACS
    placement.Placement.impl.plain self program i2 placement.DEAL_SUMS
  else placement.Placement.impl.plain self program 0#usize placement.DEAL_SUMS

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::dealt_masks]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.dealt_masks
  (self : placement.Placement) (program : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← placement.KEY_WITH_MACS
  placement.Placement.impl.plain self program 0#usize i

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::trit_sources]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.trit_sources
  (self : placement.Placement) (program : moulin_mpc.program.Program) :
  Result ((Array moulin_mpc.program.Wires 2#usize) ×
    moulin_mpc.program.Program)
  := do
  let i ← 2#usize * moulin_core.dist.COORDINATES
  let (a, program1) ← placement.Placement.impl.twins self program 1#usize i
  let masks ← Array.index_usize a 0#usize
  let sources ← Array.index_usize a 1#usize
  ok (Array.make 2#usize [ sources, masks ], program1)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::gram_masks]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.gram_masks
  (self : placement.Placement) (program : moulin_mpc.program.Program) :
  Result ((Array moulin_mpc.program.Wires 2#usize) ×
    moulin_mpc.program.Program)
  := do
  let i ← 11#usize * placement.GRAM
  placement.Placement.impl.twins self program 0#usize i

/-- [moulin_unaided::placement::T]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.T : Std.Usize := 3#usize

/-- [moulin_unaided::placement::CONVERSION]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.CONVERSION : Std.Usize := 0#usize

/-- [moulin_unaided::placement::KEYGEN_PRODUCT]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.KEYGEN_PRODUCT : Std.Usize := 4#usize

/-- [moulin_unaided::placement::TEST_BITS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.TEST_BITS : Std.Usize := 2#usize

/-- [moulin_unaided::placement::SEED]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.SEED : Std.Usize := 1#usize

/-- [moulin_unaided::placement::SEED_ROWS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.SEED_ROWS : Std.Usize := 4#usize

/-- [moulin_unaided::placement::CONVERSION_MASKS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.CONVERSION_MASKS : Std.Usize := 1283#usize

/-- [moulin_unaided::placement::CONVERSION_ROWS]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.placement.CONVERSION_ROWS : Std.Usize := 7#usize

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::keygen]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.keygen
  (key : moulin_core.params.KeyDist) : Result placement.Placement := do
  let i ← 11#usize * placement.GRAM
  let r ← placement.region i placement.Square.Unasked
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ r ] : Array placement.Region
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let b ←
    moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq key
      moulin_core.params.KeyDist.Fips204
  let (twins, signs) ←
    if b
    then
      do
      let i1 ← 2#usize * moulin_core.dist.COORDINATES
      let r1 ← placement.region i1 placement.Square.Held
      let ret1 ← alloc.vec.Vec.push ret r1
      ok (ret1, 0#usize)
    else ok (ret, moulin_core.params.WIDE_KEY_SIGNS)
  let s ←
    placement.set placement.CONVERSION_ROWS placement.CONVERSION_MASKS
      placement.At.Next
  let s1 ← placement.set placement.SEED_ROWS 3#usize placement.At.Next
  let s2 ← placement.set 1#usize 2#usize placement.At.Next
  let s3 ← placement.set placement.T_ROWS placement.T_MASKS placement.At.Next
  let s4 ← placement.set 1#usize placement.KEY_VECTOR placement.At.Spare
  let y1 ←
    lift (Std.Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ] : Array
      placement.Set 5#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let i1 ← placement.KEY_WITH_MACS
  let i2 ← i1 + placement.DEAL_SUMS
  let r1 ← placement.region signs placement.Square.Opened
  let i3 ← 1536#usize * placement.QUOTIENT_BITS
  let r2 ← placement.region i3 placement.Square.Opened
  let i4 ← placement.KEY_CANDIDATES * moulin_core.dist.CANDIDATE_BITS
  let r3 ← placement.region i4 placement.Square.Opened
  let r4 ← placement.region placement.KEY_TEST_MASKS placement.Square.Held
  let y2 ←
    lift (Std.Array.to_slice (Array.make 4#usize [ r1, r2, r3, r4 ] : Array
      placement.Region 4#usize))
  let ret2 := alloc.slice.Slice.into_vec y2
  placement.Placement.new
    {
      masks := 2#usize,
      sets := ret1,
      twins,
      plain := i2,
      free := ret2,
      tosses := 4#usize,
      attempts := 0#usize
    }

/-- [moulin_unaided::placement::RESHARED_KEY]
    Source: 'moulin/unaided/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.placement.RESHARED_KEY : Std.Usize := 2#usize

/-- [moulin_unaided::placement::{impl core::clone::Clone for moulin_unaided::placement::At}::clone]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.At.Insts.CoreCloneClone.clone
  (self : placement.At) : Result placement.At := do
  ok self

/-- Trait implementation: [moulin_unaided::placement::{impl core::clone::Clone for moulin_unaided::placement::At}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.At.Insts.CoreCloneClone : core.clone.Clone placement.At := {
  clone := placement.At.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_unaided::placement::{impl core::marker::Copy for moulin_unaided::placement::At}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.At.Insts.CoreMarkerCopy : core.marker.Copy placement.At := {
  cloneInst := placement.At.Insts.CoreCloneClone
}

/-- [moulin_unaided::placement::{impl core::clone::Clone for moulin_unaided::placement::Set}::clone]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Set.Insts.CoreCloneClone.clone
  (self : placement.Set) : Result placement.Set := do
  ok self

/-- Trait implementation: [moulin_unaided::placement::{impl core::clone::Clone for moulin_unaided::placement::Set}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.Set.Insts.CoreCloneClone : core.clone.Clone placement.Set := {
  clone := placement.Set.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_unaided::placement::{impl core::marker::Copy for moulin_unaided::placement::Set}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.Set.Insts.CoreMarkerCopy : core.marker.Copy placement.Set := {
  cloneInst := placement.Set.Insts.CoreCloneClone
}

/-- [moulin_unaided::placement::{impl core::clone::Clone for moulin_unaided::placement::Square}::clone]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Square.Insts.CoreCloneClone.clone
  (self : placement.Square) : Result placement.Square := do
  ok self

/-- Trait implementation: [moulin_unaided::placement::{impl core::clone::Clone for moulin_unaided::placement::Square}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.Square.Insts.CoreCloneClone : core.clone.Clone placement.Square
  := {
  clone := placement.Square.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_unaided::placement::{impl core::marker::Copy for moulin_unaided::placement::Square}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.Square.Insts.CoreMarkerCopy : core.marker.Copy placement.Square
  := {
  cloneInst := placement.Square.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_unaided::placement::{impl core::marker::StructuralPartialEq for moulin_unaided::placement::Square}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.Square.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq placement.Square := {
}

/-- [moulin_unaided::placement::{impl core::cmp::Eq for moulin_unaided::placement::Square}::assert_fields_are_eq]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Square.Insts.CoreCmpEq.assert_fields_are_eq
  (self : placement.Square) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_unaided::placement::{impl core::cmp::Eq for moulin_unaided::placement::Square}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.Square.Insts.CoreCmpEq : core.cmp.Eq placement.Square := {
  partialEqInst := placement.Square.Insts.CoreCmpPartialEqSquare
  assert_fields_are_eq := placement.Square.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_unaided::placement::{impl core::clone::Clone for moulin_unaided::placement::Region}::clone]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Region.Insts.CoreCloneClone.clone
  (self : placement.Region) : Result placement.Region := do
  ok self

/-- Trait implementation: [moulin_unaided::placement::{impl core::clone::Clone for moulin_unaided::placement::Region}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.Region.Insts.CoreCloneClone : core.clone.Clone placement.Region
  := {
  clone := placement.Region.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_unaided::placement::{impl core::marker::Copy for moulin_unaided::placement::Region}]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.Region.Insts.CoreMarkerCopy : core.marker.Copy placement.Region
  := {
  cloneInst := placement.Region.Insts.CoreCloneClone
}

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::reshare]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.reshare : Result placement.Placement := do
  let s ←
    placement.set placement.CONVERSION_ROWS placement.CONVERSION_MASKS
      placement.At.Next
  let s1 ← placement.set placement.SEED_ROWS 3#usize placement.At.Next
  let i ← placement.KEY_ROWS
  let s2 ← placement.set i 9#usize placement.At.Next
  let s3 ← placement.set 1#usize placement.KEY_VECTOR placement.At.Spare
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ] : Array
      placement.Set 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i1 ← placement.DEAL_SUMS + placement.KEY_VECTOR
  placement.Placement.new
    {
      masks := 2#usize,
      sets := ret,
      twins := (alloc.vec.Vec.new placement.Region),
      plain := i1,
      free := (alloc.vec.Vec.new placement.Region),
      tosses := 3#usize,
      attempts := 0#usize
    }

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]: loop body 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.unused_loop0.body
  (v : alloc.vec.Vec moulin_mpc.mac.Placed)
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) v s
    let slots1 ← placement.take_rows slots p
    ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]: loop 0:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.unused_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed) (slots : placement.Taken) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.Placement.unused_loop0.body v iter1
      slots1)
    (iter, slots)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]: loop body 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.unused_loop1.body
  (v : alloc.vec.Vec (Array Std.U32 2#usize))
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some v1 =>
    let i ← v1 / 2#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        2#usize)) v i
    let i1 ← v1 % 2#usize
    let i2 ← Array.index_usize a i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let slots1 ← placement.Taken.take slots i3
    ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]: loop 1:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.unused_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 2#usize)) (slots : placement.Taken) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.Placement.unused_loop1.body v iter1
      slots1)
    (iter, slots)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]: loop body 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.unused_loop2.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (slots : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← lift (UScalar.cast .Usize i1)
    let slots1 ← placement.Taken.take slots i2
    ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]: loop 2:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.unused_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (slots : placement.Taken) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.Placement.unused_loop2.body v iter1
      slots1)
    (iter, slots)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]: loop body 3:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.unused_loop3.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (slots : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← lift (UScalar.cast .Usize i1)
    let slots1 ← placement.Taken.take slots i2
    ok (cont (iter1, slots1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]: loop 3:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.unused_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (slots : placement.Taken) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.Placement.unused_loop3.body v iter1
      slots1)
    (iter, slots)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]: loop body 4:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.placement.Placement.unused_loop4.body
  (found : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) found
        i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]: loop 4:
    Source: 'moulin/unaided/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_unaided.placement.Placement.unused_loop4
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.program.Wire) (found : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, out1) => placement.Placement.unused_loop4.body found iter1
      out1)
    (iter, out)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::unused]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.unused
  (self : placement.Placement) (count : Std.Usize) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  let out := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire count
  let i := alloc.vec.Vec.len self.sets
  let slots ←
    placement.Placement.unused_loop0 { start := 0#usize, «end» := i } 
      self.sets (alloc.vec.Vec.new Bool)
  let s := alloc.vec.Vec.deref self.met
  let (_, slots1) ← placement.take_copies slots s self.copies
  let i1 := alloc.vec.Vec.len self.twins
  let i2 ← 2#usize * i1
  let slots2 ←
    placement.Placement.unused_loop1 { start := 0#usize, «end» := i2 }
      self.twins slots1
  let i3 := alloc.vec.Vec.len self.plain
  let slots3 ←
    placement.Placement.unused_loop2 { start := 0#usize, «end» := i3 }
      self.plain slots2
  let i4 := alloc.vec.Vec.len self.free
  let slots4 ←
    placement.Placement.unused_loop3 { start := 0#usize, «end» := i4 }
      self.free slots3
  let (found, slots5) ← placement.Taken.first slots4 0#usize count
  let i5 := alloc.vec.Vec.len slots5
  let i6 ← moulin_mpc.layout.Layout.impl.ciphertexts self.layout
  let i7 ← moulin_mpc.layout.SLOTS * i6
  massert (i5 <= i7)
  placement.Placement.unused_loop4 { start := 0#usize, «end» := count } out
    found

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::batch_with_blinds]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.batch_with_blinds
  (attempts : Std.Usize) :
  Result (placement.Placement × (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let placement1 ← placement.Placement.batch attempts
  let i ← 1#usize + attempts
  let blinds ← placement.Placement.unused placement1 i
  ok (placement1, blinds)

/-- [moulin_unaided::placement::{moulin_unaided::placement::Placement}::reshare_with_blind]:
    Source: 'moulin/unaided/src/placement.rs' -/
def _root_.moulin_unaided.placement.Placement.reshare_with_blind
  :
  Result (placement.Placement × (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let placement1 ← placement.Placement.reshare
  let blinds ← placement.Placement.unused placement1 1#usize
  ok (placement1, blinds)

end moulin_unaided
