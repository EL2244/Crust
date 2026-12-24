-- Written by code/translate.sh from the crate moulin-block. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinBlock.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_block

variable [X : moulin_unaided.Ext]

/-- [moulin_block::placement::{moulin_block::placement::Placement}::layout]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.impl.layout
  (self : placement.Placement) : Result moulin_mpc.layout.Layout := do
  ok self.layout

/-- [moulin_block::placement::{moulin_block::placement::Placement}::twins]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.Placement.impl.twins_loop.body
  (self : placement.Placement) (iter : core.ops.range.Range Std.Usize)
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
  | some v =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        2#usize)) self.twins v
    let i ← Array.index_usize a 0#usize
    let left1 ← alloc.vec.Vec.push left i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        2#usize)) self.twins v
    let i1 ← Array.index_usize a1 1#usize
    let right1 ← alloc.vec.Vec.push right i1
    ok (cont (iter1, left1, right1))

/-- [moulin_block::placement::{moulin_block::placement::Placement}::twins]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.Placement.impl.twins_loop
  (iter : core.ops.range.Range Std.Usize) (self : placement.Placement)
  (left : alloc.vec.Vec moulin_mpc.program.Wire)
  (right : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec
    moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, left1, right1) => placement.Placement.impl.twins_loop.body
      self iter1 left1 right1)
    (iter, left, right)

/-- [moulin_block::placement::{moulin_block::placement::Placement}::twins]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.impl.twins
  (self : placement.Placement) (program1 : moulin_mpc.program.Program)
  (first : Std.Usize) («end» : Std.Usize) :
  Result ((Array moulin_mpc.program.Wires 2#usize) ×
    moulin_mpc.program.Program)
  := do
  let i ← «end» - first
  let left := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire i
  let i1 ← «end» - first
  let right := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire i1
  let (left1, right1) ←
    placement.Placement.impl.twins_loop { start := first, «end» } self left
      right
  let s := alloc.vec.Vec.deref left1
  let (w, program2) ← moulin_mpc.program.Program.list program1 s
  let s1 := alloc.vec.Vec.deref right1
  let (w1, program3) ← moulin_mpc.program.Program.list program2 s1
  ok (Array.make 2#usize [ w, w1 ], program3)

/-- [moulin_block::placement::{moulin_block::placement::Placement}::last_signs]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.last_signs
  (self : placement.Placement) (program1 : moulin_mpc.program.Program) :
  Result ((Array moulin_mpc.program.Wires 2#usize) ×
    moulin_mpc.program.Program)
  := do
  let i ← moulin_lines.layout.Profile.lines self.profile
  let i1 := alloc.vec.Vec.len self.twins
  placement.Placement.impl.twins self program1 i i1

/-- [moulin_block::placement::{moulin_block::placement::Placement}::entry_masks]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.entry_masks
  (self : placement.Placement) (program1 : moulin_mpc.program.Program) :
  Result ((Array moulin_mpc.program.Wires 2#usize) ×
    moulin_mpc.program.Program)
  := do
  let i ← moulin_lines.layout.Profile.lines self.profile
  placement.Placement.impl.twins self program1 0#usize i

/-- [moulin_block::placement::{moulin_block::placement::Placement}::slots]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.Placement.slots_loop.body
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

/-- [moulin_block::placement::{moulin_block::placement::Placement}::slots]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.Placement.slots_loop
  (iter : core.ops.range.Range Std.Usize) (slots : Slice Std.U32)
  (wires : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, wires1) => placement.Placement.slots_loop.body slots iter1
      wires1)
    (iter, wires)

/-- [moulin_block::placement::{moulin_block::placement::Placement}::slots]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.slots
  (program1 : moulin_mpc.program.Program) (slots : Slice Std.U32) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i := Slice.len slots
  let wires := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire i
  let i1 := Slice.len slots
  let wires1 ←
    placement.Placement.slots_loop { start := 0#usize, «end» := i1 } slots
      wires
  let s := alloc.vec.Vec.deref wires1
  moulin_mpc.program.Program.list program1 s

/-- [moulin_block::placement::{moulin_block::placement::Placement}::line_sources]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.line_sources
  (self : placement.Placement) (program1 : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← moulin_lines.layout.Profile.outer self.profile
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      self.free { «end» := i }
  placement.Placement.slots program1 s

/-- [moulin_block::placement::{moulin_block::placement::Placement}::profile]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.impl.profile
  (self : placement.Placement) : Result moulin_lines.profile.Profile := do
  ok self.profile

/-- [moulin_block::placement::ATTEMPT_SIGNS]
    Source: 'moulin/block/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.placement.ATTEMPT_SIGNS : Result Std.Usize := do
  let i ← moulin_core.dist.NUMBERS * moulin_core.dist.NUMBER_BITS
  let i1 ← i + moulin_core.dist.NOISE_BITS
  let i2 ← moulin_core.dist.CANDIDATES * moulin_core.dist.CANDIDATE_BITS
  i1 + i2

/-- [moulin_block::placement::{moulin_block::placement::Placement}::attempt_bits]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.attempt_bits
  (self : placement.Placement) (program1 : moulin_mpc.program.Program)
  (a : Std.Usize) (first : Std.Usize) (count : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← moulin_lines.layout.Profile.outer self.profile
  let i1 ← placement.ATTEMPT_SIGNS
  let i2 ← i1 + moulin_mpc.gadgets.NOISE_MASKS
  let i3 ← i2 * a
  let i4 ← i + i3
  let start ← i4 + first
  let i5 ← start + count
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
      self.free { start, «end» := i5 }
  placement.Placement.slots program1 s

/-- [moulin_block::placement::{moulin_block::placement::Placement}::noise_masks]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.noise_masks
  (self : placement.Placement) (program1 : moulin_mpc.program.Program)
  (a : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← placement.ATTEMPT_SIGNS
  placement.Placement.attempt_bits self program1 a i
    moulin_mpc.gadgets.NOISE_MASKS

/-- [moulin_block::placement::copy_slot]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.copy_slot
  (test : moulin_mpc.mac.Placed) (group : Std.Usize) (n : Std.Usize) :
  Result Std.Usize
  := do
  let place ← moulin_mpc.mac.Placed.place test 0#usize n
  let i ← place / moulin_mpc.layout.SLOTS
  let i1 ← i / group
  let i2 ← moulin_mpc.mac.MASKS * i1
  let i3 ← n % moulin_mpc.mac.MASKS
  let i4 ← i2 + i3
  let i5 ← moulin_mpc.layout.SLOTS * i4
  let i6 ← place % moulin_mpc.layout.SLOTS
  i5 + i6

/-- [moulin_block::placement::{moulin_block::placement::Placement}::first_copy]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.first_copy
  (self : placement.Placement) (a : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← 3#usize * a
  let i1 ← 1#usize + i
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets i1
  let i2 ← placement.copy_slot p self.group j
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.copy_numbers i2
  ok (UScalar.cast .Usize i3)

/-- [moulin_block::placement::UNMET]
    Source: 'moulin/block/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_block.placement.UNMET : Std.U32 := core.num.U32.MAX

/-- [moulin_block::placement::{moulin_block::placement::Placement}::copies]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.Placement.impl.copies_loop.body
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

/-- [moulin_block::placement::{moulin_block::placement::Placement}::copies]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.Placement.impl.copies_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (copies : alloc.vec.Vec moulin_mpc.program.Wire)
  (met : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, copies1, met1) => placement.Placement.impl.copies_loop.body i
      v iter1 copies1 met1)
    (iter, copies, met)

/-- [moulin_block::placement::{moulin_block::placement::Placement}::copies]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.impl.copies
  (self : placement.Placement) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.met
  placement.Placement.impl.copies_loop { start := 0#usize, «end» := i }
    self.copies self.met (alloc.vec.Vec.new moulin_mpc.program.Wire)
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_block::placement::{moulin_block::placement::Placement}::mac_masks]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.mac_masks
  (self : placement.Placement) (program1 : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let s := alloc.vec.Vec.deref self.plain
  placement.Placement.slots program1 s

/-- [moulin_block::placement::{moulin_block::placement::Placement}::rows]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.rows
  (self : placement.Placement) :
  Result (alloc.vec.Vec moulin_mpc.mac.Placed)
  := do
  alloc.vec.CloneVec.clone moulin_mpc.mac.Placed.Insts.CoreCloneClone self.sets

/-- [moulin_block::placement::SQUARED_EMPTY]
    Source: 'moulin/block/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.placement.SQUARED_EMPTY : Std.Usize := 5461#usize

/-- [moulin_block::placement::TEST_PLACES]
    Source: 'moulin/block/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.placement.TEST_PLACES : Result Std.Usize := do
  let i ← moulin_unaided.placement.TEST_ROW_MASKS
  i / moulin_mpc.mac.MASKS

/-- [moulin_block::placement::CELL_PLACES]
    Source: 'moulin/block/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.placement.CELL_PLACES : Result Std.Usize :=
  moulin_core.dist.CELLS / moulin_mpc.mac.MASKS

/-- [moulin_block::placement::ATTEMPT_PLACES]
    Source: 'moulin/block/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.placement.ATTEMPT_PLACES : Result Std.Usize := do
  let i ← placement.TEST_PLACES
  let i1 ← placement.CELL_PLACES
  let i2 ← i + i1
  i2 + moulin_unaided.placement.DIGIT_ROWS

/-- [moulin_block::placement::MADE]
    Source: 'moulin/block/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_block.placement.MADE : Std.Usize := 30000#usize

/-- [moulin_block::placement::ROOM]
    Source: 'moulin/block/src/placement.rs' -/
@[global_simps, irreducible] def _root_.moulin_block.placement.ROOM : Std.Usize := 50000#usize

/-- [moulin_block::placement::{moulin_block::placement::Taken}::free]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Taken.free
  (self : placement.Taken) («at» : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self
  if «at» >= i
  then ok true
  else
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) self
        «at»
    ok (¬ b)

/-- [moulin_block::placement::{moulin_block::placement::Taken}::take]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Taken.take
  (self : placement.Taken) («at» : Std.Usize) : Result placement.Taken := do
  let i := alloc.vec.Vec.len self
  let v ←
    if i <= «at»
    then
      do
      let i1 ← «at» + 1#usize
      alloc.vec.Vec.resize core.clone.CloneBool self i1 false
    else ok self
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v «at»
  massert (¬ b)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v «at»
  let v1 := index_mut_back true
  ok v1

/-- [moulin_block::placement::{moulin_block::placement::Taken}::first]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.Taken.first_loop.body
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

/-- [moulin_block::placement::{moulin_block::placement::Taken}::first]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.Taken.first_loop
  (self : placement.Taken) (count : Std.Usize) (found : alloc.vec.Vec Std.U32)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × placement.Taken)
  := do
  loop
    (fun (self1, found1, at1) => placement.Taken.first_loop.body count self1
      found1 at1)
    (self, found, «at»)

/-- [moulin_block::placement::{moulin_block::placement::Taken}::first]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Taken.first
  (self : placement.Taken) (first : Std.Usize) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × placement.Taken)
  := do
  let found := alloc.vec.Vec.with_capacity Std.U32 count
  placement.Taken.first_loop self count found first

/-- [moulin_block::placement::{moulin_block::placement::Taken}::empty]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.Taken.empty_loop.body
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

/-- [moulin_block::placement::{moulin_block::placement::Taken}::empty]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.Taken.empty_loop
  (iter : core.ops.range.Range Std.Usize) (self : placement.Taken)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => placement.Taken.empty_loop.body self iter1 count1)
    (iter, count)

/-- [moulin_block::placement::{moulin_block::placement::Taken}::empty]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Taken.empty
  (self : placement.Taken) (k : Std.Usize) : Result Std.Usize := do
  let i ← moulin_mpc.layout.SLOTS * k
  let i1 ← k + 1#usize
  let i2 ← moulin_mpc.layout.SLOTS * i1
  placement.Taken.empty_loop { start := i, «end» := i2 } self 0#usize

/-- [moulin_block::placement::grid]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.grid (a : Std.Usize) : Result Std.Usize := do
  let i ← a + 3#usize
  let i1 ← i / 12#usize
  let i2 ← moulin_mpc.layout.SLOTS * i1
  let i3 ← a + 3#usize
  let i4 ← i3 % 12#usize
  let i5 ← placement.ATTEMPT_PLACES
  let i6 ← i5 * i4
  i2 + i6

/-- [moulin_block::placement::rows]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.rows_loop0.body
  (iter : core.ops.range.Range Std.Usize) (taken : placement.Taken)
  (sets : alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize)))
    (placement.Taken × (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize ×
    Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (taken, sets))
  | some a =>
    let i ← placement.grid a
    let i1 ← placement.TEST_PLACES
    let (v, taken1) ← placement.Taken.first taken i i1
    let i2 ← moulin_unaided.placement.TEST_ROW_MASKS
    let sets1 ← alloc.vec.Vec.push sets (v, 1#usize, i2)
    let i3 ← placement.grid a
    let i4 ← placement.CELL_PLACES
    let (v1, taken2) ← placement.Taken.first taken1 i3 i4
    let sets2 ← alloc.vec.Vec.push sets1 (v1, 1#usize, moulin_core.dist.CELLS)
    let i5 ← placement.grid a
    let (v2, taken3) ←
      placement.Taken.first taken2 i5 moulin_unaided.placement.DIGIT_ROWS
    let sets3 ←
      alloc.vec.Vec.push sets2 (v2, moulin_unaided.placement.DIGIT_ROWS,
        3#usize)
    ok (cont (iter1, taken3, sets3))

/-- [moulin_block::placement::rows]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.rows_loop0
  (iter : core.ops.range.Range Std.Usize) (taken : placement.Taken)
  (sets : alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize)) :
  Result (placement.Taken × (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize
    × Std.Usize)))
  := do
  loop
    (fun (iter1, taken1, sets1) => placement.rows_loop0.body iter1 taken1
      sets1)
    (iter, taken, sets)

/-- [moulin_block::placement::rows]: loop body 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.rows_loop1.body
  (iter : core.ops.range.Range Std.Usize) (taken : placement.Taken)
  (sets : alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize))
  (spare : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize)) ×
    Std.Usize) (placement.Taken × (alloc.vec.Vec ((alloc.vec.Vec Std.U32) ×
    Std.Usize × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (taken, sets))
  | some _ =>
    let (places, taken1) ←
      placement.Taken.first taken spare moulin_unaided.placement.COVER_ROWS
    let i ← moulin_unaided.placement.COVER_ROWS - 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        places i
    let spare1 ← lift (UScalar.cast .Usize i1)
    let sets1 ←
      alloc.vec.Vec.push sets (places, moulin_unaided.placement.COVER_ROWS,
        1#usize)
    ok (cont (iter1, taken1, sets1, spare1))

/-- [moulin_block::placement::rows]: loop 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.rows_loop1
  (iter : core.ops.range.Range Std.Usize) (taken : placement.Taken)
  (sets : alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize))
  (spare : Std.Usize) :
  Result (placement.Taken × (alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize
    × Std.Usize)))
  := do
  loop
    (fun (iter1, taken1, sets1, spare1) => placement.rows_loop1.body iter1
      taken1 sets1 spare1)
    (iter, taken, sets, spare)

/-- [moulin_block::placement::rows]: loop body 2:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.rows_loop2.body
  (full : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (masks : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some s =>
    if s < full
    then
      let masks1 ← alloc.vec.Vec.push masks moulin_mpc.mac.MASKS
      ok (cont (iter1, masks1))
    else
      let masks1 ← alloc.vec.Vec.push masks 1#usize
      ok (cont (iter1, masks1))

/-- [moulin_block::placement::rows]: loop 2:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.rows_loop2
  (iter : core.ops.range.Range Std.Usize) (full : Std.Usize)
  (masks : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, masks1) => placement.rows_loop2.body full iter1 masks1)
    (iter, masks)

/-- [moulin_block::placement::rows]: loop body 3:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.rows_loop3.body
  (sets : alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize))
  («stacks» : moulin_mpc.mac.Stacks) (iter : core.ops.range.Range Std.Usize)
  (placed : alloc.vec.Vec moulin_mpc.mac.Placed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.mac.Placed)) (alloc.vec.Vec moulin_mpc.mac.Placed))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done placed)
  | some s =>
    let (v, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize)) sets s
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
    let (_, i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize)) sets s
    let (_, _, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize)) sets s
    let p ← moulin_mpc.mac.Placed.new «stacks» v1 i i1
    let placed1 ← alloc.vec.Vec.push placed p
    ok (cont (iter1, placed1))

/-- [moulin_block::placement::rows]: loop 3:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.rows_loop3
  (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize))
  («stacks» : moulin_mpc.mac.Stacks)
  (placed : alloc.vec.Vec moulin_mpc.mac.Placed) :
  Result (alloc.vec.Vec moulin_mpc.mac.Placed)
  := do
  loop
    (fun (iter1, placed1) => placement.rows_loop3.body sets «stacks» iter1
      placed1)
    (iter, placed)

/-- [moulin_block::placement::rows]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.rows
  (attempts : Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.mac.Placed) × moulin_mpc.mac.Stacks ×
    Std.Usize × placement.Taken)
  := do
  let i ← moulin_unaided.placement.KEY_ROWS
  let i1 ← 3#usize * i
  let (v, taken) ← placement.Taken.first (alloc.vec.Vec.new Bool) 0#usize i1
  let i2 ← moulin_unaided.placement.KEY_ROWS
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (v, i2, 9#usize) ] : Array
      ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (taken1, sets) ←
    placement.rows_loop0 { start := 0#usize, «end» := attempts } taken ret
  let i3 := alloc.vec.Vec.len taken1
  let full ← core.num.Usize.div_ceil i3 moulin_mpc.layout.SLOTS
  let i4 ← moulin_unaided.placement.KEY_ROWS
  let (v1, taken2) ← placement.Taken.first taken1 0#usize i4
  let sets1 ←
    alloc.vec.Vec.push sets (v1, 1#usize, moulin_unaided.placement.KEY_VECTOR)
  let (taken3, sets2) ←
    placement.rows_loop1 { start := 0#usize, «end» := attempts } taken2 sets1
      0#usize
  let i5 := alloc.vec.Vec.len taken3
  let i6 ← core.num.Usize.div_ceil i5 moulin_mpc.layout.SLOTS
  let masks ←
    placement.rows_loop2 { start := 0#usize, «end» := i6 } full
      (alloc.vec.Vec.new Std.Usize)
  let s := alloc.vec.Vec.deref masks
  let «stacks» ← moulin_mpc.mac.Stacks.new s
  let i7 := alloc.vec.Vec.len sets2
  let placed := alloc.vec.Vec.with_capacity moulin_mpc.mac.Placed i7
  let i8 := alloc.vec.Vec.len sets2
  let placed1 ←
    placement.rows_loop3 { start := 0#usize, «end» := i8 } sets2 «stacks»
      placed
  ok (placed1, «stacks», full, taken3)

/-- [moulin_block::placement::take_rows]: loop body 2:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.take_rows_loop0_loop0_loop0.body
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

/-- [moulin_block::placement::take_rows]: loop 2:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.take_rows_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) (k : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.take_rows_loop0_loop0_loop0.body set r k
      iter1 slots1)
    (iter, slots)

/-- [moulin_block::placement::take_rows]: loop body 3:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.take_rows_loop0_loop0_loop1.body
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

/-- [moulin_block::placement::take_rows]: loop 3:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.take_rows_loop0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) (k : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.take_rows_loop0_loop0_loop1.body set r k
      iter1 slots1)
    (iter, slots)

/-- [moulin_block::placement::take_rows]: loop body 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.take_rows_loop0_loop0.body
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

/-- [moulin_block::placement::take_rows]: loop 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.take_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.take_rows_loop0_loop0.body set r iter1
      slots1)
    (iter, slots)

/-- [moulin_block::placement::take_rows]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.take_rows_loop0.body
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

/-- [moulin_block::placement::take_rows]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.take_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (set : moulin_mpc.mac.Placed) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.take_rows_loop0.body set iter1 slots1)
    (iter, slots)

/-- [moulin_block::placement::take_rows]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.take_rows
  (slots : placement.Taken) (set : moulin_mpc.mac.Placed) :
  Result placement.Taken
  := do
  let i ← moulin_mpc.mac.Placed.impl.rows set
  placement.take_rows_loop0 { start := 0#usize, «end» := i } slots set

/-- [moulin_block::placement::met]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.met_loop.body
  (sets : Slice moulin_mpc.mac.Placed) (group : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (met : alloc.vec.Vec Std.U32) :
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
    let i ← 3#usize * a
    let i1 ← 1#usize + i
    let p ← Slice.index_usize sets i1
    let «at» ← placement.copy_slot p group n
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) met
        «at»
    let iter2 ←
      if i2 = placement.UNMET
      then ok iter1
      else
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            met «at»
        let i4 ← lift (UScalar.cast .U32 n)
        massert (i3 = i4)
        ok iter1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        met «at»
    let i3 ← lift (UScalar.cast .U32 n)
    let met1 := index_mut_back i3
    ok (cont (iter2, met1))

/-- [moulin_block::placement::met]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.met_loop
  (iter : core.ops.range.Range Std.Usize) (sets : Slice moulin_mpc.mac.Placed)
  (group : Std.Usize) (met : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, met1) => placement.met_loop.body sets group iter1 met1)
    (iter, met)

/-- [moulin_block::placement::met]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.met
  (sets : Slice moulin_mpc.mac.Placed) (attempts : Std.Usize)
  (group : Std.Usize) (copies : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← moulin_mpc.layout.SLOTS * copies
  let met ← alloc.vec.from_elem core.clone.CloneU32 placement.UNMET i
  let i1 ← attempts * moulin_core.dist.COORDINATES
  placement.met_loop { start := 0#usize, «end» := i1 } sets group met

/-- [moulin_block::placement::take_copies]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.take_copies_loop.body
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

/-- [moulin_block::placement::take_copies]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.take_copies_loop
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (met : Slice Std.U32) (first : Std.Usize) (numbers : alloc.vec.Vec Std.U32)
  (count : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × placement.Taken)
  := do
  loop
    (fun (iter1, slots1, numbers1, count1) => placement.take_copies_loop.body
      met first iter1 slots1 numbers1 count1)
    (iter, slots, numbers, count)

/-- [moulin_block::placement::take_copies]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.take_copies
  (slots : placement.Taken) (met : Slice Std.U32) (first : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × placement.Taken)
  := do
  let i := Slice.len met
  let numbers ← alloc.vec.from_elem core.clone.CloneU32 placement.UNMET i
  let i1 := Slice.len met
  placement.take_copies_loop { start := 0#usize, «end» := i1 } slots met first
    numbers 0#u32

/-- [moulin_block::placement::twin_slots]: loop body 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.twin_slots_loop0_loop0.body
  (profile : moulin_lines.profile.Profile) («stacks» : moulin_mpc.mac.Stacks)
  (place : Std.Usize) (iter : core.ops.range.Range Std.Usize)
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
    let i1 ← moulin_lines.layout.Profile.lines profile
    if i < i1
    then
      let i2 ← moulin_mpc.mac.Stacks.key «stacks» place l
      let i3 ← lift (UScalar.cast .U32 i2)
      let i4 ← moulin_mpc.mac.Stacks.mask «stacks» place l
      let i5 ← lift (UScalar.cast .U32 i4)
      let slots1 ←
        alloc.vec.Vec.push slots (Array.make 2#usize [ i3, i5 ] : Array Std.U32
          2#usize)
      ok (cont (iter1, slots1))
    else ok (cont (iter1, slots))

/-- [moulin_block::placement::twin_slots]: loop 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.twin_slots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (profile : moulin_lines.profile.Profile) («stacks» : moulin_mpc.mac.Stacks)
  (slots : alloc.vec.Vec (Array Std.U32 2#usize)) (place : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, slots1) => placement.twin_slots_loop0_loop0.body profile
      «stacks» place iter1 slots1)
    (iter, slots)

/-- [moulin_block::placement::twin_slots]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.twin_slots_loop0.body
  (profile : moulin_lines.profile.Profile) («stacks» : moulin_mpc.mac.Stacks)
  (places : placement.Taken) (iter : core.ops.range.Range Std.Usize)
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
        placement.twin_slots_loop0_loop0 { start := 0#usize, «end» := i }
          profile «stacks» slots place
      ok (cont (iter1, slots1))
    else ok (cont (iter1, slots))

/-- [moulin_block::placement::twin_slots]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.twin_slots_loop0
  (iter : core.ops.range.Range Std.Usize)
  (profile : moulin_lines.profile.Profile) («stacks» : moulin_mpc.mac.Stacks)
  (places : placement.Taken) (slots : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, slots1) => placement.twin_slots_loop0.body profile «stacks»
      places iter1 slots1)
    (iter, slots)

/-- [moulin_block::placement::twin_slots]: loop body 2:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.twin_slots_loop1.body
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

/-- [moulin_block::placement::twin_slots]: loop 2:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.twin_slots_loop1
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, slots1) => placement.twin_slots_loop1.body first iter1 slots1)
    (iter, slots)

/-- [moulin_block::placement::twin_slots]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.twin_slots
  (profile : moulin_lines.profile.Profile) («stacks» : moulin_mpc.mac.Stacks)
  (places : placement.Taken) (first : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U32 2#usize)) × Std.Usize)
  := do
  let i ← moulin_lines.layout.Profile.lines profile
  let i1 ← moulin_lines.layout.Profile.coordinates profile
  let i2 ← i + i1
  let slots := alloc.vec.Vec.with_capacity (Array Std.U32 2#usize) i2
  let i3 ← moulin_mpc.mac.Stacks.count «stacks»
  let i4 ← moulin_mpc.layout.SLOTS * i3
  let slots1 ←
    placement.twin_slots_loop0 { start := 0#usize, «end» := i4 } profile
      «stacks» places slots
  let i5 ← moulin_lines.layout.Profile.lines profile
  let i6 ← moulin_lines.layout.Profile.coordinates profile
  let i7 ← i5 + i6
  let i8 := alloc.vec.Vec.len slots1
  let rest ← i7 - i8
  let slots2 ←
    placement.twin_slots_loop1 { start := 0#usize, «end» := rest } first slots1
  let i9 ← core.num.Usize.div_ceil rest moulin_mpc.layout.SLOTS
  let i10 ← 2#usize * i9
  ok (slots2, i10)

/-- [moulin_block::placement::squared]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.squared_loop0.body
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

/-- [moulin_block::placement::squared]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.squared_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (asked : Slice Bool) (need : Std.Usize) (squared : alloc.vec.Vec Std.Usize)
  («have» : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, squared1, have1) => placement.squared_loop0.body slots asked
      need iter1 squared1 have1)
    (iter, squared, «have»)

/-- [moulin_block::placement::squared]: loop body 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.squared_loop1.body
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

/-- [moulin_block::placement::squared]: loop 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.squared_loop1
  (need : Std.Usize) (squared : alloc.vec.Vec Std.Usize) («have» : Std.Usize)
  (next : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (squared1, have1, next1) => placement.squared_loop1.body need squared1
      have1 next1)
    (squared, «have», next)

/-- [moulin_block::placement::squared]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.squared
  (slots : placement.Taken) (asked : Slice Bool) (need : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len asked
  let (squared, «have») ←
    placement.squared_loop0 { start := 0#usize, «end» := i } slots asked need
      (alloc.vec.Vec.new Std.Usize) 0#usize
  let next := Slice.len asked
  placement.squared_loop1 need squared «have» next

/-- [moulin_block::placement::free_slots]: loop body 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.free_slots_loop0_loop0.body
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

/-- [moulin_block::placement::free_slots]: loop 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.free_slots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (need : Std.Usize) (free : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, free1) => placement.free_slots_loop0_loop0.body slots need
      iter1 free1)
    (iter, free)

/-- [moulin_block::placement::free_slots]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.free_slots_loop0.body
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

/-- [moulin_block::placement::free_slots]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.free_slots_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (squared : Slice Std.Usize) (need : Std.Usize) (free : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, free1) => placement.free_slots_loop0.body slots squared need
      iter1 free1)
    (iter, free)

/-- [moulin_block::placement::free_slots]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.free_slots
  (slots : placement.Taken) (squared : Slice Std.Usize) (need : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let free := alloc.vec.Vec.with_capacity Std.U32 need
  let i := Slice.len squared
  placement.free_slots_loop0 { start := 0#usize, «end» := i } slots squared
    need free

/-- [moulin_block::placement::opened_squares]: loop body 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.opened_squares_loop0_loop0.body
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

/-- [moulin_block::placement::opened_squares]: loop 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.opened_squares_loop0_loop0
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

/-- [moulin_block::placement::opened_squares]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.opened_squares_loop0.body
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

/-- [moulin_block::placement::opened_squares]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.opened_squares_loop0
  (iter : core.ops.range.Range Std.Usize) («open» : placement.Taken)
  (squared : Slice Std.Usize) (first_pair : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result (alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  := do
  loop
    (fun (iter1, runs1) => placement.opened_squares_loop0.body «open» squared
      first_pair iter1 runs1)
    (iter, runs)

/-- [moulin_block::placement::opened_squares]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.opened_squares
  («open» : placement.Taken) (squared : Slice Std.Usize)
  (first_pair : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  := do
  let i := Slice.len squared
  placement.opened_squares_loop0 { start := 0#usize, «end» := i } «open»
    squared first_pair (alloc.vec.Vec.new (Std.Usize × (core.ops.range.Range
    Std.Usize)))

/-- [moulin_block::placement::pairs]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.pairs_loop0.body
  («stacks» : moulin_mpc.mac.Stacks) (group : Std.Usize)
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
    let i ← moulin_mpc.mac.Stacks.impl.first «stacks» s
    let i1 ← i + moulin_mpc.mac.KEYS
    let i2 ← i1 + j
    let i3 ← moulin_mpc.mac.Stacks.ciphertexts «stacks»
    let i4 ← s / group
    let i5 ← moulin_mpc.mac.MASKS * i4
    let i6 ← i3 + i5
    let i7 ← i6 + j
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ i2, i7 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, pairs1))

/-- [moulin_block::placement::pairs]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.pairs_loop0
  (iter : core.ops.range.Range Std.Usize) («stacks» : moulin_mpc.mac.Stacks)
  (group : Std.Usize) (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => placement.pairs_loop0.body «stacks» group iter1
      pairs1)
    (iter, pairs)

/-- [moulin_block::placement::pairs]: loop body 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.pairs_loop1.body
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

/-- [moulin_block::placement::pairs]: loop 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.pairs_loop1
  (iter : core.ops.range.Range Std.Usize) (twins : Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => placement.pairs_loop1.body twins iter1 pairs1)
    (iter, pairs)

/-- [moulin_block::placement::pairs]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.pairs
  («stacks» : moulin_mpc.mac.Stacks) (full : Std.Usize) (group : Std.Usize)
  (twins : Std.Usize) («end» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  let pairs ← moulin_mpc.mac.Stacks.pairs «stacks»
  let i ← full * moulin_mpc.mac.MASKS
  let pairs1 ←
    placement.pairs_loop0 { start := 0#usize, «end» := i } «stacks» group pairs
  let i1 ← «end» - twins
  let i2 ← i1 / 2#usize
  placement.pairs_loop1 { start := 0#usize, «end» := i2 } twins pairs1

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]: loop body 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.Placement.new_loop0.body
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

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]: loop 0:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.Placement.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec moulin_mpc.mac.Placed) (slots : placement.Taken) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.Placement.new_loop0.body sets iter1
      slots1)
    (iter, slots)

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]: loop body 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.Placement.new_loop1.body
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

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]: loop 1:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.Placement.new_loop1
  (iter : core.ops.range.Range Std.Usize) (slots : placement.Taken)
  (twins : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots1) => placement.Placement.new_loop1.body twins iter1
      slots1)
    (iter, slots)

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]: loop body 2:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.Placement.new_loop2.body
  (twins : alloc.vec.Vec (Array Std.U32 2#usize))
  (iter : core.ops.range.Range Std.Usize) (asked : alloc.vec.Vec Bool)
  («open» : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × placement.Taken) ((alloc.vec.Vec Bool) × placement.Taken))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (asked, «open»))
  | some v =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        2#usize)) twins v
    let i ← Array.index_usize a 0#usize
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 / moulin_mpc.layout.SLOTS
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        asked i2
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        2#usize)) twins v
    let i3 ← Array.index_usize a1 0#usize
    let i4 ← lift (UScalar.cast .Usize i3)
    let open1 ← placement.Taken.take «open» i4
    let asked1 := index_mut_back true
    ok (cont (iter1, asked1, open1))

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]: loop 2:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.Placement.new_loop2
  (iter : core.ops.range.Range Std.Usize)
  (twins : alloc.vec.Vec (Array Std.U32 2#usize)) (asked : alloc.vec.Vec Bool)
  («open» : placement.Taken) :
  Result ((alloc.vec.Vec Bool) × placement.Taken)
  := do
  loop
    (fun (iter1, asked1, open1) => placement.Placement.new_loop2.body twins
      iter1 asked1 open1)
    (iter, asked, «open»)

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]: loop body 3:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.Placement.new_loop3.body
  (signs : Std.Usize) (each : Std.Usize) (free : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) («open» : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «open»)
  | some v =>
    if v < signs
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          free v
      let i1 ← lift (UScalar.cast .Usize i)
      let open1 ← placement.Taken.take «open» i1
      ok (cont (iter1, open1))
    else
      let i ← v - signs
      let i1 ← i % each
      let i2 ← placement.ATTEMPT_SIGNS
      if i1 < i2
      then
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            free v
        let i4 ← lift (UScalar.cast .Usize i3)
        let open1 ← placement.Taken.take «open» i4
        ok (cont (iter1, open1))
      else ok (cont (iter1, «open»))

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]: loop 3:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.Placement.new_loop3
  (iter : core.ops.range.Range Std.Usize) («open» : placement.Taken)
  (signs : Std.Usize) (each : Std.Usize) (free : alloc.vec.Vec Std.U32) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, open1) => placement.Placement.new_loop3.body signs each free
      iter1 open1)
    (iter, «open»)

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]: loop body 4:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop_body]
def _root_.moulin_block.placement.Placement.new_loop4.body
  (squared : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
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
    ok (cont (iter1, pairs1))

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]: loop 4:
    Source: 'moulin/block/src/placement.rs' -/
@[rust_loop]
def _root_.moulin_block.placement.Placement.new_loop4
  (iter : core.ops.range.Range Std.Usize) (squared : alloc.vec.Vec Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => placement.Placement.new_loop4.body squared iter1
      pairs1)
    (iter, pairs)

/-- [moulin_block::placement::{moulin_block::placement::Placement}::new]:
    Source: 'moulin/block/src/placement.rs' -/
def _root_.moulin_block.placement.Placement.new
  (profile : moulin_lines.profile.Profile) (group : Std.Usize) :
  Result placement.Placement
  := do
  let lines ← moulin_lines.layout.Profile.lines profile
  let (sets, «stacks», full, places) ← placement.rows profile.attempts
  let copies ← moulin_mpc.mac.Stacks.ciphertexts «stacks»
  let i := alloc.vec.Vec.len sets
  let slots ←
    placement.Placement.new_loop0 { start := 0#usize, «end» := i } sets
      (alloc.vec.Vec.new Bool)
  let s := alloc.vec.Vec.deref sets
  let i1 ← core.num.Usize.div_ceil full group
  let i2 ← moulin_mpc.mac.MASKS * i1
  let met ← placement.met s profile.attempts group i2
  let s1 := alloc.vec.Vec.deref met
  let (copy_numbers, slots1) ← placement.take_copies slots s1 copies
  let i3 := alloc.vec.Vec.len met
  let i4 ← i3 / moulin_mpc.layout.SLOTS
  let first_twin ← copies + i4
  let (twins, twin_ciphertexts) ←
    placement.twin_slots profile «stacks» places first_twin
  let i5 := alloc.vec.Vec.len twins
  let i6 ← 2#usize * i5
  let slots2 ←
    placement.Placement.new_loop1 { start := 0#usize, «end» := i6 } slots1
      twins
  let fixed ← first_twin + twin_ciphertexts
  let (plain, slots3) ←
    placement.Taken.first slots2 0#usize moulin_unaided.placement.KEY_VECTOR
  let i7 := alloc.vec.Vec.len slots3
  let i8 ← moulin_mpc.layout.SLOTS * fixed
  massert (i7 <= i8)
  let asked ← alloc.vec.from_elem core.clone.CloneBool false fixed
  let i9 := alloc.vec.Vec.len twins
  let (asked1, «open») ←
    placement.Placement.new_loop2 { start := lines, «end» := i9 } twins asked
      (alloc.vec.Vec.new Bool)
  let signs ← moulin_lines.layout.Profile.outer profile
  let i10 ← placement.ATTEMPT_SIGNS
  let each ← i10 + moulin_mpc.gadgets.NOISE_MASKS
  let s2 := alloc.vec.Vec.deref asked1
  let i11 ← each * profile.attempts
  let i12 ← signs + i11
  let squared ← placement.squared slots3 s2 i12
  let s3 := alloc.vec.Vec.deref squared
  let i13 ← each * profile.attempts
  let i14 ← signs + i13
  let free ← placement.free_slots slots3 s3 i14
  let i15 := alloc.vec.Vec.len free
  let open1 ←
    placement.Placement.new_loop3 { start := 0#usize, «end» := i15 } «open»
      signs each free
  let pairs ← placement.pairs «stacks» full group first_twin fixed
  let s4 := alloc.vec.Vec.deref squared
  let i16 := alloc.vec.Vec.len pairs
  let opened ← placement.opened_squares open1 s4 i16
  let i17 := alloc.vec.Vec.len squared
  let pairs1 ←
    placement.Placement.new_loop4 { start := 0#usize, «end» := i17 } squared
      pairs
  let i18 := alloc.vec.Vec.len squared
  let i19 ← i18 - 1#usize
  let i20 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      squared i19
  let i21 ← i20 + 1#usize
  let ciphertexts ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize fixed i21
  let i22 ← 5#usize * lines
  let i23 ← signs + i22
  let i24 ← moulin_lines.layout.Profile.coordinates profile
  let i25 ← 3#usize * i24
  let i26 ← i23 + i25
  let i27 ← placement.MADE * profile.attempts
  let made ← i26 + i27
  let s5 := alloc.vec.Vec.deref pairs1
  let s6 := alloc.vec.Vec.deref opened
  let i28 ← made / placement.ROOM
  let layout ← moulin_mpc.layout.Layout.new ciphertexts s5 s6 3#usize i28
  ok
    {
      layout,
      profile,
      group,
      sets,
      copies,
      met,
      copy_numbers,
      twins,
      plain,
      free
    }

end moulin_block
