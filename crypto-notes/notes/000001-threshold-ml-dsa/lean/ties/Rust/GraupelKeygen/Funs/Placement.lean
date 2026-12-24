-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::twins]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.Placement.impl.twins_loop.body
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

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::twins]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.Placement.impl.twins_loop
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

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::twins]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Placement.impl.twins
  (self : placement.Placement) (program1 : moulin_mpc.program.Program)
  (region : Std.Usize) (first : Std.Usize) (count : Std.Usize) :
  Result ((Array moulin_mpc.program.Wires 2#usize) ×
    moulin_mpc.program.Program)
  := do
  let left := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire count
  let right := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire count
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.twin_starts region
  let i1 ← i + first
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.twin_starts region
  let i3 ← i2 + first
  let i4 ← i3 + count
  let (left1, right1) ←
    placement.Placement.impl.twins_loop { start := i1, «end» := i4 } 
      self.twins left right
  let s := alloc.vec.Vec.deref left1
  let (w, program2) ← moulin_mpc.program.Program.list program1 s
  let s1 := alloc.vec.Vec.deref right1
  let (w1, program3) ← moulin_mpc.program.Program.list program2 s1
  ok (Array.make 2#usize [ w, w1 ], program3)

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::slots]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.Placement.slots_loop.body
  (slots1 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some i =>
    let i1 ← Slice.index_usize slots1 i
    let wires1 ← alloc.vec.Vec.push wires i1
    ok (cont (iter1, wires1))

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::slots]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.Placement.slots_loop
  (iter : core.ops.range.Range Std.Usize) (slots1 : Slice Std.U32)
  (wires : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, wires1) => placement.Placement.slots_loop.body slots1 iter1
      wires1)
    (iter, wires)

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::slots]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Placement.slots
  (program1 : moulin_mpc.program.Program) (slots1 : Slice Std.U32) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i := Slice.len slots1
  let wires := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire i
  let i1 := Slice.len slots1
  let wires1 ←
    placement.Placement.slots_loop { start := 0#usize, «end» := i1 } slots1
      wires
  let s := alloc.vec.Vec.deref wires1
  moulin_mpc.program.Program.list program1 s

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::free]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Placement.impl.free
  (self : placement.Placement) (program1 : moulin_mpc.program.Program)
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
  placement.Placement.slots program1 s

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::rows]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Placement.rows
  (self : placement.Placement) :
  Result (alloc.vec.Vec moulin_mpc.mac.Placed)
  := do
  alloc.vec.CloneVec.clone moulin_mpc.mac.Placed.Insts.CoreCloneClone self.sets

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::layout]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Placement.impl.layout
  (self : placement.Placement) : Result moulin_mpc.layout.Layout := do
  ok self.layout

/-- [graupel_keygen::placement::{graupel_keygen::placement::Taken}::take]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.Taken.take_loop.body
  («at» : Std.Usize) (self : placement.Taken) :
  Result (ControlFlow placement.Taken (alloc.vec.Vec Bool))
  := do
  let i := alloc.vec.Vec.len self
  if i <= «at»
  then let v ← alloc.vec.Vec.push self false
       ok (cont v)
  else ok (done self)

/-- [graupel_keygen::placement::{graupel_keygen::placement::Taken}::take]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.Taken.take_loop
  (self : placement.Taken) («at» : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun self1 => placement.Taken.take_loop.body «at» self1)
    self

/-- [graupel_keygen::placement::{graupel_keygen::placement::Taken}::take]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Taken.take
  (self : placement.Taken) («at» : Std.Usize) : Result placement.Taken := do
  let v ← placement.Taken.take_loop self «at»
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v «at»
  massert (¬ b)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v «at»
  let v1 := index_mut_back true
  ok v1

/-- [graupel_keygen::placement::{impl core::cmp::PartialEq<graupel_keygen::placement::Square> for graupel_keygen::placement::Square}::eq]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Square.Insts.CoreCmpPartialEqSquare.eq
  (self : placement.Square) (other : placement.Square) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [graupel_keygen::placement::free_squares]: loop body 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.free_squares_loop0_loop0.body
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

/-- [graupel_keygen::placement::free_squares]: loop 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.free_squares_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (free : Slice Std.U32)
  («open» : placement.Taken) (v : Std.Usize) (square : placement.Square) :
  Result (placement.Taken × Std.Usize)
  := do
  loop
    (fun (iter1, open1, v1) => placement.free_squares_loop0_loop0.body free
      square iter1 open1 v1)
    (iter, «open», v)

/-- [graupel_keygen::placement::free_squares]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.free_squares_loop0.body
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

/-- [graupel_keygen::placement::free_squares]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.free_squares_loop0
  (iter : core.ops.range.Range Std.Usize) (regions : Slice placement.Region)
  (free : Slice Std.U32) («open» : placement.Taken) (v : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, open1, v1) => placement.free_squares_loop0.body regions free
      iter1 open1 v1)
    (iter, «open», v)

/-- [graupel_keygen::placement::free_squares]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.free_squares
  (regions : Slice placement.Region) (free : Slice Std.U32)
  («open» : placement.Taken) :
  Result placement.Taken
  := do
  let i := Slice.len regions
  placement.free_squares_loop0 { start := 0#usize, «end» := i } regions free
    «open» 0#usize

/-- [graupel_keygen::placement::{graupel_keygen::placement::Taken}::free]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Taken.free
  (self : placement.Taken) («at» : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self
  if «at» >= i
  then ok true
  else
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) self
        «at»
    ok (¬ b)

/-- [graupel_keygen::placement::free_slots]: loop body 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.free_slots_loop0_loop0.body
  (slots1 : placement.Taken) (need : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (free : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some «at» =>
    let b ← placement.Taken.free slots1 «at»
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

/-- [graupel_keygen::placement::free_slots]: loop 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.free_slots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken)
  (need : Std.Usize) (free : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, free1) => placement.free_slots_loop0_loop0.body slots1 need
      iter1 free1)
    (iter, free)

/-- [graupel_keygen::placement::free_slots]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.free_slots_loop0.body
  (slots1 : placement.Taken) (squared : Slice Std.Usize) (need : Std.Usize)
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
      placement.free_slots_loop0_loop0 { start := i2, «end» := i5 } slots1 need
        free
    ok (cont (iter1, free1))

/-- [graupel_keygen::placement::free_slots]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.free_slots_loop0
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken)
  (squared : Slice Std.Usize) (need : Std.Usize) (free : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, free1) => placement.free_slots_loop0.body slots1 squared need
      iter1 free1)
    (iter, free)

/-- [graupel_keygen::placement::free_slots]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.free_slots
  (slots1 : placement.Taken) (squared : Slice Std.Usize) (need : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let free := alloc.vec.Vec.with_capacity Std.U32 need
  let i := Slice.len squared
  placement.free_slots_loop0 { start := 0#usize, «end» := i } slots1 squared
    need free

/-- [graupel_keygen::placement::twin_squares]: loop body 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.twin_squares_loop0_loop0.body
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

/-- [graupel_keygen::placement::twin_squares]: loop 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.twin_squares_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (twins : Slice (Array Std.U32 2#usize)) (asked : Slice Bool)
  («open» : placement.Taken) (v : Std.Usize) (square : placement.Square) :
  Result ((Slice Bool) × placement.Taken × Std.Usize)
  := do
  loop
    (fun (iter1, asked1, open1, v1) => placement.twin_squares_loop0_loop0.body
      twins square iter1 asked1 open1 v1)
    (iter, asked, «open», v)

/-- [graupel_keygen::placement::twin_squares]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.twin_squares_loop0.body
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

/-- [graupel_keygen::placement::twin_squares]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.twin_squares_loop0
  (iter : core.ops.range.Range Std.Usize) (regions : Slice placement.Region)
  (twins : Slice (Array Std.U32 2#usize)) (asked : Slice Bool)
  («open» : placement.Taken) (v : Std.Usize) :
  Result ((Slice Bool) × placement.Taken)
  := do
  loop
    (fun (iter1, asked1, open1, v1) => placement.twin_squares_loop0.body
      regions twins iter1 asked1 open1 v1)
    (iter, asked, «open», v)

/-- [graupel_keygen::placement::twin_squares]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.twin_squares
  (regions : Slice placement.Region) (twins : Slice (Array Std.U32 2#usize))
  (asked : Slice Bool) («open» : placement.Taken) :
  Result ((Slice Bool) × placement.Taken)
  := do
  let i := Slice.len regions
  placement.twin_squares_loop0 { start := 0#usize, «end» := i } regions twins
    asked «open» 0#usize

/-- [graupel_keygen::placement::opened_squares]: loop body 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.opened_squares_loop0_loop0.body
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

/-- [graupel_keygen::placement::opened_squares]: loop 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.opened_squares_loop0_loop0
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

/-- [graupel_keygen::placement::opened_squares]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.opened_squares_loop0.body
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

/-- [graupel_keygen::placement::opened_squares]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.opened_squares_loop0
  (iter : core.ops.range.Range Std.Usize) («open» : placement.Taken)
  (squared : Slice Std.Usize) (first_pair : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result (alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  := do
  loop
    (fun (iter1, runs1) => placement.opened_squares_loop0.body «open» squared
      first_pair iter1 runs1)
    (iter, runs)

/-- [graupel_keygen::placement::opened_squares]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.opened_squares
  («open» : placement.Taken) (squared : Slice Std.Usize)
  (first_pair : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  := do
  let i := Slice.len squared
  placement.opened_squares_loop0 { start := 0#usize, «end» := i } «open»
    squared first_pair (alloc.vec.Vec.new (Std.Usize × (core.ops.range.Range
    Std.Usize)))

/-- [graupel_keygen::placement::{graupel_keygen::placement::Taken}::empty]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.Taken.empty_loop.body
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

/-- [graupel_keygen::placement::{graupel_keygen::placement::Taken}::empty]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.Taken.empty_loop
  (iter : core.ops.range.Range Std.Usize) (self : placement.Taken)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => placement.Taken.empty_loop.body self iter1 count1)
    (iter, count)

/-- [graupel_keygen::placement::{graupel_keygen::placement::Taken}::empty]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Taken.empty
  (self : placement.Taken) (k : Std.Usize) : Result Std.Usize := do
  let i ← moulin_mpc.layout.SLOTS * k
  let i1 ← k + 1#usize
  let i2 ← moulin_mpc.layout.SLOTS * i1
  placement.Taken.empty_loop { start := i, «end» := i2 } self 0#usize

/-- [graupel_keygen::placement::SQUARED_EMPTY]
    Source: 'graupel/keygen/src/placement.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.placement.SQUARED_EMPTY : Std.Usize := 5461#usize

/-- [graupel_keygen::placement::squared]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.squared_loop0.body
  (slots1 : placement.Taken) (asked : Slice Bool) (need : Std.Usize)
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
    let empty ← placement.Taken.empty slots1 k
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

/-- [graupel_keygen::placement::squared]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.squared_loop0
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken)
  (asked : Slice Bool) (need : Std.Usize) (squared : alloc.vec.Vec Std.Usize)
  («have» : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, squared1, have1) => placement.squared_loop0.body slots1 asked
      need iter1 squared1 have1)
    (iter, squared, «have»)

/-- [graupel_keygen::placement::squared]: loop body 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.squared_loop1.body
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

/-- [graupel_keygen::placement::squared]: loop 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.squared_loop1
  (need : Std.Usize) (squared : alloc.vec.Vec Std.Usize) («have» : Std.Usize)
  (next : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (squared1, have1, next1) => placement.squared_loop1.body need squared1
      have1 next1)
    (squared, «have», next)

/-- [graupel_keygen::placement::squared]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.squared
  (slots1 : placement.Taken) (asked : Slice Bool) (need : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len asked
  let (squared, «have») ←
    placement.squared_loop0 { start := 0#usize, «end» := i } slots1 asked need
      (alloc.vec.Vec.new Std.Usize) 0#usize
  let next := Slice.len asked
  placement.squared_loop1 need squared «have» next

/-- [graupel_keygen::placement::total]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.total_loop.body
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

/-- [graupel_keygen::placement::total]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.total_loop
  (iter : core.ops.range.Range Std.Usize) (regions : Slice placement.Region)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => placement.total_loop.body regions iter1 sum1)
    (iter, sum)

/-- [graupel_keygen::placement::total]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.total (regions : Slice placement.Region) : Result Std.Usize := do
  let i := Slice.len regions
  placement.total_loop { start := 0#usize, «end» := i } regions 0#usize

/-- Trait implementation: [graupel_keygen::placement::{impl core::cmp::PartialEq<graupel_keygen::placement::Square> for graupel_keygen::placement::Square}]
    Source: 'graupel/keygen/src/placement.rs' -/
@[reducible]
impl_def placement.Square.Insts.CoreCmpPartialEqSquare : core.cmp.PartialEq
  placement.Square placement.Square := {
  eq := placement.Square.Insts.CoreCmpPartialEqSquare.eq
  ne := core.cmp.PartialEq.ne.trait_default
    placement.Square.Insts.CoreCmpPartialEqSquare
}

/-- [graupel_keygen::placement::twin_slots]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.twin_slots_loop0.body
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

/-- [graupel_keygen::placement::twin_slots]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.twin_slots_loop0
  (iter : core.ops.range.Range Std.Usize) (twins : Slice placement.Region)
  (unasked : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, unasked1) => placement.twin_slots_loop0.body twins iter1
      unasked1)
    (iter, unasked)

/-- [graupel_keygen::placement::twin_slots]: loop body 2:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.twin_slots_loop1_loop0.body
  («stacks» : moulin_mpc.mac.Stacks) (unasked : Std.Usize) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (slots1 : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 2#usize))) (alloc.vec.Vec (Array Std.U32 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots1)
  | some l =>
    let i := alloc.vec.Vec.len slots1
    if i < unasked
    then
      let i1 ← moulin_mpc.mac.Stacks.key «stacks» place l
      let i2 ← lift (UScalar.cast .U32 i1)
      let i3 ← moulin_mpc.mac.Stacks.mask «stacks» place l
      let i4 ← lift (UScalar.cast .U32 i3)
      let slots2 ←
        alloc.vec.Vec.push slots1 (Array.make 2#usize [ i2, i4 ] : Array
          Std.U32 2#usize)
      ok (cont (iter1, slots2))
    else ok (cont (iter1, slots1))

/-- [graupel_keygen::placement::twin_slots]: loop 2:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.twin_slots_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) («stacks» : moulin_mpc.mac.Stacks)
  (unasked : Std.Usize) (slots1 : alloc.vec.Vec (Array Std.U32 2#usize))
  (place : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, slots2) => placement.twin_slots_loop1_loop0.body «stacks»
      unasked place iter1 slots2)
    (iter, slots1)

/-- [graupel_keygen::placement::twin_slots]: loop body 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.twin_slots_loop1.body
  («stacks» : moulin_mpc.mac.Stacks) (places : placement.Taken)
  (unasked : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (slots1 : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 2#usize))) (alloc.vec.Vec (Array Std.U32 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots1)
  | some place =>
    let b ← placement.Taken.free places place
    if b
    then
      let i ← moulin_mpc.mac.Stacks.masks_at «stacks» place
      let slots2 ←
        placement.twin_slots_loop1_loop0 { start := 0#usize, «end» := i }
          «stacks» unasked slots1 place
      ok (cont (iter1, slots2))
    else ok (cont (iter1, slots1))

/-- [graupel_keygen::placement::twin_slots]: loop 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.twin_slots_loop1
  (iter : core.ops.range.Range Std.Usize) («stacks» : moulin_mpc.mac.Stacks)
  (places : placement.Taken) (unasked : Std.Usize)
  (slots1 : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, slots2) => placement.twin_slots_loop1.body «stacks» places
      unasked iter1 slots2)
    (iter, slots1)

/-- [graupel_keygen::placement::twin_slots]: loop body 3:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.twin_slots_loop2.body
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (slots1 : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 2#usize))) (alloc.vec.Vec (Array Std.U32 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots1)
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
    let slots2 ←
      alloc.vec.Vec.push slots1 (Array.make 2#usize [ i5, i7 ] : Array Std.U32
        2#usize)
    ok (cont (iter1, slots2))

/-- [graupel_keygen::placement::twin_slots]: loop 3:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.twin_slots_loop2
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (slots1 : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 2#usize))
  := do
  loop
    (fun (iter1, slots2) => placement.twin_slots_loop2.body first iter1 slots2)
    (iter, slots1)

/-- [graupel_keygen::placement::twin_slots]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.twin_slots
  (twins : Slice placement.Region) («stacks» : moulin_mpc.mac.Stacks)
  (places : placement.Taken) (first : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U32 2#usize)) × Std.Usize)
  := do
  let i := Slice.len twins
  let unasked ←
    placement.twin_slots_loop0 { start := 0#usize, «end» := i } twins 0#usize
  let i1 ← moulin_mpc.mac.Stacks.count «stacks»
  let i2 ← moulin_mpc.layout.SLOTS * i1
  let slots1 ←
    placement.twin_slots_loop1 { start := 0#usize, «end» := i2 } «stacks»
      places unasked (alloc.vec.Vec.new (Array Std.U32 2#usize))
  let i3 ← placement.total twins
  let i4 := alloc.vec.Vec.len slots1
  let rest ← i3 - i4
  let slots2 ←
    placement.twin_slots_loop2 { start := 0#usize, «end» := rest } first slots1
  let i5 ← core.num.Usize.div_ceil rest moulin_mpc.layout.SLOTS
  let i6 ← 2#usize * i5
  ok (slots2, i6)

/-- [graupel_keygen::placement::take_rows]: loop body 2:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.take_rows_loop0_loop0_loop0.body
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots1)
  | some l =>
    let w ← moulin_mpc.mac.Placed.key_beside set r k l
    let i ← lift (UScalar.cast .Usize w)
    let slots2 ← placement.Taken.take slots1 i
    ok (cont (iter1, slots2))

/-- [graupel_keygen::placement::take_rows]: loop 2:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.take_rows_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken)
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) (k : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots2) => placement.take_rows_loop0_loop0_loop0.body set r k
      iter1 slots2)
    (iter, slots1)

/-- [graupel_keygen::placement::take_rows]: loop body 3:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.take_rows_loop0_loop0_loop1.body
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots1)
  | some l =>
    let w ← moulin_mpc.mac.Placed.key_beside set r k l
    let i ← lift (UScalar.cast .Usize w)
    let slots2 ← placement.Taken.take slots1 i
    ok (cont (iter1, slots2))

/-- [graupel_keygen::placement::take_rows]: loop 3:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.take_rows_loop0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken)
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) (k : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots2) => placement.take_rows_loop0_loop0_loop1.body set r k
      iter1 slots2)
    (iter, slots1)

/-- [graupel_keygen::placement::take_rows]: loop body 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.take_rows_loop0_loop0.body
  (set : moulin_mpc.mac.Placed) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots1)
  | some k =>
    let w ← moulin_mpc.mac.Placed.mask set r k
    let i ← lift (UScalar.cast .Usize w)
    let slots2 ← placement.Taken.take slots1 i
    if k = 0#usize
    then
      let slots3 ←
        placement.take_rows_loop0_loop0_loop0
          { start := 0#usize, «end» := moulin_mpc.mac.KEYS } slots2 set r k
      ok (cont (iter1, slots3))
    else
      let i1 ← moulin_mpc.mac.Placed.place set r k
      let i2 ← k - 1#usize
      let i3 ← moulin_mpc.mac.Placed.place set r i2
      if i1 != i3
      then
        let slots3 ←
          placement.take_rows_loop0_loop0_loop1
            { start := 0#usize, «end» := moulin_mpc.mac.KEYS } slots2 set r k
        ok (cont (iter1, slots3))
      else ok (cont (iter1, slots2))

/-- [graupel_keygen::placement::take_rows]: loop 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.take_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken)
  (set : moulin_mpc.mac.Placed) (r : Std.Usize) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots2) => placement.take_rows_loop0_loop0.body set r iter1
      slots2)
    (iter, slots1)

/-- [graupel_keygen::placement::take_rows]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.take_rows_loop0.body
  (set : moulin_mpc.mac.Placed) (iter : core.ops.range.Range Std.Usize)
  (slots1 : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots1)
  | some r =>
    let i ← moulin_mpc.mac.Placed.impl.masks set
    let slots2 ←
      placement.take_rows_loop0_loop0 { start := 0#usize, «end» := i } slots1
        set r
    ok (cont (iter1, slots2))

/-- [graupel_keygen::placement::take_rows]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.take_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken)
  (set : moulin_mpc.mac.Placed) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots2) => placement.take_rows_loop0.body set iter1 slots2)
    (iter, slots1)

/-- [graupel_keygen::placement::take_rows]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.take_rows
  (slots1 : placement.Taken) (set : moulin_mpc.mac.Placed) :
  Result placement.Taken
  := do
  let i ← moulin_mpc.mac.Placed.impl.rows set
  placement.take_rows_loop0 { start := 0#usize, «end» := i } slots1 set

/-- [graupel_keygen::placement::{graupel_keygen::placement::Taken}::first]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.Taken.first_loop.body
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

/-- [graupel_keygen::placement::{graupel_keygen::placement::Taken}::first]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.Taken.first_loop
  (self : placement.Taken) (count : Std.Usize) (found : alloc.vec.Vec Std.U32)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × placement.Taken)
  := do
  loop
    (fun (self1, found1, at1) => placement.Taken.first_loop.body count self1
      found1 at1)
    (self, found, «at»)

/-- [graupel_keygen::placement::{graupel_keygen::placement::Taken}::first]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Taken.first
  (self : placement.Taken) (first : Std.Usize) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × placement.Taken)
  := do
  let found := alloc.vec.Vec.with_capacity Std.U32 count
  placement.Taken.first_loop self count found first

/-- [graupel_keygen::placement::place]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.place_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec placement.Set)
  (iter : core.ops.range.Range Std.Usize) (taken : placement.Taken)
  (next : Std.Usize) (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken ×
    Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (placement.Taken ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (taken, places))
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice placement.Set)
        v s
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice placement.Set)
        v s
    let i1 ← core.num.Usize.div_ceil s2.masks i
    let count ← s1.rows * i1
    let (v1, taken1) ← placement.Taken.first taken next count
    let places1 ← alloc.vec.Vec.push places v1
    let next1 ← next + count
    ok (cont (iter1, taken1, next1, places1))

/-- [graupel_keygen::placement::place]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.place_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec placement.Set) (taken : placement.Taken)
  (next : Std.Usize) (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (placement.Taken × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, taken1, next1, places1) => placement.place_loop0.body i v
      iter1 taken1 next1 places1)
    (iter, taken, next, places)

/-- [graupel_keygen::placement::place]: loop body 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.place_loop1.body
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

/-- [graupel_keygen::placement::place]: loop 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.place_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec placement.Set)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  («stacks» : moulin_mpc.mac.Stacks)
  (sets : alloc.vec.Vec moulin_mpc.mac.Placed) :
  Result (alloc.vec.Vec moulin_mpc.mac.Placed)
  := do
  loop
    (fun (iter1, sets1) => placement.place_loop1.body v places «stacks» iter1
      sets1)
    (iter, sets)

/-- [graupel_keygen::placement::place]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.place
  (needs : placement.Needs) :
  Result ((alloc.vec.Vec moulin_mpc.mac.Placed) × moulin_mpc.mac.Stacks ×
    placement.Taken)
  := do
  let i := alloc.vec.Vec.len needs.sets
  let places := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i
  let i1 := alloc.vec.Vec.len needs.sets
  let (taken, places1) ←
    placement.place_loop0 { start := 0#usize, «end» := i1 } needs.masks
      needs.sets (alloc.vec.Vec.new Bool) 0#usize places
  let i2 := alloc.vec.Vec.len taken
  let i3 ← core.num.Usize.div_ceil i2 moulin_mpc.layout.SLOTS
  let masks ← alloc.vec.from_elem core.clone.CloneUsize needs.masks i3
  let s := alloc.vec.Vec.deref masks
  let «stacks» ← moulin_mpc.mac.Stacks.new s
  let i4 := alloc.vec.Vec.len needs.sets
  let sets := alloc.vec.Vec.with_capacity moulin_mpc.mac.Placed i4
  let i5 := alloc.vec.Vec.len needs.sets
  let sets1 ←
    placement.place_loop1 { start := 0#usize, «end» := i5 } needs.sets places1
      «stacks» sets
  ok (sets1, «stacks», taken)

/-- [graupel_keygen::placement::starts]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.starts_loop.body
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

/-- [graupel_keygen::placement::starts]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.starts_loop
  (iter : core.ops.range.Range Std.Usize) (regions : Slice placement.Region)
  (starts : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, starts1, next1) => placement.starts_loop.body regions iter1
      starts1 next1)
    (iter, starts, next)

/-- [graupel_keygen::placement::starts]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.starts
  (regions : Slice placement.Region) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len regions
  let starts := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len regions
  placement.starts_loop { start := 0#usize, «end» := i1 } regions starts
    0#usize

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::new]: loop body 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.Placement.new_loop0.body
  (sets : alloc.vec.Vec moulin_mpc.mac.Placed)
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots1)
  | some s =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) sets s
    let slots2 ← placement.take_rows slots1 p
    ok (cont (iter1, slots2))

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::new]: loop 0:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.Placement.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec moulin_mpc.mac.Placed) (slots1 : placement.Taken) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots2) => placement.Placement.new_loop0.body sets iter1
      slots2)
    (iter, slots1)

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::new]: loop body 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.Placement.new_loop1.body
  (twins : alloc.vec.Vec (Array Std.U32 2#usize))
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × placement.Taken)
    placement.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots1)
  | some v =>
    let i ← v / 2#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        2#usize)) twins i
    let i1 ← v % 2#usize
    let i2 ← Array.index_usize a i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let slots2 ← placement.Taken.take slots1 i3
    ok (cont (iter1, slots2))

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::new]: loop 1:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.Placement.new_loop1
  (iter : core.ops.range.Range Std.Usize) (slots1 : placement.Taken)
  (twins : alloc.vec.Vec (Array Std.U32 2#usize)) :
  Result placement.Taken
  := do
  loop
    (fun (iter1, slots2) => placement.Placement.new_loop1.body twins iter1
      slots2)
    (iter, slots1)

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::new]: loop body 2:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.Placement.new_loop2.body
  (first_twin : Std.Usize) (iter : core.ops.range.Range Std.Usize)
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
    let i2 ← first_twin + i1
    let i3 ← 2#usize * i
    let i4 ← first_twin + i3
    let i5 ← i4 + 1#usize
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ i2, i5 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, pairs1))

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::new]: loop 2:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.Placement.new_loop2
  (iter : core.ops.range.Range Std.Usize) (first_twin : Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => placement.Placement.new_loop2.body first_twin iter1
      pairs1)
    (iter, pairs)

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::new]: loop body 3:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.placement.Placement.new_loop3.body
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

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::new]: loop 3:
    Source: 'graupel/keygen/src/placement.rs' -/
@[rust_loop]
def _root_.graupel_keygen.placement.Placement.new_loop3
  (iter : core.ops.range.Range Std.Usize) (squared : alloc.vec.Vec Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) (ciphertexts : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, pairs1, ciphertexts1) => placement.Placement.new_loop3.body
      squared iter1 pairs1 ciphertexts1)
    (iter, pairs, ciphertexts)

/-- [graupel_keygen::placement::{graupel_keygen::placement::Placement}::new]:
    Source: 'graupel/keygen/src/placement.rs' -/
def _root_.graupel_keygen.placement.Placement.new
  (needs : placement.Needs) : Result placement.Placement := do
  let (sets, «stacks», places) ← placement.place needs
  let first_twin ← moulin_mpc.mac.Stacks.ciphertexts «stacks»
  let i := alloc.vec.Vec.len sets
  let slots1 ←
    placement.Placement.new_loop0 { start := 0#usize, «end» := i } sets
      (alloc.vec.Vec.new Bool)
  let s := alloc.vec.Vec.deref needs.twins
  let (twins, twin_ciphertexts) ←
    placement.twin_slots s «stacks» places first_twin
  let i1 := alloc.vec.Vec.len twins
  let i2 ← 2#usize * i1
  let slots2 ←
    placement.Placement.new_loop1 { start := 0#usize, «end» := i2 } slots1
      twins
  let fixed ← first_twin + twin_ciphertexts
  let asked ← alloc.vec.from_elem core.clone.CloneBool false fixed
  let s1 := alloc.vec.Vec.deref needs.free
  let need ← placement.total s1
  let s2 := alloc.vec.Vec.deref needs.twins
  let s3 := alloc.vec.Vec.deref twins
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut asked)
  let (s5, «open») ← placement.twin_squares s2 s3 s4 (alloc.vec.Vec.new Bool)
  let asked1 := deref_mut_back s5
  let s6 := alloc.vec.Vec.deref asked1
  let squared ← placement.squared slots2 s6 need
  let s7 := alloc.vec.Vec.deref squared
  let free ← placement.free_slots slots2 s7 need
  let s8 := alloc.vec.Vec.deref needs.free
  let s9 := alloc.vec.Vec.deref free
  let open1 ← placement.free_squares s8 s9 «open»
  let pairs ← moulin_mpc.mac.Stacks.pairs «stacks»
  let i3 ← fixed - first_twin
  let i4 ← i3 / 2#usize
  let pairs1 ←
    placement.Placement.new_loop2 { start := 0#usize, «end» := i4 } first_twin
      pairs
  let s10 := alloc.vec.Vec.deref squared
  let i5 := alloc.vec.Vec.len pairs1
  let opened ← placement.opened_squares open1 s10 i5
  let i6 := alloc.vec.Vec.len squared
  let (pairs2, ciphertexts) ←
    placement.Placement.new_loop3 { start := 0#usize, «end» := i6 } squared
      pairs1 fixed
  let s11 := alloc.vec.Vec.deref pairs2
  let s12 := alloc.vec.Vec.deref opened
  let layout1 ←
    moulin_mpc.layout.Layout.new ciphertexts s11 s12 needs.tosses 0#usize
  let s13 := alloc.vec.Vec.deref needs.twins
  let twin_starts ← placement.starts s13
  let s14 := alloc.vec.Vec.deref needs.free
  let free_starts ← placement.starts s14
  ok { layout := layout1, sets, twins, free, twin_starts, free_starts }

end graupel_keygen
