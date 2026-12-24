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

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::reads]: loop body 0:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.reads_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.Usize) (i7 : Std.U64) (i8 : Std.U64) (a3 : Std.Usize)
  (i9 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (read : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done read)
  | some k =>
    let i10 ←
      moulin_lines.layout.Profile.kind
        {
          prime := i,
          levels := i1,
          directions := i2,
          mixed := i3,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i4,
          own_long := i5,
          attempts := i6,
          variance := i7,
          noise := i8
        } a3 i9
    let i11 ←
      moulin_lines.layout.Profile.weight
        {
          prime := i,
          levels := i1,
          directions := i2,
          mixed := i3,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i4,
          own_long := i5,
          attempts := i6,
          variance := i7,
          noise := i8
        } i10 k
    if i11 != 0#u64
    then
      let i12 ← i9 / i
      let i13 ← i9 % i
      let i14 ←
        moulin_lines.layout.Profile.meets
          {
            prime := i,
            levels := i1,
            directions := i2,
            mixed := i3,
            counts := a,
            weights := a1,
            lengths := a2,
            own_short := i4,
            own_long := i5,
            attempts := i6,
            variance := i7,
            noise := i8
          } a3 i12 i13 k
      let read1 ← alloc.vec.Vec.push read i14
      ok (cont (iter1, read1))
    else ok (cont (iter1, read))

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::reads]: loop 0:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.reads_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.Usize) (i7 : Std.U64) (i8 : Std.U64) (a3 : Std.Usize)
  (i9 : Std.Usize) (read : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, read1) =>
      maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.reads_loop.body i i1 i2
      i3 a a1 a2 i4 i5 i6 i7 i8 a3 i9 iter1 read1)
    (iter, read)

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::reads]:
    Source: 'moulin/block/src/maps.rs' -/
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.reads
  (self : maps.Lines) (output : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let lines ← moulin_lines.layout.Profile.lines self.profile
  let l ← output % lines
  let i ← moulin_lines.layout.Profile.plane self.profile
  let i1 ← self.profile.mixed + 1#usize
  let i2 ← i * i1
  let i3 ← moulin_lines.layout.Profile.dropped self.profile
  let kept ← i2 - i3
  let place ←
    if l < kept
    then ok l
    else do
         let i4 ← moulin_lines.layout.Profile.dropped self.profile
         l + i4
  let i4 ← moulin_lines.layout.Profile.plane self.profile
  let a ← place / i4
  let i5 ← moulin_lines.layout.Profile.plane self.profile
  let i6 ← place % i5
  let («from», «to») ←
    if output < lines
    then ok (0#usize, moulin_lines.profile.SHORT)
    else ok (moulin_lines.profile.SHORT, self.profile.levels)
  let i7 ← moulin_lines.layout.Profile.points self.profile
  let i8 ← i7 + output
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i8 ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let read ←
    maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.reads_loop
      { start := «from», «end» := «to» } self.profile.prime self.profile.levels
      self.profile.directions self.profile.mixed self.profile.counts
      self.profile.weights self.profile.lengths self.profile.own_short
      self.profile.own_long self.profile.attempts self.profile.variance
      self.profile.noise a i6 ret
  ok (some read)

/-- [moulin_block::maps::{moulin_block::maps::Lines}::spread]: loop body 1:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_block.maps.Lines.spread_loop0_loop0.body
  (q : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weights : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some kind =>
    let i8 ←
      moulin_lines.layout.Profile.weight
        {
          prime := q,
          levels := i,
          directions := i1,
          mixed := i2,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i3,
          own_long := i4,
          attempts := i5,
          variance := i6,
          noise := i7
        } kind k
    let a3 ← Array.update weights kind i8
    ok (cont (iter1, a3))

/-- [moulin_block::maps::{moulin_block::maps::Lines}::spread]: loop 1:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_block.maps.Lines.spread_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (q : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) (k : Std.Usize)
  (weights : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, weights1) => maps.Lines.spread_loop0_loop0.body q i i1 i2 a a1
      a2 i3 i4 i5 i6 i7 k iter1 weights1)
    (iter, weights)

/-- [moulin_block::maps::{moulin_block::maps::Lines}::spread]: loop body 2:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_block.maps.Lines.spread_loop0_loop1.body
  (self : maps.Lines) (v : alloc.vec.Vec Std.U8)
  (on : Slice moulin_core.field.Fp) (kinds : Slice Std.Usize)
  (start : Std.Usize) (row : Std.Usize) (shift : Std.Usize)
  (weights : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let z ← c + shift
    let f ← Slice.index_usize on c
    let value ← moulin_core.field.Fp.value f
    let s := alloc.vec.Vec.deref v
    let i ← moulin_lines.signs.bit s row c
    let signed ←
      if i = 1#u64
      then do
           let i1 ← moulin_core.field.P
           i1 - value
      else ok value
    let i1 ← Slice.index_usize kinds c
    let i2 ← Array.index_usize weights i1
    let i3 ← i2 * signed
    let z1 ← if z < self.profile.prime
             then ok z
             else z - self.profile.prime
    let i4 ← start + z1
    let i5 ← Slice.index_usize sums i4
    let i6 ← i5 + i3
    let s1 ← Slice.update sums i4 i6
    ok (cont (iter1, s1))

/-- [moulin_block::maps::{moulin_block::maps::Lines}::spread]: loop 2:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_block.maps.Lines.spread_loop0_loop1
  (self : maps.Lines) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U8) (sums : Slice Std.U64)
  (on : Slice moulin_core.field.Fp) (kinds : Slice Std.Usize)
  (start : Std.Usize) (row : Std.Usize) (shift : Std.Usize)
  (weights : Array Std.U64 4#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => maps.Lines.spread_loop0_loop1.body self v on kinds
      start row shift weights iter1 sums1)
    (iter, sums)

/-- [moulin_block::maps::{moulin_block::maps::Lines}::spread]: loop body 0:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_block.maps.Lines.spread_loop0.body
  (self : maps.Lines) (v : alloc.vec.Vec Std.U8)
  (on : Slice moulin_core.field.Fp) (kinds : Slice Std.Usize) (a : Std.Usize)
  (b : Std.Usize) (q : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a1 : Array Std.Usize 3#usize)
  (a2 : Array (Array Std.U64 6#usize) 3#usize)
  (a3 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let i8 ← a * k
    let i9 ← b + i8
    let i10 ← i9 % self.profile.prime
    let start ←
      moulin_lines.layout.Profile.point
        {
          prime := q,
          levels := i,
          directions := i1,
          mixed := i2,
          counts := a1,
          weights := a2,
          lengths := a3,
          own_short := i3,
          own_long := i4,
          attempts := i5,
          variance := i6,
          noise := i7
        } k i10 0#usize
    let row ←
      moulin_lines.signs.Profile.row
        {
          prime := q,
          levels := i,
          directions := i1,
          mixed := i2,
          counts := a1,
          weights := a2,
          lengths := a3,
          own_short := i3,
          own_long := i4,
          attempts := i5,
          variance := i6,
          noise := i7
        } a k b
    let i11 ← a * a
    let i12 ← i11 * k
    let shift ← i12 % self.profile.prime
    let weights := Array.repeat 4#usize 0#u64
    let weights1 ←
      maps.Lines.spread_loop0_loop0
        { start := 0#usize, «end» := moulin_lines.profile.KINDS } q i i1 i2 a1
        a2 a3 i3 i4 i5 i6 i7 k weights
    let sums1 ←
      maps.Lines.spread_loop0_loop1 self
        { start := 0#usize, «end» := self.profile.prime } v sums on kinds start
        row shift weights1
    ok (cont (iter1, sums1))

/-- [moulin_block::maps::{moulin_block::maps::Lines}::spread]: loop 0:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_block.maps.Lines.spread_loop0
  (self : maps.Lines) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U8) (sums : Slice Std.U64)
  (on : Slice moulin_core.field.Fp) (kinds : Slice Std.Usize) (a : Std.Usize)
  (b : Std.Usize) (q : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a1 : Array Std.Usize 3#usize)
  (a2 : Array (Array Std.U64 6#usize) 3#usize)
  (a3 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => maps.Lines.spread_loop0.body self v on kinds a b q i
      i1 i2 a1 a2 a3 i3 i4 i5 i6 i7 iter1 sums1)
    (iter, sums)

/-- [moulin_block::maps::{moulin_block::maps::Lines}::spread]:
    Source: 'moulin/block/src/maps.rs' -/
@[reducible]
def _root_.moulin_block.maps.Lines.spread
  (self : maps.Lines) (sums : Slice Std.U64) (on : Slice moulin_core.field.Fp)
  (kinds : Slice Std.Usize) (a : Std.Usize) (b : Std.Usize)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  maps.Lines.spread_loop0 self { start := «from», «end» := «to» } self.public
    sums on kinds a b self.profile.prime self.profile.levels
    self.profile.directions self.profile.mixed self.profile.counts
    self.profile.weights self.profile.lengths self.profile.own_short
    self.profile.own_long self.profile.attempts self.profile.variance
    self.profile.noise

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::transpose]: loop body 1:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop0_loop0.body
  (self : maps.Lines) (outputs : Slice moulin_core.field.Fp) (q : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) (lines : Std.Usize)
  (scale : moulin_core.field.Fp) (a3 : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (short : alloc.vec.Vec moulin_core.field.Fp)
  (long : alloc.vec.Vec moulin_core.field.Fp) (kinds : alloc.vec.Vec Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec moulin_core.field.Fp) ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec moulin_core.field.Fp) ×
    (alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (short, long, kinds))
  | some c =>
    let i8 ← self.profile.prime * b
    let i9 ← i8 + c
    let i10 ←
      moulin_lines.layout.Profile.kind
        {
          prime := q,
          levels := i,
          directions := i1,
          mixed := i2,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i3,
          own_long := i4,
          attempts := i5,
          variance := i6,
          noise := i7
        } a3 i9
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        kinds c
    let kinds1 := index_mut_back i10
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        kinds1 c
    if i11 < moulin_lines.profile.KINDS
    then
      let i12 ← self.profile.prime * b
      let i13 ← i12 + c
      let l ←
        moulin_lines.layout.Profile.place
          {
            prime := q,
            levels := i,
            directions := i1,
            mixed := i2,
            counts := a,
            weights := a1,
            lengths := a2,
            own_short := i3,
            own_long := i4,
            attempts := i5,
            variance := i6,
            noise := i7
          } a3 i13
      let f ← Slice.index_usize outputs l
      let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul scale f
      let i14 ← lines + l
      let f2 ← Slice.index_usize outputs i14
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) short c
      let (_, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) long c
      let long1 := index_mut_back2 f2
      let short1 := index_mut_back1 f1
      ok (cont (iter1, short1, long1, kinds1))
    else ok (cont (iter1, short, long, kinds1))

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::transpose]: loop 1:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop0_loop0
  (self : maps.Lines) (iter : core.ops.range.Range Std.Usize)
  (outputs : Slice moulin_core.field.Fp) (q : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) (lines : Std.Usize)
  (scale : moulin_core.field.Fp) (short : alloc.vec.Vec moulin_core.field.Fp)
  (long : alloc.vec.Vec moulin_core.field.Fp) (kinds : alloc.vec.Vec Std.Usize)
  (a3 : Std.Usize) (b : Std.Usize) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, short1, long1, kinds1) =>
      maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop0_loop0.body
      self outputs q i i1 i2 a a1 a2 i3 i4 i5 i6 i7 lines scale a3 b iter1
      short1 long1 kinds1)
    (iter, short, long, kinds)

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::transpose]: loop body 0:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop0.body
  (self : maps.Lines) (q : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) (v : alloc.vec.Vec Std.U8)
  (outputs : Slice moulin_core.field.Fp) (q1 : Std.Usize) (i8 : Std.Usize)
  (i9 : Std.Usize) (i10 : Std.Usize) (a3 : Array Std.Usize 3#usize)
  (a4 : Array (Array Std.U64 6#usize) 3#usize)
  (a5 : Array (Array Std.Usize 6#usize) 3#usize) (i11 : Std.U64)
  (i12 : Std.U64) (i13 : Std.Usize) (i14 : Std.U64) (i15 : Std.U64)
  (lines : Std.Usize) (scale : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U64)
  (short : alloc.vec.Vec moulin_core.field.Fp)
  (long : alloc.vec.Vec moulin_core.field.Fp) (kinds : alloc.vec.Vec Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec Std.Usize)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some ab =>
    let a6 ← ab / self.profile.prime
    let b ← ab % self.profile.prime
    let (short1, long1, kinds1) ←
      maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop0_loop0
        self { start := 0#usize, «end» := self.profile.prime } outputs q1 i8 i9
        i10 a3 a4 a5 i11 i12 i13 i14 i15 lines scale short long kinds a6 b
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let s1 := alloc.vec.Vec.deref short1
    let s2 := alloc.vec.Vec.deref kinds1
    let s3 ←
      maps.Lines.spread
        {
          profile :=
            {
              prime := q,
              levels := i,
              directions := i1,
              mixed := i2,
              counts := a,
              weights := a1,
              lengths := a2,
              own_short := i3,
              own_long := i4,
              attempts := i5,
              variance := i6,
              noise := i7
            },
          «public» := v
        } s s1 s2 a6 b 0#usize moulin_lines.profile.SHORT
    let sums1 := deref_mut_back s3
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums1)
    let s5 := alloc.vec.Vec.deref long1
    let s6 := alloc.vec.Vec.deref kinds1
    let s7 ←
      maps.Lines.spread
        {
          profile :=
            {
              prime := q,
              levels := i,
              directions := i1,
              mixed := i2,
              counts := a,
              weights := a1,
              lengths := a2,
              own_short := i3,
              own_long := i4,
              attempts := i5,
              variance := i6,
              noise := i7
            },
          «public» := v
        } s4 s5 s6 a6 b moulin_lines.profile.SHORT i8
    let sums2 := deref_mut_back1 s7
    ok (cont (iter1, sums2, short1, long1, kinds1))

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::transpose]: loop 0:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop0
  (self : maps.Lines) (iter : core.ops.range.Range Std.Usize) (q : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) (v : alloc.vec.Vec Std.U8)
  (outputs : Slice moulin_core.field.Fp) (q1 : Std.Usize) (i8 : Std.Usize)
  (i9 : Std.Usize) (i10 : Std.Usize) (a3 : Array Std.Usize 3#usize)
  (a4 : Array (Array Std.U64 6#usize) 3#usize)
  (a5 : Array (Array Std.Usize 6#usize) 3#usize) (i11 : Std.U64)
  (i12 : Std.U64) (i13 : Std.Usize) (i14 : Std.U64) (i15 : Std.U64)
  (lines : Std.Usize) (scale : moulin_core.field.Fp)
  (sums : alloc.vec.Vec Std.U64) (short : alloc.vec.Vec moulin_core.field.Fp)
  (long : alloc.vec.Vec moulin_core.field.Fp) (kinds : alloc.vec.Vec Std.Usize)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sums1, short1, long1, kinds1) =>
      maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop0.body self
      q i i1 i2 a a1 a2 i3 i4 i5 i6 i7 v outputs q1 i8 i9 i10 a3 a4 a5 i11 i12
      i13 i14 i15 lines scale iter1 sums1 short1 long1 kinds1)
    (iter, sums, short, long, kinds)

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::transpose]: loop body 2:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop1.body
  (sums : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) sums
        i
    let f ← moulin_core.field.Fp.reduce i1
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::transpose]: loop 2:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop1
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) =>
      maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop1.body sums
      iter1 out1)
    (iter, out)

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::transpose]: loop body 3:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop2.body
  (outputs : Slice moulin_core.field.Fp) (lines : Std.Usize)
  (own : Array moulin_core.field.Fp 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← l / lines
    let f ← Array.index_usize own i
    let f1 ← Slice.index_usize outputs l
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1))

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::transpose]: loop 3:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop2
  (iter : core.ops.range.Range Std.Usize)
  (outputs : Slice moulin_core.field.Fp) (lines : Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp)
  (own : Array moulin_core.field.Fp 2#usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) =>
      maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop2.body
      outputs lines own iter1 out1)
    (iter, out)

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::transpose]:
    Source: 'moulin/block/src/maps.rs' -/
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose
  (self : maps.Lines) (outputs : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let lines ← moulin_lines.layout.Profile.lines self.profile
  let f ← moulin_core.field.Fp.reduce moulin_lines.profile.DIVISOR
  let scale ← moulin_core.field.Fp.inv f
  let i ← moulin_lines.layout.Profile.points self.profile
  let sums ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let short ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO self.profile.prime
  let long ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO self.profile.prime
  let kinds ←
    alloc.vec.from_elem core.clone.CloneUsize 0#usize self.profile.prime
  let i1 ← self.profile.directions * self.profile.prime
  let sums1 ←
    maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop0 self
      { start := 0#usize, «end» := i1 } self.profile.prime self.profile.levels
      self.profile.directions self.profile.mixed self.profile.counts
      self.profile.weights self.profile.lengths self.profile.own_short
      self.profile.own_long self.profile.attempts self.profile.variance
      self.profile.noise self.public outputs self.profile.prime
      self.profile.levels self.profile.directions self.profile.mixed
      self.profile.counts self.profile.weights self.profile.lengths
      self.profile.own_short self.profile.own_long self.profile.attempts
      self.profile.variance self.profile.noise lines scale sums short long
      kinds
  let i2 ← moulin_lines.layout.Profile.outer self.profile
  let out := alloc.vec.Vec.with_capacity moulin_core.field.Fp i2
  let i3 := alloc.vec.Vec.len sums1
  let out1 ←
    maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop1
      { start := 0#usize, «end» := i3 } sums1 out
  let f1 ← moulin_core.field.Fp.reduce self.profile.own_short
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul scale f1
  let f3 ← moulin_core.field.Fp.reduce self.profile.own_long
  let i4 ← 2#usize * lines
  maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop2
    { start := 0#usize, «end» := i4 } outputs lines out1
    (Array.make 2#usize [ f2, f3 ])

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}::apply]:
    Source: 'moulin/block/src/maps.rs' -/
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.apply
  (self : maps.Lines) (signs : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let s := alloc.vec.Vec.deref self.public
  let (short, long) ← moulin_lines.sums.factors self.profile s signs
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) long
  let s1 := alloc.vec.Vec.deref v
  moulin_core.secret.SecretVec.extend_from_slice
    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes short s1

/-- Trait implementation: [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Lines}]
    Source: 'moulin/block/src/maps.rs' -/
@[reducible]
def _root_.moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear :
  moulin_mpc.program.outside.Linear maps.Lines := {
  apply := maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.apply
  transpose := maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.transpose
  reads := maps.Lines.Insts.Moulin_mpcProgramOutsideLinear.reads
}

/-- [moulin_block::maps::FIRST_STREAM]
    Source: 'moulin/block/src/maps.rs' -/
@[global_simps, irreducible] def _root_.moulin_block.maps.FIRST_STREAM : Std.Usize := 64#usize

/-- [moulin_block::maps::{moulin_block::maps::Lines}::new]: loop body 0:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_block.maps.Lines.new_loop.body
  (toss : moulin_mpc.toss.Coin) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («public» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «public»)
  | some a =>
    let i ← maps.FIRST_STREAM + a
    let s ← moulin_mpc.toss.Coin.stream toss i 0#usize
    let i1 ← size * a
    let i2 ← a + 1#usize
    let i3 ← size * i2
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) «public» { start := i1, «end» := i3 }
    let (_, s2) ← moulin_core.hash.Stream.fill s s1
    let public1 := index_mut_back s2
    ok (cont (iter1, public1))

/-- [moulin_block::maps::{moulin_block::maps::Lines}::new]: loop 0:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_block.maps.Lines.new_loop
  (iter : core.ops.range.Range Std.Usize) (toss : moulin_mpc.toss.Coin)
  (size : Std.Usize) («public» : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, public1) => maps.Lines.new_loop.body toss size iter1 public1)
    (iter, «public»)

/-- [moulin_block::maps::{moulin_block::maps::Lines}::new]:
    Source: 'moulin/block/src/maps.rs' -/
def _root_.moulin_block.maps.Lines.new
  (profile : moulin_lines.profile.Profile) (toss : moulin_mpc.toss.Coin) :
  Result maps.Lines
  := do
  let size ← moulin_lines.signs.Profile.direction_bytes profile
  let i ← moulin_lines.signs.Profile.public_bytes profile
  let «public» ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let public1 ←
    maps.Lines.new_loop { start := 0#usize, «end» := profile.directions } toss
      size «public»
  ok { profile, «public» := public1 }

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Mixer}::reads]:
    Source: 'moulin/block/src/maps.rs' -/
def _root_.moulin_block.maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear.reads
  (self : maps.Mixer) (i : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  ok none

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Mixer}::transpose]: loop body 0:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop_body]
def _root_.moulin_block.maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop.body
  (mixed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some l =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) all l
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) all l
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mixed
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v l
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) all l
    let all1 := index_mut_back f4
    ok (cont (iter1, all1))

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Mixer}::transpose]: loop 0:
    Source: 'moulin/block/src/maps.rs' -/
@[rust_loop]
def _root_.moulin_block.maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec moulin_core.field.Fp)
  (mixed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, all1) =>
      maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop.body mixed
      iter1 all1)
    (iter, all)

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Mixer}::transpose]:
    Source: 'moulin/block/src/maps.rs' -/
def _root_.moulin_block.maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear.transpose
  (self : maps.Mixer) (outputs : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let all ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO self.lines
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) all { «end» := self.coordinates }
  let s1 ←
    core.slice.Slice.copy_from_slice moulin_core.field.Fp.Insts.CoreMarkerCopy
      s outputs
  let all1 := index_mut_back s1
  let s2 := alloc.vec.Vec.deref all1
  let mixed ← moulin_lines.paley.Paley.apply self.paley s2
  maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear.transpose_loop
    { start := 0#usize, «end» := self.lines } all1 mixed

/-- [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Mixer}::apply]:
    Source: 'moulin/block/src/maps.rs' -/
def _root_.moulin_block.maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear.apply
  (self : maps.Mixer) (entries : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let s ← moulin_lines.paley.Paley.apply self.paley entries
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) v { «end» := self.coordinates }
  let v1 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s1
  moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1

/-- Trait implementation: [moulin_block::maps::{impl moulin_mpc::program::outside::Linear for moulin_block::maps::Mixer}]
    Source: 'moulin/block/src/maps.rs' -/
@[reducible]
def _root_.moulin_block.maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear :
  moulin_mpc.program.outside.Linear maps.Mixer := {
  apply := maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear.apply
  transpose := maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear.transpose
  reads := maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear.reads
}

/-- [moulin_block::maps::{moulin_block::maps::Mixer}::new]:
    Source: 'moulin/block/src/maps.rs' -/
def _root_.moulin_block.maps.Mixer.new
  (profile : moulin_lines.profile.Profile) : Result maps.Mixer := do
  let i ← moulin_lines.layout.Profile.lines profile
  let p ← moulin_lines.paley.Paley.new i
  let i1 ← moulin_lines.layout.Profile.lines profile
  let i2 ← moulin_lines.layout.Profile.coordinates profile
  ok { paley := p, lines := i1, coordinates := i2 }

end moulin_block
