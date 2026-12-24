-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.K
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::link::powers::LANES]
    Source: 'seed-engine/src/link/powers.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.link.powers.LANES : Std.Usize := 64#usize

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::new]: loop body 2:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.Tables.new_loop0_loop0_loop0.body
  (power : k.K) («at» : Std.Usize) (half : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (entries : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some x =>
    let i ← «at» + x
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) entries i
    let k2 ← k.K.times k1 power
    let i1 ← «at» + half
    let i2 ← i1 + x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K)
        entries i2
    let entries1 := index_mut_back k2
    ok (cont (iter1, entries1))

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::new]: loop 2:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.Tables.new_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (entries : alloc.vec.Vec k.K)
  (power : k.K) («at» : Std.Usize) (half : Std.Usize) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, entries1) => link.powers.Tables.new_loop0_loop0_loop0.body
      power «at» half iter1 entries1)
    (iter, entries)

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::new]: loop body 1:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.Tables.new_loop0_loop0.body
  (windows : Std.Usize) (width : Std.Usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (entries : alloc.vec.Vec k.K)
  (power : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    k.K) (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some bit =>
    let i ← t * windows
    let i1 ← bit / width
    let i2 ← i + i1
    let «at» ← i2 <<< width
    let i3 ← bit % width
    let half ← 1#usize <<< i3
    let entries1 ←
      link.powers.Tables.new_loop0_loop0_loop0
        { start := 0#usize, «end» := half } entries power «at» half
    let power1 ← k.K.square power
    ok (cont (iter1, entries1, power1))

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::new]: loop 1:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.Tables.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (windows : Std.Usize)
  (width : Std.Usize) (entries : alloc.vec.Vec k.K) (t : Std.Usize)
  (power : k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, entries1, power1) => link.powers.Tables.new_loop0_loop0.body
      windows width t iter1 entries1 power1)
    (iter, entries, power)

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::new]: loop body 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.Tables.new_loop0.body
  (bases : Slice k.K) (bits : Std.Usize) (windows : Std.Usize)
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some t =>
    let power ← Slice.index_usize bases t
    let entries1 ←
      link.powers.Tables.new_loop0_loop0 { start := 0#usize, «end» := bits }
        windows width entries t power
    ok (cont (iter1, entries1))

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::new]: loop 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.Tables.new_loop0
  (iter : core.ops.range.Range Std.Usize) (bases : Slice k.K)
  (bits : Std.Usize) (windows : Std.Usize) (width : Std.Usize)
  (entries : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, entries1) => link.powers.Tables.new_loop0.body bases bits
      windows width iter1 entries1)
    (iter, entries)

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::new]:
    Source: 'seed-engine/src/link/powers.rs' -/
def _root_.seed_engine.link.powers.Tables.new
  (bases : Slice k.K) (bits : Std.Usize) (numbers : Std.Usize) :
  Result link.powers.Tables
  := do
  let many ← if bits = 23#usize
             then ok 8192#usize
             else ok 1024#usize
  let count := Slice.len bases
  let i ← core.num.Usize.div_ceil bits 12#usize
  let i1 ← if numbers < many
           then ok 1#usize
           else ok 0#usize
  let windows ← i + i1
  let width ← core.num.Usize.div_ceil bits windows
  let i2 ← count * windows
  let i3 ← i2 <<< width
  let entries ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ONE i3
  let entries1 ←
    link.powers.Tables.new_loop0 { start := 0#usize, «end» := count } bases
      bits windows width entries
  ok { width, windows, entries := entries1 }

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::apply]: loop body 2:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.Tables.apply_loop0_loop0_loop0.body
  (i : Std.Usize) (mask : Std.Usize) (w : Std.Usize) (table : Slice k.K)
  (rest : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (row : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 64#usize))
    (Array k.K 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some a =>
    let i1 ← Slice.index_usize rest a
    let i2 ← w * i
    let i3 ← i1 >>> i2
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← lift (i4 &&& mask)
    let k1 ← Slice.index_usize table i5
    let a1 ← Array.update row a k1
    ok (cont (iter1, a1))

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::apply]: loop 2:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.Tables.apply_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (mask : Std.Usize)
  (row : Array k.K 64#usize) (w : Std.Usize) (table : Slice k.K)
  (rest : Slice Std.U32) :
  Result (Array k.K 64#usize)
  := do
  loop
    (fun (iter1, row1) => link.powers.Tables.apply_loop0_loop0_loop0.body i
      mask w table rest iter1 row1)
    (iter, row)

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::apply]: loop body 1:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.Tables.apply_loop0_loop0.body
  (i : Std.Usize) (t : Std.Usize) (exponents : Slice Std.U32)
  (mask : Std.Usize) (w : Std.Usize) (table : Slice k.K)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (Array k.K 64#usize))
  (row : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array k.K
    64#usize)) × (Array k.K 64#usize)) ((Slice (Array k.K 64#usize)) × (Array
    k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, row))
  | some word =>
    let i1 ← link.powers.LANES * word
    let rest ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) exponents
        { start := i1 }
    let i2 := Slice.len rest
    let here ←
      if i2 < link.powers.LANES
      then ok (Slice.len rest)
      else ok link.powers.LANES
    let row1 ←
      link.powers.Tables.apply_loop0_loop0_loop0
        { start := 0#usize, «end» := here } i mask row w table rest
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)) row1
        { start := here }
    let s1 ← core.slice.Slice.fill k.K.Insts.CoreCloneClone s k.K.ONE
    let i3 ← t + w
    if i3 = 0#usize
    then
      let row2 := index_mut_back s1
      let s2 ← Slice.update out word row2
      ok (cont (iter1, s2, row2))
    else
      let (a, index_mut_back1) ← Slice.index_mut_usize out word
      let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let row2 := index_mut_back s1
      let s3 ← lift (Array.to_slice row2)
      let s4 ← k.times_each s2 s3
      let a1 := to_slice_mut_back s4
      let s5 := index_mut_back1 a1
      ok (cont (iter1, s5, row2))

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::apply]: loop 1:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.Tables.apply_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (t : Std.Usize)
  (exponents : Slice Std.U32) (out : Slice (Array k.K 64#usize))
  (mask : Std.Usize) (row : Array k.K 64#usize) (w : Std.Usize)
  (table : Slice k.K) :
  Result ((Slice (Array k.K 64#usize)) × (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, out1, row1) => link.powers.Tables.apply_loop0_loop0.body i t
      exponents mask w table iter1 out1 row1)
    (iter, out, row)

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::apply]: loop body 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.Tables.apply_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec k.K) (t : Std.Usize)
  (exponents : Slice Std.U32) (mask : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (Array k.K 64#usize))
  (row : Array k.K 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array k.K
    64#usize)) × (Array k.K 64#usize)) (Slice (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i2 ← t * i1
    let i3 ← i2 + w
    let i4 ← i3 <<< i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice k.K)
        v { start := i4 }
    let i5 ← mask + 1#usize
    let table ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice k.K) s { «end» := i5 }
    let i6 := Slice.len out
    let (out1, row1) ←
      link.powers.Tables.apply_loop0_loop0 { start := 0#usize, «end» := i6 } i
        t exponents out mask row w table
    ok (cont (iter1, out1, row1))

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::apply]: loop 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.Tables.apply_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec k.K) (t : Std.Usize) (exponents : Slice Std.U32)
  (out : Slice (Array k.K 64#usize)) (mask : Std.Usize)
  (row : Array k.K 64#usize) :
  Result (Slice (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, out1, row1) => link.powers.Tables.apply_loop0.body i i1 v t
      exponents mask iter1 out1 row1)
    (iter, out, row)

/-- [seed_engine::link::powers::{seed_engine::link::powers::Tables}::apply]:
    Source: 'seed-engine/src/link/powers.rs' -/
def _root_.seed_engine.link.powers.Tables.apply
  (self : link.powers.Tables) (t : Std.Usize) (exponents : Slice Std.U32)
  (out : Slice (Array k.K 64#usize)) :
  Result (Slice (Array k.K 64#usize))
  := do
  let i ← 1#usize <<< self.width
  let mask ← i - 1#usize
  let row := Array.repeat 64#usize k.K.ONE
  link.powers.Tables.apply_loop0 { start := 0#usize, «end» := self.windows }
    self.width self.windows self.entries t exponents out mask row

/-- [seed_engine::link::powers::place]: loop body 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.place_loop.body
  (list : Slice Std.U32) (w : Std.U32) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len list
  if «at» < i
  then
    let i1 ← Slice.index_usize list «at»
    if i1 != w
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done «at»)
  else ok (done «at»)

/-- [seed_engine::link::powers::place]: loop 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.place_loop
  (list : Slice Std.U32) (w : Std.U32) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => link.powers.place_loop.body list w at1)
    «at»

/-- [seed_engine::link::powers::place]:
    Source: 'seed-engine/src/link/powers.rs' -/
@[reducible]
def _root_.seed_engine.link.powers.place
  (list : Slice Std.U32) (w : Std.U32) : Result Std.Usize := do
  link.powers.place_loop list w 0#usize

/-- [seed_engine::link::powers::part]: loop body 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.part_loop.body
  (w : Std.U32) (iter : core.ops.range.Range Std.I32) (low : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done low)
  | some k1 =>
    let i ← 1#u32 <<< k1
    let i1 ← i - 1#u32
    let v ← lift (w &&& i1)
    let b ← core.num.U32.is_multiple_of w 2#u32
    if b
    then ok (cont (iter1, low))
    else
      let i2 ← w >>> k1
      if i2 = v
      then
        let i3 ← core.num.U32.count_ones v
        if i3 > 1#u32
        then ok (cont (iter1, v))
        else ok (cont (iter1, low))
      else ok (cont (iter1, low))

/-- [seed_engine::link::powers::part]: loop 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.part_loop
  (iter : core.ops.range.Range Std.I32) (w : Std.U32) (low : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, low1) => link.powers.part_loop.body w iter1 low1)
    (iter, low)

/-- [seed_engine::link::powers::part]:
    Source: 'seed-engine/src/link/powers.rs' -/
def _root_.seed_engine.link.powers.part (w : Std.U32) : Result Std.U32 := do
  let b ← core.num.U32.is_multiple_of w 2#u32
  let low ←
    if b
    then w / 2#u32
    else
      do
      let i ← lift (core.num.U32.leading_zeros w)
      let i1 ← 31#u32 - i
      let i2 ← 1#u32 <<< i1
      w - i2
  link.powers.part_loop { start := 2#i32, «end» := 12#i32 } w low

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::reach]:
    Source: 'seed-engine/src/link/powers.rs' -/
def _root_.seed_engine.link.powers.Chain.reach
  (self : link.powers.Chain) (w : Std.U32) :
  Result (Std.Usize × link.powers.Chain)
  := do
  let s := alloc.vec.Vec.deref self.exponents
  let found ← link.powers.place s w
  let i := alloc.vec.Vec.len self.exponents
  if found < i
  then ok (found, self)
  else
    let low ← link.powers.part w
    let (a, self1) ← link.powers.Chain.reach self low
    let i1 ← w - low
    let (b, self2) ← link.powers.Chain.reach self1 i1
    let v ← alloc.vec.Vec.push self2.steps (a, b)
    let v1 ← alloc.vec.Vec.push self2.exponents w
    let i2 := alloc.vec.Vec.len v1
    let found1 ← i2 - 1#usize
    ok (found1, { self2 with steps := v, exponents := v1 })
partial_fixpoint

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::new]: loop body 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.Chain.new_loop.body
  (weights : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (ret : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (Option Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Option
    Std.Usize))) ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (Option Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, ret, v1))
  | some i =>
    let i1 ← Slice.index_usize weights i
    let (c, row) ←
      if i1 = 0#u32
      then
        ok (({ steps := v, exponents := ret, rows := v1 } : link.powers.Chain),
          none)
      else
        do
        let i2 ← Slice.index_usize weights i
        let (i3, c1) ←
          link.powers.Chain.reach { steps := v, exponents := ret, rows := v1 }
            i2
        ok (c1, some i3)
    let v2 ← alloc.vec.Vec.push c.rows row
    ok (cont (iter1, c.steps, c.exponents, v2))

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::new]: loop 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.Chain.new_loop
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U32)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (ret : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (Option Std.Usize)) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec (Option Std.Usize)))
  := do
  loop
    (fun (iter1, v2, ret1, v3) => link.powers.Chain.new_loop.body weights iter1
      v2 ret1 v3)
    (iter, v, ret, v1)

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::new]:
    Source: 'seed-engine/src/link/powers.rs' -/
def _root_.seed_engine.link.powers.Chain.new
  (weights : Slice Std.U32) : Result link.powers.Chain := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 1#u32 ] : Array Std.U32
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len weights
  let v := alloc.vec.Vec.with_capacity (Option Std.Usize) i
  let i1 := Slice.len weights
  let (v1, v2, v3) ←
    link.powers.Chain.new_loop { start := 0#usize, «end» := i1 } weights
      (alloc.vec.Vec.new (Std.Usize × Std.Usize)) ret v
  ok { steps := v1, exponents := v2, rows := v3 }

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::room]:
    Source: 'seed-engine/src/link/powers.rs' -/
def _root_.seed_engine.link.powers.Chain.room
  (self : link.powers.Chain) :
  Result (alloc.vec.Vec (Array k.K 64#usize))
  := do
  let a := Array.repeat 64#usize k.K.ZERO
  let i := alloc.vec.Vec.len self.exponents
  alloc.vec.from_elem (core.clone.CloneArray 64#usize k.K.Insts.CoreCloneClone)
    a i

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::run]: loop body 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.Chain.run_loop0.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array k.K
    64#usize))) (Slice (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i
    let i1 ← i + 1#usize
    let ((before, after), split_at_mut_back) ←
      core.slice.Slice.split_at_mut rows i1
    if a = b
    then
      let (a1, index_mut_back) ← Slice.index_mut_usize after 0#usize
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
      let a2 ← Slice.index_usize before a
      let s1 ← lift (Array.to_slice a2)
      let s2 ← k.square_into s s1
      let a3 := to_slice_mut_back s2
      let s3 := index_mut_back a3
      let s4 := split_at_mut_back (before, s3)
      ok (cont (iter1, s4))
    else
      let (a1, index_mut_back) ← Slice.index_mut_usize after 0#usize
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
      let a2 ← Slice.index_usize before a
      let s1 ← lift (Array.to_slice a2)
      let a3 ← Slice.index_usize before b
      let s2 ← lift (Array.to_slice a3)
      let s3 ← k.times_into s s1 s2
      let a4 := to_slice_mut_back s3
      let s4 := index_mut_back a4
      let s5 := split_at_mut_back (before, s4)
      ok (cont (iter1, s5))

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::run]: loop 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.Chain.run_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (rows : Slice (Array k.K 64#usize)) :
  Result (Slice (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, rows1) => link.powers.Chain.run_loop0.body v iter1 rows1)
    (iter, rows)

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::run]: loop body 2:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.Chain.run_loop1_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array k.K
    64#usize))) (Slice (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some l =>
    let a ← Slice.index_usize rows i
    let _ ← Array.index_usize a l
    let a1 ← Slice.index_usize rows i
    let k1 ← Array.index_usize a1 l
    let i1 ← Array.index_usize k1 0#usize
    let i2 ← lift (i1 ^^^ 1#u64)
    let (a2, index_mut_back) ← Slice.index_mut_usize rows i
    let (k2, index_mut_back1) ← Array.index_mut_usize a2 l
    let a3 ← Array.update k2 0#usize i2
    let a4 := index_mut_back1 a3
    let s := index_mut_back a4
    ok (cont (iter1, s))

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::run]: loop 2:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.Chain.run_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (Array k.K 64#usize))
  (i : Std.Usize) :
  Result (Slice (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, rows1) => link.powers.Chain.run_loop1_loop0.body i iter1
      rows1)
    (iter, rows)

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::run]: loop body 1:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.Chain.run_loop1.body
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (Array k.K 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array k.K
    64#usize))) (Slice (Array k.K 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let rows1 ←
      link.powers.Chain.run_loop1_loop0
        { start := 0#usize, «end» := link.powers.LANES } rows i
    ok (cont (iter1, rows1))

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::run]: loop 1:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.Chain.run_loop1
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (Array k.K 64#usize)) :
  Result (Slice (Array k.K 64#usize))
  := do
  loop
    (fun (iter1, rows1) => link.powers.Chain.run_loop1.body iter1 rows1)
    (iter, rows)

/-- [seed_engine::link::powers::{seed_engine::link::powers::Chain}::run]:
    Source: 'seed-engine/src/link/powers.rs' -/
def _root_.seed_engine.link.powers.Chain.run
  (self : link.powers.Chain) (rows : Slice (Array k.K 64#usize)) :
  Result (Slice (Array k.K 64#usize))
  := do
  let i := alloc.vec.Vec.len self.steps
  let rows1 ←
    link.powers.Chain.run_loop0 { start := 0#usize, «end» := i } self.steps
      rows
  let i1 := Slice.len rows1
  link.powers.Chain.run_loop1 { start := 0#usize, «end» := i1 } rows1

/-- [seed_engine::link::powers::eq]: loop body 1:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.eq_loop0_loop0.body
  (u : Slice k.K) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) out x
    let k2 ← Slice.index_usize u i
    let high ← k.K.times k1 k2
    let i1 ← 1#usize <<< i
    let i2 ← x + i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) out
        i2
    let out1 := index_mut_back high
    let k3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) out1 x
    let k4 ← k.K.plus k3 high
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) out1
        x
    let out2 := index_mut_back1 k4
    ok (cont (iter1, out2))

/-- [seed_engine::link::powers::eq]: loop 1:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.eq_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Slice k.K)
  (out : alloc.vec.Vec k.K) (i : Std.Usize) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => link.powers.eq_loop0_loop0.body u i iter1 out1)
    (iter, out)

/-- [seed_engine::link::powers::eq]: loop body 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop_body]
def _root_.seed_engine.link.powers.eq_loop0.body
  (u : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 1#usize <<< i
    let out1 ←
      link.powers.eq_loop0_loop0 { start := 0#usize, «end» := i1 } u out i
    ok (cont (iter1, out1))

/-- [seed_engine::link::powers::eq]: loop 0:
    Source: 'seed-engine/src/link/powers.rs' -/
@[rust_loop]
def _root_.seed_engine.link.powers.eq_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Slice k.K)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => link.powers.eq_loop0.body u iter1 out1)
    (iter, out)

/-- [seed_engine::link::powers::eq]:
    Source: 'seed-engine/src/link/powers.rs' -/
def _root_.seed_engine.link.powers.eq (u : Slice k.K) : Result (alloc.vec.Vec k.K) := do
  let i := Slice.len u
  let i1 ← 1#usize <<< i
  let out ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ONE i1
  let i2 := Slice.len u
  link.powers.eq_loop0 { start := 0#usize, «end» := i2 } u out

end seed_engine
