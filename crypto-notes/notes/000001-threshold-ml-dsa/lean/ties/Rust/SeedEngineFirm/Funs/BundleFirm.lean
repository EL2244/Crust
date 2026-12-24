-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
import Rust.SeedEngineFirm.Funs.FirmPads
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::bundle::firm::zeros]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.zeros_loop0.body
  (terms1 : keys.Terms) («class» : firm.pads.Class) (j : Std.Usize)
  (but : Std.Usize) (e : small.Small) (b : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    if s != but
    then
      let b1 ←
        firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class»
          firm.pads.Class.Bits
      if b1
      then
        let i ← lift (UScalar.cast .U8 out)
        let i1 ← lift (UScalar.cast .U8 j)
        let i2 ← i1 + 1#u8
        let i3 ← keys.Terms.slot terms1 s
        let i4 ← lift (i2 ^^^ i3)
        let i5 ← small.Small.mul e i i4
        let out1 ← lift (UScalar.cast .U32 i5)
        ok (cont (iter1, out1))
      else
        if s != but
        then
          let i ← j + 1#usize
          let i1 ← i + s
          let i2 ← lift (UScalar.cast .U32 i1)
          let out1 ← bundle.Field.mul { short := b } out i2
          ok (cont (iter1, out1))
        else ok (cont (iter1, out))
    else
      if s != but
      then
        let i ← j + 1#usize
        let i1 ← i + s
        let i2 ← lift (UScalar.cast .U32 i1)
        let out1 ← bundle.Field.mul { short := b } out i2
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [seed_engine::bundle::firm::zeros]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.zeros_loop0
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  («class» : firm.pads.Class) (j : Std.Usize) (but : Std.Usize)
  (e : small.Small) (b : Bool) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => bundle.firm.zeros_loop0.body terms1 «class» j but e b
      iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::firm::zeros]: loop body 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.zeros_loop1.body
  («class» : firm.pads.Class) (j : Std.Usize) (e : small.Small) (b : Bool)
  (list : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b1 ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class»
        firm.pads.Class.Bits
    if b1
    then
      let i1 ← lift (UScalar.cast .U8 out)
      let i2 ← lift (UScalar.cast .U8 j)
      let i3 ← i2 + 1#u8
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          list i
      let i5 ← lift (UScalar.cast .U8 i4)
      let i6 ← i5 + 1#u8
      let i7 ← lift (i3 ^^^ i6)
      let i8 ← small.Small.mul e i1 i7
      let out1 ← lift (UScalar.cast .U32 i8)
      ok (cont (iter1, out1))
    else
      let i1 ← lift (UScalar.cast .U32 j)
      let i2 ← i1 + 1#u32
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          list i
      let i4 ← lift (UScalar.cast .U32 i3)
      let i5 ← i4 + 1#u32
      let i6 ← bundle.Field.sub { short := b } i2 i5
      let out1 ← bundle.Field.mul { short := b } out i6
      ok (cont (iter1, out1))

/-- [seed_engine::bundle::firm::zeros]: loop 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.zeros_loop1
  (iter : core.ops.range.Range Std.Usize) («class» : firm.pads.Class)
  (j : Std.Usize) (e : small.Small) (b : Bool) (list : alloc.vec.Vec Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => bundle.firm.zeros_loop1.body «class» j e b list iter1
      out1)
    (iter, out)

/-- [seed_engine::bundle::firm::zeros]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.zeros
  (terms1 : keys.Terms) («class» : firm.pads.Class) (j : Std.Usize)
  (slots : (Std.Usize × Std.Usize)) (but : Std.Usize) (holders : Std.U32) :
  Result Std.U32
  := do
  let e ← keys.Terms.small terms1
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class»
      firm.pads.Class.Short
  let list ← program.members holders
  let (i, i1) := slots
  let i2 ← i + i1
  let out ←
    bundle.firm.zeros_loop0 { start := i, «end» := i2 } terms1 «class» j but e
      b 1#u32
  let i3 := alloc.vec.Vec.len list
  bundle.firm.zeros_loop1 { start := 0#usize, «end» := i3 } «class» j e b list
    out

/-- [seed_engine::bundle::firm::indicator]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.indicator_loop.body
  (terms1 : keys.Terms) («class» : firm.pads.Class) (s : Std.Usize)
  (e : small.Small) (b : Bool) (iter : core.ops.range.Range Std.Usize)
  (under : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done under)
  | some t =>
    if t != s
    then
      let b1 ←
        firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class»
          firm.pads.Class.Bits
      if b1
      then
        let i ← lift (UScalar.cast .U8 under)
        let i1 ← keys.Terms.slot terms1 s
        let i2 ← keys.Terms.slot terms1 t
        let i3 ← lift (i1 ^^^ i2)
        let i4 ← small.Small.mul e i i3
        let under1 ← lift (UScalar.cast .U32 i4)
        ok (cont (iter1, under1))
      else
        if t != s
        then
          let i ← lift (UScalar.cast .U32 t)
          let i1 ← lift (UScalar.cast .U32 s)
          let i2 ← bundle.Field.sub { short := b } i i1
          let under1 ← bundle.Field.mul { short := b } under i2
          ok (cont (iter1, under1))
        else ok (cont (iter1, under))
    else
      if t != s
      then
        let i ← lift (UScalar.cast .U32 t)
        let i1 ← lift (UScalar.cast .U32 s)
        let i2 ← bundle.Field.sub { short := b } i i1
        let under1 ← bundle.Field.mul { short := b } under i2
        ok (cont (iter1, under1))
      else ok (cont (iter1, under))

/-- [seed_engine::bundle::firm::indicator]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.indicator_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  («class» : firm.pads.Class) (s : Std.Usize) (e : small.Small) (b : Bool)
  (under : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, under1) => bundle.firm.indicator_loop.body terms1 «class» s e
      b iter1 under1)
    (iter, under)

/-- [seed_engine::bundle::firm::indicator]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.indicator
  (terms1 : keys.Terms) («class» : firm.pads.Class) (j : Std.Usize)
  (slots : (Std.Usize × Std.Usize)) (s : Std.Usize) :
  Result Std.U32
  := do
  let e ← keys.Terms.small terms1
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class»
      firm.pads.Class.Short
  let (i, i1) := slots
  let i2 ← i + i1
  let under ←
    bundle.firm.indicator_loop { start := i, «end» := i2 } terms1 «class» s e b
      1#u32
  let «over» ← bundle.firm.zeros terms1 «class» j slots s 0#u32
  let b1 ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class» firm.pads.Class.Bits
  if b1
  then
    let i3 ← lift (UScalar.cast .U8 «over»)
    let i4 ← lift (UScalar.cast .U8 under)
    let i5 ← small.Small.inverse e i4
    let i6 ← small.Small.mul e i3 i5
    ok (UScalar.cast .U32 i6)
  else
    let i3 ← bundle.Field.inverse { short := b } under
    bundle.Field.mul { short := b } «over» i3

/-- [seed_engine::bundle::firm::weight]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.weight
  (terms1 : keys.Terms) («class» : firm.pads.Class) (panel : Std.U32)
  (j : Std.Usize) (s : Std.Usize) :
  Result Std.U32
  := do
  match «class» with
  | firm.pads.Class.Bits =>
    let s1 ← keys.Terms.small terms1
    let i ← keys.Terms.slot terms1 s
    let i1 ← small.Small.lagrange_at s1 panel j i
    ok (UScalar.cast .U32 i1)
  | firm.pads.Class.Long => fq.lagrange_at panel j s
  | firm.pads.Class.Short => fp.lagrange_at panel j s
  | firm.pads.Class.Wide => ok 0#u32
  | firm.pads.Class.Large => ok 0#u32

/-- [seed_engine::bundle::firm::add_scaled]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.add_scaled
  (terms1 : keys.Terms) («class» : firm.pads.Class) (sum : store.Data)
  (x : store.Data) (a : Std.U32) :
  Result store.Data
  := do
  match sum with
  | store.Data.None => ok store.Data.None
  | store.Data.Words sum1 =>
    let e ← keys.Terms.small terms1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum1)
    let s1 ← store.Data.words x
    let s2 ← store.Data.words x
    let i := Slice.len s2
    let i1 ← i / e.m
    let i2 ← lift (UScalar.cast .U8 a)
    let s3 ← small.Small.add_scaled e s s1 i1 i2
    let sum2 := deref_mut_back s3
    ok (store.Data.Words sum2)
  | store.Data.Residues sum1 =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class»
        firm.pads.Class.Short
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum1)
    let s1 ← store.Data.residues x
    let s2 ← bundle.Field.add_scaled { short := b } s s1 a
    let sum2 := deref_mut_back s2
    ok (store.Data.Residues sum2)
  | store.Data.K _ => ok sum
  | store.Data.F _ => ok sum
  | store.Data.Wide _ => ok sum
  | store.Data.L _ => ok sum
  | store.Data.Six _ => ok sum
  | store.Data.P _ => ok sum
  | store.Data.Large _ => ok sum

/-- [seed_engine::bundle::firm::nought]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.nought
  (terms1 : keys.Terms) (load : program.firm.Load) : Result store.Data := do
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq load.ask.class
      firm.pads.Class.Bits
  if b
  then
    let s ← keys.Terms.small terms1
    let i ← core.num.Usize.div_ceil load.ask.count 64#usize
    let i1 ← s.m * i
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
    ok (store.Data.Words v)
  else
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 load.ask.count
    ok (store.Data.Residues v)

/-- [seed_engine::bundle::firm::lay]: loop body 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.lay_loop0_loop0.body
  (i : Std.Usize) (x : Slice Std.U64) (each : Std.Usize) (w : Std.Usize)
  (b : Std.Usize) (first : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some c =>
    let i1 ← b * i
    let i2 ← i1 + c
    let i3 ← i2 * w
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) blocks
        { start := i3 }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s { «end» := w }
    let i4 ← c * each
    let i5 ← c + 1#usize
    let i6 ← i5 * each
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i4, «end» := i6 }
    let s3 ← wire.copy_bits s1 first s2 «from» len
    let s4 := index_mut_back1 s3
    let blocks1 := index_mut_back s4
    ok (cont (iter1, blocks1))

/-- [seed_engine::bundle::firm::lay]: loop 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.lay_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (blocks : Slice Std.U64) (x : Slice Std.U64) (each : Std.Usize)
  (w : Std.Usize) (b : Std.Usize) (first : Std.Usize) («from» : Std.Usize)
  (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, blocks1) => bundle.firm.lay_loop0_loop0.body i x each w b
      first «from» len iter1 blocks1)
    (iter, blocks)

/-- [seed_engine::bundle::firm::lay]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.lay_loop0.body
  (e : small.Small) (x : Slice Std.U64)
  (parts : alloc.vec.Vec (Array Std.Usize 4#usize)) (each : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some k1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) parts k1
    let b ← Array.index_usize a 0#usize
    let first ← Array.index_usize a 1#usize
    let «from» ← Array.index_usize a 2#usize
    let len ← Array.index_usize a 3#usize
    let blocks1 ←
      bundle.firm.lay_loop0_loop0 { start := 0#usize, «end» := e.m } 
        e.m blocks x each w b first «from» len
    ok (cont (iter1, blocks1))

/-- [seed_engine::bundle::firm::lay]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.lay_loop0
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (blocks : Slice Std.U64) (x : Slice Std.U64)
  (parts : alloc.vec.Vec (Array Std.Usize 4#usize)) (each : Std.Usize)
  (w : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, blocks1) => bundle.firm.lay_loop0.body e x parts each w iter1
      blocks1)
    (iter, blocks)

/-- [seed_engine::bundle::firm::lay]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.lay
  (e : small.Small) (blocks : Slice Std.U64) (x : Slice Std.U64)
  (p : (Std.Usize × Std.Usize)) (points : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let («at», count) := p
  let parts ← bundle.runs «at» count points
  let each ← core.num.Usize.div_ceil count 64#usize
  let w ← core.num.Usize.div_ceil points 64#usize
  let i := alloc.vec.Vec.len parts
  bundle.firm.lay_loop0 { start := 0#usize, «end» := i } e blocks x parts each
    w

/-- [seed_engine::bundle::firm::gather]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.gather_loop.body
  (i : Std.Usize) (i1 : Std.U8) (blocks : Slice Std.U64) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64)
  (factor : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.U8) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let i2 ← b * i
    let i3 ← i2 * w
    let i4 ← b + 1#usize
    let i5 ← i4 * i
    let i6 ← i5 * w
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) blocks { start := i3, «end» := i6 }
    let sum1 ← small.Small.add_scaled { m := i, low := i1 } sum s w factor
    let factor1 ← small.Small.double { m := i, low := i1 } factor
    ok (cont (iter1, sum1, factor1))

/-- [seed_engine::bundle::firm::gather]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.gather_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (sum : Slice Std.U64) (blocks : Slice Std.U64) (factor : Std.U8)
  (w : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1, factor1) => bundle.firm.gather_loop.body i i1 blocks w
      iter1 sum1 factor1)
    (iter, sum, factor)

/-- [seed_engine::bundle::firm::gather]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.gather
  (e : small.Small) (sum : Slice Std.U64) (blocks : Slice Std.U64)
  (factor : Std.U8) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  let i := Slice.len sum
  let w ← i / e.m
  let sum1 ←
    bundle.firm.gather_loop { start := 0#usize, «end» := e.m } e.m e.low sum
      blocks factor w
  let blocks1 ← core.slice.Slice.fill core.clone.CloneU64 blocks 0#u64
  ok (sum1, blocks1)

/-- [seed_engine::bundle::firm::add_residues]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.add_residues
  (field : bundle.Field) (sum : store.Data) (x : Slice Std.U32) (a : Std.U32) :
  Result store.Data
  := do
  match sum with
  | store.Data.None => ok store.Data.None
  | store.Data.Words _ => ok sum
  | store.Data.Residues sum1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum1)
    let s1 ← bundle.Field.add_scaled field s x a
    let sum2 := deref_mut_back s1
    ok (store.Data.Residues sum2)
  | store.Data.K _ => ok sum
  | store.Data.F _ => ok sum
  | store.Data.Wide _ => ok sum
  | store.Data.L _ => ok sum
  | store.Data.Six _ => ok sum
  | store.Data.P _ => ok sum
  | store.Data.Large _ => ok sum

/-- [seed_engine::bundle::firm::residue_part]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.residue_part
  (store1 : store.Store) (step : program.Step) : Result store.Data := do
  let b ←
    program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Short
  let out ← terms.points_of store1 step
  match step.mask with
  | none => ok out
  | some mask =>
    let d ← store.Store.point store1 mask
    let s ← store.Data.residues d
    let i ← bundle.Field.sub { short := b } 0#u32 1#u32
    bundle.firm.add_residues { short := b } out s i

/-- [seed_engine::bundle::firm::star]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.star
  (e : small.Small) (store1 : store.Store) (p : (program.Wire × program.Wire))
  (count : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (x, s) := p
  let s1 ← store.Store.star store1 p
  let b ← core.slice.Slice.is_empty s1
  if b
  then
    let d ← store.Store.point store1 x
    let s2 ← store.Data.wide d
    let d1 ← store.Store.point store1 s
    let s3 ← store.Data.wide d1
    lam.star e s2 s3 n
  else
    let i ← e.m * count
    let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s3 ← store.Store.star store1 p
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s2 s3
    ok (deref_mut_back s4)

/-- [seed_engine::bundle::firm::wide_form]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_form_loop0.body
  (e : small.Small) (store1 : store.Store)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d ← store.Store.point store1 w
    let x ← store.Data.wide d
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d1 ← store.Store.point store1 w1
    let y ← store.Data.wide d1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ← lam.add_product e s x y n
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::firm::wide_form]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_form_loop0
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (store1 : store.Store) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (n : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => bundle.firm.wide_form_loop0.body e store1 v n iter1
      out1)
    (iter, out)

/-- [seed_engine::bundle::firm::wide_form]: loop body 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_form_loop1.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::firm::wide_form]: loop 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_form_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (x : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => bundle.firm.wide_form_loop1.body x iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::firm::wide_form]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_form
  (e : small.Small) (store1 : store.Store) (form : program.Form)
  (count : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (e1, out) ←
    match form.star with
    | none =>
      do
      let i ← e.m * count
      let out1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
      ok (e, out1)
    | some wires =>
      do
      let out1 ← bundle.firm.star e store1 wires count n
      ok (e, out1)
  let i := alloc.vec.Vec.len form.products
  let out1 ←
    bundle.firm.wide_form_loop0 { start := 0#usize, «end» := i } e1 store1
      form.products n out
  match form.linear with
  | none => ok out1
  | some a =>
    let d ← store.Store.point store1 a
    let x ← store.Data.wide d
    let i1 := alloc.vec.Vec.len out1
    bundle.firm.wide_form_loop1 { start := 0#usize, «end» := i1 } out1 x

/-- [seed_engine::bundle::firm::wide_part]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_part
  (e : small.Small) (store1 : store.Store) (step : program.Step)
  (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  match step.form with
  | none =>
    let i ← e.m * step.count
    alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  | some form => bundle.firm.wide_form e store1 form step.count n

/-- [seed_engine::bundle::firm::part]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.part
  (plan : program.Plan) (store1 : store.Store) (step : program.Step) :
  Result store.Data
  := do
  match step.ring with
  | program.Ring.Bit =>
    let s ← keys.Terms.small plan.terms
    let v ← bundle.form s store1 step
    ok (store.Data.Words v)
  | program.Ring.Residue => bundle.firm.residue_part store1 step
  | program.Ring.K => bundle.firm.residue_part store1 step
  | program.Ring.F => bundle.firm.residue_part store1 step
  | program.Ring.Z n =>
    let s ← keys.Terms.small plan.terms
    let v ← bundle.firm.wide_part s store1 step n
    ok (store.Data.Wide v)
  | program.Ring.L _ => bundle.firm.residue_part store1 step
  | program.Ring.P => bundle.firm.residue_part store1 step
  | program.Ring.Six => bundle.firm.residue_part store1 step
  | program.Ring.Short => bundle.firm.residue_part store1 step
  | program.Ring.P26 => bundle.firm.residue_part store1 step
  | program.Ring.Large => bundle.firm.residue_part store1 step
  | program.Ring.Large6 => bundle.firm.residue_part store1 step

/-- [seed_engine::bundle::firm::plain_term]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.plain_term_loop.body
  (plan : program.Plan) (store1 : store.Store) (i : Std.Usize) (i1 : Std.U32)
  (v : alloc.vec.Vec program.Wire) (points : Std.Usize) (me : Std.Usize)
  (terms1 : keys.Terms) (i2 : Std.Usize) (i3 : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64)
  (blocks : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k1 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w
    let a ← bundle.firm.weight terms1 firm.pads.Class.Bits i1 me n.slot
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let d ← store.Store.point store1 w1
    let s1 ← store.Data.words d
    let s2 ← bundle.firm.lay { m := i2, low := i3 } s s1 (0#usize, i) points
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sum)
    let blocks1 := deref_mut_back s2
    let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut blocks1)
    let i4 ← lift (UScalar.cast .U8 a)
    let (s5, s6) ← bundle.firm.gather { m := i2, low := i3 } s3 s4 i4
    let blocks2 := deref_mut_back2 s6
    let sum1 := deref_mut_back1 s5
    ok (cont (iter1, sum1, blocks2))

/-- [seed_engine::bundle::firm::plain_term]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.plain_term_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (i : Std.Usize) (i1 : Std.U32)
  (v : alloc.vec.Vec program.Wire) (points : Std.Usize) (me : Std.Usize)
  (terms1 : keys.Terms) (i2 : Std.Usize) (i3 : Std.U8)
  (sum : alloc.vec.Vec Std.U64) (blocks : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1, blocks1) => bundle.firm.plain_term_loop.body plan store1
      i i1 v points me terms1 i2 i3 iter1 sum1 blocks1)
    (iter, sum, blocks)

/-- [seed_engine::bundle::firm::plain_term]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.plain_term
  (plan : program.Plan) (store1 : store.Store) (step : program.Step)
  (points : Std.Usize) (me : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let terms1 ← program.Plan.impl.terms plan
  let w ← core.num.Usize.div_ceil points 64#usize
  let e ← keys.Terms.small terms1
  let i ← e.m * w
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 ← e.m * w
  let i2 ← e.m * i1
  let blocks ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
  let d ← bundle.firm.part plan store1 step
  let s1 ← store.Data.words d
  let s2 ← bundle.firm.lay e s s1 (0#usize, step.count) points
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sum)
  let blocks1 := deref_mut_back s2
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut blocks1)
  let i3 ←
    bundle.firm.weight terms1 firm.pads.Class.Bits step.senders me step.slot
  let i4 ← lift (UScalar.cast .U8 i3)
  let (s5, s6) ← bundle.firm.gather e s3 s4 i4
  let i5 := alloc.vec.Vec.len step.parts
  let blocks2 := deref_mut_back2 s6
  let sum1 := deref_mut_back1 s5
  bundle.firm.plain_term_loop { start := 0#usize, «end» := i5 } plan store1
    step.count step.senders step.parts points me terms1 e.m e.low sum1 blocks2

/-- [seed_engine::bundle::firm::lay_slot]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.lay_slot_loop.body
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (s : Std.Usize)
  (points : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let (_, i1, _) ← Slice.index_usize steps i
    if i1 = s
    then
      let (i2, _, _) ← Slice.index_usize steps i
      let step ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) plan.steps i2
      let x ← bundle.firm.part plan store1 step
      let s1 ← keys.Terms.small plan.terms
      let s2 ← store.Data.words x
      let (_, _, i3) ← Slice.index_usize steps i
      let blocks1 ← bundle.firm.lay s1 blocks s2 (i3, step.count) points
      ok (cont (iter1, blocks1))
    else ok (cont (iter1, blocks))

/-- [seed_engine::bundle::firm::lay_slot]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.lay_slot_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (s : Std.Usize) (points : Std.Usize) (blocks : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, blocks1) => bundle.firm.lay_slot_loop.body plan store1 steps s
      points iter1 blocks1)
    (iter, blocks)

/-- [seed_engine::bundle::firm::lay_slot]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.lay_slot
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (p : (Std.Usize × Std.Usize)) (blocks : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let (s, points) := p
  let i := Slice.len steps
  bundle.firm.lay_slot_loop { start := 0#usize, «end» := i } plan store1 steps
    s points blocks

/-- [seed_engine::bundle::firm::bit_term]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.bit_term_loop.body
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (me : Std.Usize) (terms1 : keys.Terms)
  (i3 : Std.Usize) (i4 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U64) (blocks : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let factor ←
      bundle.firm.indicator terms1 firm.pads.Class.Bits me (i1, i2) s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
    let s2 ← bundle.firm.lay_slot plan store1 steps (s, i) s1
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sum)
    let blocks1 := deref_mut_back s2
    let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut blocks1)
    let i5 ← lift (UScalar.cast .U8 factor)
    let (s5, s6) ← bundle.firm.gather { m := i3, low := i4 } s3 s4 i5
    let blocks2 := deref_mut_back2 s6
    let sum1 := deref_mut_back1 s5
    ok (cont (iter1, sum1, blocks2))

/-- [seed_engine::bundle::firm::bit_term]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.bit_term_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (me : Std.Usize)
  (terms1 : keys.Terms) (i3 : Std.Usize) (i4 : Std.U8)
  (sum : alloc.vec.Vec Std.U64) (blocks : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1, blocks1) => bundle.firm.bit_term_loop.body plan store1
      steps i i1 i2 me terms1 i3 i4 iter1 sum1 blocks1)
    (iter, sum, blocks)

/-- [seed_engine::bundle::firm::bit_term]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.bit_term
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (ask : firm.words.Ask)
  (me : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let terms1 ← program.Plan.impl.terms plan
  let w ← core.num.Usize.div_ceil ask.count 64#usize
  let e ← keys.Terms.small terms1
  let i ← e.m * w
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 ← e.m * w
  let i2 ← e.m * i1
  let blocks ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let (i3, i4) := ask.slots
  let i5 ← i3 + i4
  bundle.firm.bit_term_loop { start := i3, «end» := i5 } plan store1 steps
    ask.count i3 i4 me terms1 e.m e.low sum blocks

/-- [seed_engine::bundle::firm::add_slot]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.add_slot_loop.body
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (s : Std.Usize)
  (field : bundle.Field) (factor : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (_, i1, _) ← Slice.index_usize steps i
    if i1 = s
    then
      let (i2, _, _) ← Slice.index_usize steps i
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) plan.steps i2
      let x ← bundle.firm.part plan store1 s1
      let (_, _, i3) ← Slice.index_usize steps i
      let (s2, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) sum
          { start := i3 }
      let s3 ← store.Data.residues x
      let s4 ← bundle.Field.add_scaled field s2 s3 factor
      let sum1 := index_mut_back s4
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [seed_engine::bundle::firm::add_slot]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.add_slot_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (s : Std.Usize) (field : bundle.Field) (factor : Std.U32)
  (sum : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => bundle.firm.add_slot_loop.body plan store1 steps s
      field factor iter1 sum1)
    (iter, sum)

/-- [seed_engine::bundle::firm::add_slot]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.add_slot
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (t : (Std.Usize × bundle.Field × Std.U32)) (sum : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (s, field, factor) := t
  let i := Slice.len steps
  bundle.firm.add_slot_loop { start := 0#usize, «end» := i } plan store1 steps
    s field factor sum

/-- [seed_engine::bundle::firm::residue_term]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.residue_term_loop.body
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (c : firm.pads.Class)
  (i : Std.Usize) (i1 : Std.Usize) (me : Std.Usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let t ← program.Plan.impl.terms plan
    let factor ← bundle.firm.indicator t c me (i, i1) s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let s2 ←
      bundle.firm.add_slot plan store1 steps (s, { short := b }, factor) s1
    let sum1 := deref_mut_back s2
    ok (cont (iter1, sum1))

/-- [seed_engine::bundle::firm::residue_term]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.residue_term_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (c : firm.pads.Class) (i : Std.Usize) (i1 : Std.Usize) (me : Std.Usize)
  (b : Bool) (sum : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, sum1) => bundle.firm.residue_term_loop.body plan store1 steps
      c i i1 me b iter1 sum1)
    (iter, sum)

/-- [seed_engine::bundle::firm::residue_term]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.residue_term
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (ask : firm.words.Ask)
  (me : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
      firm.pads.Class.Short
  let sum ← alloc.vec.from_elem core.clone.CloneU32 0#u32 ask.count
  let (i, i1) := ask.slots
  let i2 ← i + i1
  bundle.firm.residue_term_loop { start := i, «end» := i2 } plan store1 steps
    ask.class i i1 me b sum

/-- [seed_engine::bundle::firm::lay_wide]: loop body 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.lay_wide_loop0_loop0.body
  (i : Std.Usize) (x : Slice Std.U64) (count : Std.Usize) (points : Std.Usize)
  (d : Std.Usize) (first : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some c =>
    let i1 ← d * i
    let i2 ← i1 + c
    let i3 ← i2 * points
    let i4 ← i3 + first
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) blocks
        { start := i4 }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := len }
    let i5 ← c * count
    let i6 ← i5 + «from»
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i6 }
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s2
        { «end» := len }
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s3
    let s5 := index_mut_back1 s4
    let blocks1 := index_mut_back s5
    ok (cont (iter1, blocks1))

/-- [seed_engine::bundle::firm::lay_wide]: loop 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.lay_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (blocks : Slice Std.U64) (x : Slice Std.U64) (count : Std.Usize)
  (points : Std.Usize) (d : Std.Usize) (first : Std.Usize) («from» : Std.Usize)
  (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, blocks1) => bundle.firm.lay_wide_loop0_loop0.body i x count
      points d first «from» len iter1 blocks1)
    (iter, blocks)

/-- [seed_engine::bundle::firm::lay_wide]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.lay_wide_loop0.body
  (e : small.Small) (x : Slice Std.U64) (count : Std.Usize)
  (points : Std.Usize) (parts : alloc.vec.Vec (Array Std.Usize 4#usize))
  (iter : core.ops.range.Range Std.Usize) (blocks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some k1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) parts k1
    let d ← Array.index_usize a 0#usize
    let first ← Array.index_usize a 1#usize
    let «from» ← Array.index_usize a 2#usize
    let len ← Array.index_usize a 3#usize
    let blocks1 ←
      bundle.firm.lay_wide_loop0_loop0 { start := 0#usize, «end» := e.m } 
        e.m blocks x count points d first «from» len
    ok (cont (iter1, blocks1))

/-- [seed_engine::bundle::firm::lay_wide]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.lay_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (blocks : Slice Std.U64) (x : Slice Std.U64) (count : Std.Usize)
  (points : Std.Usize) (parts : alloc.vec.Vec (Array Std.Usize 4#usize)) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, blocks1) => bundle.firm.lay_wide_loop0.body e x count points
      parts iter1 blocks1)
    (iter, blocks)

/-- [seed_engine::bundle::firm::lay_wide]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.lay_wide
  (e : small.Small) (blocks : Slice Std.U64) (x : Slice Std.U64)
  (p : (Std.Usize × Std.Usize)) (points : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let («at», count) := p
  let parts ← bundle.runs «at» count points
  let i := alloc.vec.Vec.len parts
  bundle.firm.lay_wide_loop0 { start := 0#usize, «end» := i } e blocks x count
    points parts

/-- [seed_engine::bundle::firm::lay_wide_slot]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.lay_wide_slot_loop.body
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (s : Std.Usize)
  (points : Std.Usize) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let (_, i1, _) ← Slice.index_usize steps i
    if i1 = s
    then
      let e ← keys.Terms.small plan.terms
      let (i2, _, _) ← Slice.index_usize steps i
      let step ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) plan.steps i2
      let x ← bundle.firm.wide_part e store1 step n
      let s1 := alloc.vec.Vec.deref x
      let (_, _, i3) ← Slice.index_usize steps i
      let blocks1 ← bundle.firm.lay_wide e blocks s1 (i3, step.count) points
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes) x
      ok (cont (iter1, blocks1))
    else ok (cont (iter1, blocks))

/-- [seed_engine::bundle::firm::lay_wide_slot]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.lay_wide_slot_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (s : Std.Usize) (points : Std.Usize) (n : Std.Usize) (blocks : Slice Std.U64)
  :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, blocks1) => bundle.firm.lay_wide_slot_loop.body plan store1
      steps s points n iter1 blocks1)
    (iter, blocks)

/-- [seed_engine::bundle::firm::lay_wide_slot]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.lay_wide_slot
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (t : (Std.Usize × Std.Usize × Std.Usize)) (blocks : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let (s, points, n) := t
  let i := Slice.len steps
  bundle.firm.lay_wide_slot_loop { start := 0#usize, «end» := i } plan store1
    steps s points n blocks

/-- [seed_engine::bundle::firm::wide_zeros]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_zeros_loop0.body
  (terms1 : keys.Terms) (but : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some s =>
    if s != but
    then
      let i ← keys.Terms.slot terms1 s
      let at1 ← alloc.vec.Vec.push «at» i
      ok (cont (iter1, at1))
    else ok (cont (iter1, «at»))

/-- [seed_engine::bundle::firm::wide_zeros]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_zeros_loop0
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (but : Std.Usize) («at» : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, at1) => bundle.firm.wide_zeros_loop0.body terms1 but iter1
      at1)
    (iter, «at»)

/-- [seed_engine::bundle::firm::wide_zeros]: loop body 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_zeros_loop1.body
  (list : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («at» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list i
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← i2 + 1#u8
    let at1 ← alloc.vec.Vec.push «at» i3
    ok (cont (iter1, at1))

/-- [seed_engine::bundle::firm::wide_zeros]: loop 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_zeros_loop1
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec Std.Usize)
  («at» : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, at1) => bundle.firm.wide_zeros_loop1.body list iter1 at1)
    (iter, «at»)

/-- [seed_engine::bundle::firm::wide_zeros]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_zeros
  (terms1 : keys.Terms) (x : Std.U8) (slots : (Std.Usize × Std.Usize))
  (but : Std.Usize) (holders : Std.U32) :
  Result (Array Std.U64 8#usize)
  := do
  let list ← program.members holders
  let (i, i1) := slots
  let i2 ← i + i1
  let «at» ←
    bundle.firm.wide_zeros_loop0 { start := i, «end» := i2 } terms1 but
      (alloc.vec.Vec.new Std.U8)
  let i3 := alloc.vec.Vec.len list
  let at1 ←
    bundle.firm.wide_zeros_loop1 { start := 0#usize, «end» := i3 } list «at»
  let s ← keys.Terms.small terms1
  let s1 := alloc.vec.Vec.deref at1
  bundle.ring_zeros s x s1

/-- [seed_engine::bundle::firm::wide_indicator]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_indicator
  (terms1 : keys.Terms) (j : Std.Usize) (slots : (Std.Usize × Std.Usize))
  (s : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let e ← keys.Terms.small terms1
  let i ← keys.Terms.slot terms1 s
  let under ← bundle.firm.wide_zeros terms1 i slots s 0#u32
  let i1 ← lift (UScalar.cast .U8 j)
  let i2 ← i1 + 1#u8
  let a ← bundle.firm.wide_zeros terms1 i2 slots s 0#u32
  let a1 ← gr.inverse e under
  gr.mul e a a1

/-- [seed_engine::bundle::firm::in_slot]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.in_slot_loop.body
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, i1, _) ← Slice.index_usize steps i
    ok (cont (iter1, out || (i1 = s)))

/-- [seed_engine::bundle::firm::in_slot]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.in_slot_loop
  (iter : core.ops.range.Range Std.Usize)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (s : Std.Usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => bundle.firm.in_slot_loop.body steps s iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::firm::in_slot]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.in_slot
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (s : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len steps
  bundle.firm.in_slot_loop { start := 0#usize, «end» := i } steps s false

/-- [seed_engine::bundle::firm::wide_bundle]: loop body 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_bundle_loop0_loop0.body
  (points : Std.Usize) (n : Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (blocks : alloc.vec.Vec Std.U64)
  (factors : Array (Array Std.U64 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some d =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let i2 ← d * i
    let i3 ← i2 * points
    let i4 ← d + 1#usize
    let i5 ← i4 * i
    let i6 ← i5 * points
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        blocks { start := i3, «end» := i6 }
    let a ← Array.index_usize factors d
    let s2 ← gr.add_scaled { m := i, low := i1 } s s1 a n
    let sum1 := deref_mut_back s2
    ok (cont (iter1, sum1))

/-- [seed_engine::bundle::firm::wide_bundle]: loop 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_bundle_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Std.Usize) (n : Std.Usize)
  (i : Std.Usize) (i1 : Std.U8) (sum : alloc.vec.Vec Std.U64)
  (blocks : alloc.vec.Vec Std.U64)
  (factors : Array (Array Std.U64 8#usize) 8#usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => bundle.firm.wide_bundle_loop0_loop0.body points n i
      i1 blocks factors iter1 sum1)
    (iter, sum)

/-- [seed_engine::bundle::firm::wide_bundle]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_bundle_loop0.body
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (points : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (n : Std.Usize) (me : Std.Usize)
  (terms1 : keys.Terms) (i2 : Std.Usize) (i3 : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64)
  (blocks : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, blocks))
  | some s =>
    let a ← bundle.firm.wide_indicator terms1 me (i, i1) s
    let factors ← gr.columns { m := i2, low := i3 } a
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
    let s2 ← core.slice.Slice.fill core.clone.CloneU64 s1 0#u64
    let blocks1 := deref_mut_back s2
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut blocks1)
    let s4 ← bundle.firm.lay_wide_slot plan store1 steps (s, points, n) s3
    let b ← bundle.firm.in_slot steps s
    let (blocks2, i4) ←
      if b
      then let blocks3 := deref_mut_back1 s4
           ok (blocks3, i2)
      else let blocks3 := deref_mut_back1 s4
           ok (blocks3, 0#usize)
    let sum1 ←
      bundle.firm.wide_bundle_loop0_loop0 { start := 0#usize, «end» := i4 }
        points n i2 i3 sum blocks2 factors
    ok (cont (iter1, sum1, blocks2))

/-- [seed_engine::bundle::firm::wide_bundle]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_bundle_loop0
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (store1 : store.Store) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (points : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (n : Std.Usize)
  (me : Std.Usize) (terms1 : keys.Terms) (i2 : Std.Usize) (i3 : Std.U8)
  (sum : alloc.vec.Vec Std.U64) (blocks : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sum1, blocks1) => bundle.firm.wide_bundle_loop0.body plan
      store1 steps points i i1 n me terms1 i2 i3 iter1 sum1 blocks1)
    (iter, sum, blocks)

/-- [seed_engine::bundle::firm::wide_bundle]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_bundle
  (plan : program.Plan) (store1 : store.Store)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (p : (firm.words.Ask × Std.Usize)) (me : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (ask, n) := p
  let terms1 ← program.Plan.impl.terms plan
  let e ← keys.Terms.small terms1
  let i ← e.m * ask.count
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 ← e.m * e.m
  let i2 ← i1 * ask.count
  let blocks ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let (i3, i4) := ask.slots
  let i5 ← i3 + i4
  let (sum1, blocks1) ←
    bundle.firm.wide_bundle_loop0 { start := i3, «end» := i5 } plan store1
      steps ask.count i3 i4 n me terms1 e.m e.low sum blocks
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) blocks1
  ok sum1

/-- [seed_engine::bundle::firm::bits]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.bits (load : program.firm.Load) : Result Std.Usize := do
  match load.ring with
  | program.Ring.Bit => ok 0#usize
  | program.Ring.Residue => ok 0#usize
  | program.Ring.K => ok 0#usize
  | program.Ring.F => ok 0#usize
  | program.Ring.Z n => ok n
  | program.Ring.L n => ok n
  | program.Ring.P => ok 0#usize
  | program.Ring.Six => ok 0#usize
  | program.Ring.Short => ok 0#usize
  | program.Ring.P26 => ok 0#usize
  | program.Ring.Large => ok 0#usize
  | program.Ring.Large6 => ok 0#usize

/-- [seed_engine::bundle::firm::wide_term]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_term
  (plan : program.Plan) (store1 : store.Store) (load : program.firm.Load)
  (me : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  match load.carry with
  | program.firm.Carry.Packed steps =>
    let s := alloc.vec.Vec.deref steps
    let i ← bundle.firm.bits load
    bundle.firm.wide_bundle plan store1 s (load.ask, i) me
  | program.firm.Carry.Plain _ =>
    let s ← keys.Terms.small plan.terms
    let i ← s.m * load.ask.count
    alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  | program.firm.Carry.Bare _ =>
    let s ← keys.Terms.small plan.terms
    let i ← s.m * load.ask.count
    alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  | program.firm.Carry.List _ =>
    let s ← keys.Terms.small plan.terms
    let i ← s.m * load.ask.count
    alloc.vec.from_elem core.clone.CloneU64 0#u64 i

/-- [seed_engine::bundle::firm::term]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.term
  (plan : program.Plan) (store1 : store.Store) (load : program.firm.Load)
  (me : Std.Usize) :
  Result store.Data
  := do
  let bits ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq load.ask.class
      firm.pads.Class.Bits
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq load.ask.class
      firm.pads.Class.Wide
  if b
  then let v ← bundle.firm.wide_term plan store1 load me
       ok (store.Data.Wide v)
  else
    match load.carry with
    | program.firm.Carry.Packed steps =>
      if bits
      then
        let s := alloc.vec.Vec.deref steps
        let v ← bundle.firm.bit_term plan store1 s load.ask me
        ok (store.Data.Words v)
      else
        let s := alloc.vec.Vec.deref steps
        let v ← bundle.firm.residue_term plan store1 s load.ask me
        ok (store.Data.Residues v)
    | program.firm.Carry.Plain «at» =>
      if bits
      then
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Step) plan.steps «at»
        let v ← bundle.firm.plain_term plan store1 s load.ask.count me
        ok (store.Data.Words v)
      else bundle.firm.nought plan.terms load
    | program.firm.Carry.Bare _ => bundle.firm.nought plan.terms load
    | program.firm.Carry.List _ => bundle.firm.nought plan.terms load

/-- [seed_engine::bundle::firm::planes]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.planes_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← Slice.index_usize bytes i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        all i6
    let i8 ← lift (i7 ||| i5)
    let all1 := index_mut_back i8
    ok (cont (iter1, all1))

/-- [seed_engine::bundle::firm::planes]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.planes_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, all1) => bundle.firm.planes_loop0.body bytes iter1 all1)
    (iter, all)

/-- [seed_engine::bundle::firm::planes]: loop body 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.planes_loop1.body
  (count : Std.Usize) (w : Std.Usize) (all : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * w
    let i1 ← c + 1#usize
    let i2 ← i1 * w
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) out { start := i, «end» := i2 }
    let s1 := alloc.vec.Vec.deref all
    let i3 ← c * count
    let s2 ← wire.copy_bits s 0#usize s1 i3 count
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::firm::planes]: loop 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.planes_loop1
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) (w : Std.Usize)
  (all : alloc.vec.Vec Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => bundle.firm.planes_loop1.body count w all iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::firm::planes]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.planes
  (m : Std.Usize) (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let w ← core.num.Usize.div_ceil count 64#usize
  let i := Slice.len bytes
  let i1 ← core.num.Usize.div_ceil i 8#usize
  let all ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 ← m * w
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 := Slice.len bytes
  let all1 ←
    bundle.firm.planes_loop0 { start := 0#usize, «end» := i3 } bytes all
  let out1 ←
    bundle.firm.planes_loop1 { start := 0#usize, «end» := m } count w all1 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) all1
  ok out1

/-- [seed_engine::bundle::firm::ordered]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.ordered_loop0.body
  (terms1 : keys.Terms) (i : Std.U32) (v : alloc.vec.Vec Std.U32)
  (me : Std.Usize) (c : firm.pads.Class) (p : (Std.Usize × Std.Usize))
  (bits : Bool) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec Std.U32)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize))) ((alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (weights, by_weight))
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let i3 ← lift (~~~ i2)
    let i4 ← lift (i &&& i3)
    let a ← bundle.firm.zeros terms1 c me p core.num.Usize.MAX i4
    let weights1 ← alloc.vec.Vec.push weights a
    let i5 ← if bits
             then ok (UScalar.cast .Usize a)
             else ok 0#usize
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) by_weight i5
    let v2 ← alloc.vec.Vec.push v1 i1
    let by_weight1 := index_mut_back v2
    ok (cont (iter1, weights1, by_weight1))

/-- [seed_engine::bundle::firm::ordered]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.ordered_loop0
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms) (i : Std.U32)
  (v : alloc.vec.Vec Std.U32) (me : Std.Usize) (c : firm.pads.Class)
  (p : (Std.Usize × Std.Usize)) (bits : Bool) (weights : alloc.vec.Vec Std.U32)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  loop
    (fun (iter1, weights1, by_weight1) => bundle.firm.ordered_loop0.body terms1
      i v me c p bits iter1 weights1 by_weight1)
    (iter, weights, by_weight)

/-- [seed_engine::bundle::firm::ordered]: loop body 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.ordered_loop1.body
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (order : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done order)
  | some a =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) by_weight a
    let s := alloc.vec.Vec.deref v
    let order1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize order s
    ok (cont (iter1, order1))

/-- [seed_engine::bundle::firm::ordered]: loop 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.ordered_loop1
  (iter : core.ops.range.Range Std.Usize) (order : alloc.vec.Vec Std.Usize)
  (by_weight : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, order1) => bundle.firm.ordered_loop1.body by_weight iter1
      order1)
    (iter, order)

/-- [seed_engine::bundle::firm::ordered]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.ordered
  (terms1 : keys.Terms) (crew : firm.crew.Crew) (me : Std.Usize)
  (ask : firm.words.Ask) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32))
  := do
  let bits ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
      firm.pads.Class.Bits
  let i ← if bits
          then ok 256#usize
          else ok 1#usize
  let by_weight ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize)
      (alloc.vec.Vec.new Std.Usize) i
  let i1 := alloc.vec.Vec.len crew.sets
  let (weights, by_weight1) ←
    bundle.firm.ordered_loop0 { start := 0#usize, «end» := i1 } terms1
      crew.preparers crew.sets me ask.class ask.slots bits (alloc.vec.Vec.new
      Std.U32) by_weight
  let i2 := alloc.vec.Vec.len by_weight1
  let order ←
    bundle.firm.ordered_loop1 { start := 0#usize, «end» := i2 }
      (alloc.vec.Vec.new Std.Usize) by_weight1
  ok (order, weights)

/-- [seed_engine::bundle::firm::add_held]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.add_held_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (held : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some i =>
    let i1 ← Slice.index_usize bytes i
    let i2 ← Slice.index_usize held i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update held i i3
    ok (cont (iter1, s))

/-- [seed_engine::bundle::firm::add_held]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.add_held_loop
  (iter : core.ops.range.Range Std.Usize) (held : Slice Std.U8)
  (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, held1) => bundle.firm.add_held_loop.body bytes iter1 held1)
    (iter, held)

/-- [seed_engine::bundle::firm::add_held]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.add_held
  (p : (keys.Terms × Std.Usize)) (t : ((Slice Std.U8) × Std.U32 × Bool))
  (held : Slice Std.U8) (sum : store.Data) :
  Result ((Slice Std.U8) × store.Data)
  := do
  let (terms1, points) := p
  let (bytes, a, last) := t
  let i := Slice.len held
  let held1 ←
    bundle.firm.add_held_loop { start := 0#usize, «end» := i } held bytes
  if last
  then
    let s ← keys.Terms.small terms1
    let v ← bundle.firm.planes s.m held1 points
    let sum1 ←
      bundle.firm.add_scaled terms1 firm.pads.Class.Bits sum (store.Data.Words
        v) a
    let held2 ← core.slice.Slice.fill core.clone.CloneU8 held1 0#u8
    ok (held2, sum1)
  else ok (held1, sum)

/-- [seed_engine::bundle::firm::add_streams]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.add_streams_loop.body
  (c : firm.pads.Class) (i : Std.Usize) (first : Std.Usize)
  (terms1 : keys.Terms) (order : Slice Std.Usize) (weights : Slice Std.U32)
  (bytes : Slice (alloc.vec.Vec Std.U8))
  (values : Slice (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (held : Slice Std.U8)
  (sum : store.Data) (bits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    store.Data × Bool) ((Slice Std.U8) × store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, sum))
  | some k1 =>
    let «at» ← first + k1
    let i1 ← first + k1
    let i2 ← Slice.index_usize order i1
    let a ← Slice.index_usize weights i2
    if bits
    then
      let i3 ← «at» + 1#usize
      let i4 := Slice.len order
      let last : Bool ←
        if i3 = i4
        then ok true
        else
          do
          let i5 ← «at» + 1#usize
          let i6 ← Slice.index_usize order i5
          let i7 ← Slice.index_usize weights i6
          ok (i7 != a)
      let v ← Slice.index_usize bytes k1
      let s := alloc.vec.Vec.deref v
      let (held1, sum1) ←
        bundle.firm.add_held (terms1, i) (s, a, last) held sum
      ok (cont (iter1, held1, sum1, true))
    else
      let b ←
        firm.pads.Class.Insts.CoreCmpPartialEqClass.eq c firm.pads.Class.Short
      let v ← Slice.index_usize values k1
      let s := alloc.vec.Vec.deref v
      let sum1 ← bundle.firm.add_residues { short := b } sum s a
      ok (cont (iter1, held, sum1, false))

/-- [seed_engine::bundle::firm::add_streams]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.add_streams_loop
  (iter : core.ops.range.Range Std.Usize) (c : firm.pads.Class) (i : Std.Usize)
  (first : Std.Usize) (held : Slice Std.U8) (sum : store.Data)
  (terms1 : keys.Terms) (order : Slice Std.Usize) (weights : Slice Std.U32)
  (bytes : Slice (alloc.vec.Vec Std.U8))
  (values : Slice (alloc.vec.Vec Std.U32)) (bits : Bool) :
  Result ((Slice Std.U8) × store.Data)
  := do
  loop
    (fun (iter1, held1, sum1, bits1) => bundle.firm.add_streams_loop.body c i
      first terms1 order weights bytes values iter1 held1 sum1 bits1)
    (iter, held, sum, bits)

/-- [seed_engine::bundle::firm::add_streams]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.add_streams
  (p : (keys.Terms × firm.words.Ask))
  (t : ((Slice Std.Usize) × (Slice Std.U32) × Std.Usize))
  (p1 : ((Slice (alloc.vec.Vec Std.U8)) × (Slice (alloc.vec.Vec Std.U32))))
  (held : Slice Std.U8) (sum : store.Data) :
  Result ((Slice Std.U8) × store.Data)
  := do
  let (terms1, ask) := p
  let (order, weights, first) := t
  let (bytes, values) := p1
  let bits ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq ask.class
      firm.pads.Class.Bits
  let i ← if bits
          then ok (Slice.len bytes)
          else ok (Slice.len values)
  bundle.firm.add_streams_loop { start := 0#usize, «end» := i } ask.class
    ask.count first held sum terms1 order weights bytes values bits

/-- [seed_engine::bundle::firm::cover]: loop body 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.cover_loop0_loop0.body
  (crew : firm.crew.Crew) (these : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (keys1 : Array (Array Std.U8 32#usize) 4#usize)
  (sets : Array Std.U32 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize) × (Array Std.U32 4#usize)) (firm.crew.Crew × (Array
    (Array Std.U8 32#usize) 4#usize) × (Array Std.U32 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (crew, keys1, sets))
  | some k1 =>
    let i ← Slice.index_usize these k1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) crew.covers i
    let i1 ← Slice.index_usize these k1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        crew.sets i1
    let a1 ← Array.update keys1 k1 a
    let a2 ← Array.update sets k1 i2
    ok (cont (iter1, a1, a2))

/-- [seed_engine::bundle::firm::cover]: loop 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.cover_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (crew : firm.crew.Crew)
  (keys1 : Array (Array Std.U8 32#usize) 4#usize)
  (sets : Array Std.U32 4#usize) (these : Slice Std.Usize) :
  Result (firm.crew.Crew × (Array (Array Std.U8 32#usize) 4#usize) × (Array
    Std.U32 4#usize))
  := do
  loop
    (fun (iter1, keys2, sets1) => bundle.firm.cover_loop0_loop0.body crew these
      iter1 keys2 sets1)
    (iter, keys1, sets)

/-- [seed_engine::bundle::firm::cover]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.cover_loop0.body
  (load : program.firm.Load) (terms1 : keys.Terms) (label : firm.pads.Label)
  (order : alloc.vec.Vec Std.Usize) (weights : alloc.vec.Vec Std.U32)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (crew : firm.crew.Crew) (sum : store.Data) (held : alloc.vec.Vec Std.U8)
  (keys1 : Array (Array Std.U8 32#usize) 4#usize)
  (sets : Array Std.U32 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.crew.Crew ×
    store.Data × (alloc.vec.Vec Std.U8) × (Array (Array Std.U8 32#usize)
    4#usize) × (Array Std.U32 4#usize)) (store.Data × (Array (Array Std.U8
    32#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, keys1))
  | some first =>
    let i ← lanes.LANES * first
    let rest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.Usize) order { start := i }
    let i1 := Slice.len rest
    let these ←
      if i1 < lanes.LANES
      then ok rest
      else
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) rest
          { «end» := lanes.LANES }
    let i2 := Slice.len these
    let (crew1, keys2, sets1) ←
      bundle.firm.cover_loop0_loop0 { start := 0#usize, «end» := i2 } crew
        keys1 sets these
    let i3 := Slice.len these
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 32#usize)))
        keys2 { «end» := i3 }
    let i4 := Slice.len these
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) sets1
        { «end» := i4 }
    let (bytes, values) ← firm.pads.streams label s s1 count
    let s2 := alloc.vec.Vec.deref order
    let s3 := alloc.vec.Vec.deref weights
    let i5 ← lanes.LANES * first
    let s4 := alloc.vec.Vec.deref bytes
    let s5 := alloc.vec.Vec.deref values
    let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut held)
    let (s7, sum1) ←
      bundle.firm.add_streams (terms1, load.ask) (s2, s3, i5) (s4, s5) s6 sum
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) values
    let held1 := deref_mut_back s7
    ok (cont (iter1, crew1, sum1, held1, keys2, sets1))

/-- [seed_engine::bundle::firm::cover]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.cover_loop0
  (load : program.firm.Load) (iter : core.ops.range.Range Std.Usize)
  (terms1 : keys.Terms) (crew : firm.crew.Crew) (label : firm.pads.Label)
  (sum : store.Data) (order : alloc.vec.Vec Std.Usize)
  (weights : alloc.vec.Vec Std.U32) (count : Std.Usize)
  (held : alloc.vec.Vec Std.U8) (keys1 : Array (Array Std.U8 32#usize) 4#usize)
  (sets : Array Std.U32 4#usize) :
  Result (store.Data × (Array (Array Std.U8 32#usize) 4#usize))
  := do
  loop
    (fun (iter1, crew1, sum1, held1, keys2, sets1) =>
      bundle.firm.cover_loop0.body load terms1 label order weights count iter1
      crew1 sum1 held1 keys2 sets1)
    (iter, crew, sum, held, keys1, sets)

/-- [seed_engine::bundle::firm::cover]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.cover
  (terms1 : keys.Terms) (crew : firm.crew.Crew) (me : Std.Usize)
  (label : firm.pads.Label) (load : program.firm.Load) (sum : store.Data) :
  Result store.Data
  := do
  let bits ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq load.ask.class
      firm.pads.Class.Bits
  let p ← bundle.firm.ordered terms1 crew me load.ask
  let count ← if bits
              then ok load.bytes
              else ok load.ask.count
  let (order, weights) := p
  let count1 ← if bits
               then ok count
               else ok 0#usize
  let held ← alloc.vec.from_elem core.clone.CloneU8 0#u8 count1
  let a := Array.repeat 32#usize 0#u8
  let keys1 := Array.repeat 4#usize a
  let sets := Array.repeat 4#usize 0#u32
  let i := alloc.vec.Vec.len order
  let i1 ← core.num.Usize.div_ceil i lanes.LANES
  let (sum1, keys2) ←
    bundle.firm.cover_loop0 load { start := 0#usize, «end» := i1 } terms1 crew
      label sum order weights count held keys1 sets
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) keys2
  ok sum1

/-- [seed_engine::bundle::firm::put]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.put_loop.body
  (load : program.firm.Load) (x : store.Data) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some c =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
    let i ← c * load.ask.count
    let s1 ← store.Data.words x
    let i1 ← c * w
    let i2 ← c + 1#usize
    let i3 ← i2 * w
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) s1 { start := i1, «end» := i3 }
    let s3 ← wire.copy_bits s i s2 0#usize load.ask.count
    let all1 := deref_mut_back s3
    ok (cont (iter1, all1))

/-- [seed_engine::bundle::firm::put]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.put_loop
  (load : program.firm.Load) (iter : core.ops.range.Range Std.Usize)
  (x : store.Data) (w : Std.Usize) (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, all1) => bundle.firm.put_loop.body load x w iter1 all1)
    (iter, all)

/-- [seed_engine::bundle::firm::put]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.put
  (terms1 : keys.Terms) (load : program.firm.Load) (x : store.Data)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← keys.Terms.small terms1
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq load.ask.class
      firm.pads.Class.Bits
  if b
  then
    let w ← core.num.Usize.div_ceil load.ask.count 64#usize
    let i ← s.m * load.ask.count
    let i1 ← core.num.Usize.div_ceil i 64#usize
    let all ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
    let all1 ←
      bundle.firm.put_loop load { start := 0#usize, «end» := s.m } x w all
    let s1 := alloc.vec.Vec.deref all1
    let i2 ← s.m * load.ask.count
    let out1 ← wire.put_bits out s1 i2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) all1
    ok out1
  else
    let b1 ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq load.ask.class
        firm.pads.Class.Wide
    if b1
    then
      let s1 ← store.Data.wide x
      let i ← bundle.firm.bits load
      wire.put_wide out s1 i
    else
      let s1 ← store.Data.residues x
      let b2 ←
        firm.pads.Class.Insts.CoreCmpPartialEqClass.eq load.ask.class
          firm.pads.Class.Short
      if b2
      then wire.put_values out s1 10#usize
      else wire.put_values out s1 23#usize

/-- [seed_engine::bundle::firm::take]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.take
  (terms1 : keys.Terms) (load : program.firm.Load) (bytes : Slice Std.U8) :
  Result (core.result.Result store.Data Abort)
  := do
  let s ← keys.Terms.small terms1
  match load.ask.class with
  | firm.pads.Class.Bits =>
    let i ← s.m * load.ask.count
    let r ← wire.take_bits bytes i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ← bundle.firm.planes s.m bytes load.ask.count
      ok (core.result.Result.Ok (store.Data.Words v))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Data (core.convert.FromSame Abort) residual
  | firm.pads.Class.Long =>
    let r ← wire.take_residues bytes load.ask.count
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (store.Data.Residues val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Data (core.convert.FromSame Abort) residual
  | firm.pads.Class.Short =>
    let r ← fp.take bytes load.ask.count
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (store.Data.Residues val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Data (core.convert.FromSame Abort) residual
  | firm.pads.Class.Wide =>
    let i ← s.m * load.ask.count
    let i1 ← bundle.firm.bits load
    let r ← wire.take_wide bytes i i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (store.Data.Wide val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Data (core.convert.FromSame Abort) residual
  | firm.pads.Class.Large =>
    let i ← s.m * load.ask.count
    let i1 ← bundle.firm.bits load
    let r ← wire.take_wide bytes i i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (store.Data.Wide val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Data (core.convert.FromSame Abort) residual

/-- [seed_engine::bundle::firm::reply]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.reply_loop.body
  (sum : store.Data) (parts : alloc.vec.Vec (Array Std.Usize 4#usize))
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some k1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) parts k1
    let b ← Array.index_usize a 0#usize
    let first ← Array.index_usize a 1#usize
    let «from» ← Array.index_usize a 2#usize
    let len ← Array.index_usize a 3#usize
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut words)
    let s1 ← store.Data.words sum
    let i ← b * w
    let i1 ← b + 1#usize
    let i2 ← i1 * w
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) s1 { start := i, «end» := i2 }
    let s3 ← wire.copy_bits s «from» s2 first len
    let words1 := deref_mut_back s3
    ok (cont (iter1, words1))

/-- [seed_engine::bundle::firm::reply]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.reply_loop
  (iter : core.ops.range.Range Std.Usize) (sum : store.Data)
  (parts : alloc.vec.Vec (Array Std.Usize 4#usize))
  (words : alloc.vec.Vec Std.U64) (w : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words1) => bundle.firm.reply_loop.body sum parts w iter1
      words1)
    (iter, words)

/-- [seed_engine::bundle::firm::reply]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.reply
  (step : program.Step) (sum : store.Data) («at» : Std.Usize)
  (points : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← program.Step.size step
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Bit
  if b
  then
    let parts ← bundle.runs «at» step.count points
    let i1 ← core.num.Usize.div_ceil step.count 64#usize
    let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
    let w ← core.num.Usize.div_ceil points 64#usize
    let i2 := alloc.vec.Vec.len parts
    let words1 ←
      bundle.firm.reply_loop { start := 0#usize, «end» := i2 } sum parts words
        w
    let s := alloc.vec.Vec.deref words1
    wire.put_bits out s step.count
  else
    let b1 ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Short
    let bits ← if b1
               then ok 10#usize
               else ok 23#usize
    let s ← store.Data.residues sum
    let i1 ← «at» + step.count
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s { start := «at», «end» := i1 }
    wire.put_values out s1 bits

/-- [seed_engine::bundle::firm::slot_sum]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.slot_sum_loop.body
  (load : program.firm.Load) (terms1 : keys.Terms) (i : Std.U32)
  (sent : Slice store.Data) (s : Std.Usize) (list : alloc.vec.Vec Std.Usize)
  (plain : Bool) (iter : core.ops.range.Range Std.Usize) (sum : store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Data)
    store.Data)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let a ←
      if plain
      then ok 1#u32
      else
        do
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            list j
        bundle.firm.weight terms1 load.ask.class i i1 s
    let d ← Slice.index_usize sent j
    let sum1 ← bundle.firm.add_scaled terms1 load.ask.class sum d a
    ok (cont (iter1, sum1))

/-- [seed_engine::bundle::firm::slot_sum]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.slot_sum_loop
  (load : program.firm.Load) (iter : core.ops.range.Range Std.Usize)
  (terms1 : keys.Terms) (i : Std.U32) (sent : Slice store.Data) (s : Std.Usize)
  (sum : store.Data) (list : alloc.vec.Vec Std.Usize) (plain : Bool) :
  Result store.Data
  := do
  loop
    (fun (iter1, sum1) => bundle.firm.slot_sum_loop.body load terms1 i sent s
      list plain iter1 sum1)
    (iter, sum)

/-- [seed_engine::bundle::firm::slot_sum]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.slot_sum
  (terms1 : keys.Terms) (load : program.firm.Load) (sent : Slice store.Data)
  (s : Std.Usize) :
  Result store.Data
  := do
  let sum ← bundle.firm.nought terms1 load
  let list ← program.members load.senders
  let plain : Bool ←
    match load.carry with
    | program.firm.Carry.Packed _ => ok false
    | program.firm.Carry.Plain _ => ok true
    | program.firm.Carry.Bare _ => ok false
    | program.firm.Carry.List _ => ok false
  let i := alloc.vec.Vec.len list
  bundle.firm.slot_sum_loop load { start := 0#usize, «end» := i } terms1
    load.senders sent s sum list plain

/-- [seed_engine::bundle::firm::replies]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.replies_loop.body
  (plan : program.Plan) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (s : Std.Usize) (points : Std.Usize) (sum : store.Data)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, i1, _) ← Slice.index_usize steps i
    if i1 = s
    then
      let (i2, _, _) ← Slice.index_usize steps i
      let (i3, _, _) ← Slice.index_usize steps i
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) plan.steps i3
      let (_, _, i4) ← Slice.index_usize steps i
      let v ← bundle.firm.reply s1 sum i4 points
      let out1 ← alloc.vec.Vec.push out (i2, v)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::bundle::firm::replies]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.replies_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (s : Std.Usize)
  (points : Std.Usize) (sum : store.Data)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => bundle.firm.replies_loop.body plan steps s points sum
      iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::firm::replies]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.replies
  (plan : program.Plan) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (p : (Std.Usize × Std.Usize)) (sum : store.Data)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  let (s, points) := p
  let i := Slice.len steps
  bundle.firm.replies_loop { start := 0#usize, «end» := i } plan steps s points
    sum out

/-- [seed_engine::bundle::firm::places]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.places
  (plan : program.Plan) (load : program.firm.Load) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  match load.carry with
  | program.firm.Carry.Packed steps =>
    alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × Std.Usize × Std.Usize))
      steps
  | program.firm.Carry.Plain «at» =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps «at»
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ («at», s.slot, 0#usize) ]
        : Array (Std.Usize × Std.Usize × Std.Usize) 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.firm.Carry.Bare «at» =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps «at»
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ («at», s.slot, 0#usize) ]
        : Array (Std.Usize × Std.Usize × Std.Usize) 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.firm.Carry.List «at» =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps «at»
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ («at», s.slot, 0#usize) ]
        : Array (Std.Usize × Std.Usize × Std.Usize) 1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [seed_engine::bundle::firm::narrow_open]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.narrow_open_loop.body
  (plan : program.Plan) (load : program.firm.Load) (sent : Slice store.Data)
  (terms1 : keys.Terms)
  (steps : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 := alloc.vec.Vec.deref steps
    let b ← bundle.firm.in_slot s1 s
    if b
    then
      let s2 := alloc.vec.Vec.deref steps
      let d ← bundle.firm.slot_sum terms1 load sent s
      let out1 ← bundle.firm.replies plan s2 (s, load.ask.count) d out
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::bundle::firm::narrow_open]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.narrow_open_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (load : program.firm.Load) (sent : Slice store.Data) (terms1 : keys.Terms)
  (steps : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => bundle.firm.narrow_open_loop.body plan load sent
      terms1 steps iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::firm::narrow_open]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.narrow_open
  (plan : program.Plan) (load : program.firm.Load) (sent : Slice store.Data) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  let terms1 ← program.Plan.impl.terms plan
  let steps ← bundle.firm.places plan load
  let t ← program.Plan.impl.terms plan
  bundle.firm.narrow_open_loop { start := 0#usize, «end» := t.slots } plan load
    sent terms1 steps (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec Std.U8)))

/-- [seed_engine::bundle::firm::wide_replies]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_replies_loop.body
  (plan : program.Plan) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (s : Std.Usize) (n : Std.Usize) (sum : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, i1, _) ← Slice.index_usize steps i
    if i1 = s
    then
      let (_, _, i2) ← Slice.index_usize steps i
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) sum
          { start := i2 }
      let (i3, _, _) ← Slice.index_usize steps i
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) plan.steps i3
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
          { «end» := s2.count }
      let bytes ← wire.put_wide (alloc.vec.Vec.new Std.U8) s3 n
      let (i4, _, _) ← Slice.index_usize steps i
      let out1 ← alloc.vec.Vec.push out (i4, bytes)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::bundle::firm::wide_replies]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_replies_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (s : Std.Usize)
  (n : Std.Usize) (sum : Slice Std.U64)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => bundle.firm.wide_replies_loop.body plan steps s n sum
      iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::firm::wide_replies]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_replies
  (plan : program.Plan) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (p : (Std.Usize × Std.Usize)) (sum : Slice Std.U64)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  let (s, n) := p
  let i := Slice.len steps
  bundle.firm.wide_replies_loop { start := 0#usize, «end» := i } plan steps s n
    sum out

/-- [seed_engine::bundle::firm::wide_sum]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_sum_loop.body
  (terms1 : keys.Terms) (i : Std.U32) (sent : Slice store.Data) (s : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.U8) (list : alloc.vec.Vec Std.Usize)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list j
    let i4 ← keys.Terms.slot terms1 s
    let a ← gr.lagrange { m := i1, low := i2 } i i3 i4
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let d ← Slice.index_usize sent j
    let s2 ← store.Data.wide d
    let s3 ← gr.add_scaled { m := i1, low := i2 } s1 s2 a n
    let sum1 := deref_mut_back s3
    ok (cont (iter1, sum1))

/-- [seed_engine::bundle::firm::wide_sum]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_sum_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms) (i : Std.U32)
  (sent : Slice store.Data) (s : Std.Usize) (i1 : Std.Usize) (i2 : Std.U8)
  (list : alloc.vec.Vec Std.Usize) (n : Std.Usize)
  (sum : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => bundle.firm.wide_sum_loop.body terms1 i sent s i1 i2
      list n iter1 sum1)
    (iter, sum)

/-- [seed_engine::bundle::firm::wide_sum]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_sum
  (terms1 : keys.Terms) (load : program.firm.Load) (sent : Slice store.Data)
  (s : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let e ← keys.Terms.small terms1
  let list ← program.members load.senders
  let n ← bundle.firm.bits load
  let i ← e.m * load.ask.count
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := alloc.vec.Vec.len list
  bundle.firm.wide_sum_loop { start := 0#usize, «end» := i1 } terms1
    load.senders sent s e.m e.low list n sum

/-- [seed_engine::bundle::firm::wide_slots]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_slots_loop.body
  (plan : program.Plan) (load : program.firm.Load) (sent : Slice store.Data)
  (steps : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 := alloc.vec.Vec.deref steps
    let i ← bundle.firm.bits load
    let t ← program.Plan.impl.terms plan
    let v ← bundle.firm.wide_sum t load sent s
    let s2 := alloc.vec.Vec.deref v
    let out1 ← bundle.firm.wide_replies plan s1 (s, i) s2 out
    ok (cont (iter1, out1))

/-- [seed_engine::bundle::firm::wide_slots]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_slots_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (load : program.firm.Load) (sent : Slice store.Data)
  (steps : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => bundle.firm.wide_slots_loop.body plan load sent steps
      iter1 out1)
    (iter, out)

/-- [seed_engine::bundle::firm::wide_slots]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_slots
  (plan : program.Plan) (load : program.firm.Load)
  (p : (Std.Usize × Std.Usize)) (sent : Slice store.Data) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  let (first, len) := p
  let steps ← bundle.firm.places plan load
  let i ← first + len
  bundle.firm.wide_slots_loop { start := first, «end» := i } plan load sent
    steps (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec Std.U8)))

/-- [seed_engine::bundle::firm::wide_open]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_open
  (plan : program.Plan) (load : program.firm.Load) (sent : Slice store.Data) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  let (c, packed) ←
    match load.carry with
    | program.firm.Carry.Packed _ => ok (load.carry, true)
    | program.firm.Carry.Plain _ => ok (load.carry, false)
    | program.firm.Carry.Bare _ => ok (load.carry, false)
    | program.firm.Carry.List _ => ok (load.carry, false)
  if packed
  then bundle.firm.wide_slots plan { load with carry := c } load.ask.slots sent
  else ok (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec Std.U8)))

/-- [seed_engine::bundle::firm::open]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.open
  (plan : program.Plan) (load : program.firm.Load) (sent : Slice store.Data) :
  Result (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  := do
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq load.ask.class
      firm.pads.Class.Wide
  if b
  then bundle.firm.wide_open plan load sent
  else bundle.firm.narrow_open plan load sent

/-- [seed_engine::bundle::firm::wide_room]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_room_loop.body
  (m : Std.Usize) (loads : Slice program.firm.Load)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data)
  (most : Std.Usize) (slots : (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data) × Std.Usize × (Std.Usize × Std.Usize)) ((alloc.vec.Vec
    store.Data) × Std.Usize × (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, most, slots))
  | some i =>
    let l ← Slice.index_usize loads i
    let packed : Bool ←
      match l.carry with
      | program.firm.Carry.Packed _ => ok true
      | program.firm.Carry.Plain _ => ok false
      | program.firm.Carry.Bare _ => ok false
      | program.firm.Carry.List _ => ok false
    if packed
    then
      let l1 ← Slice.index_usize loads i
      let b : Bool ←
        match l1.ring with
        | program.Ring.Bit => ok false
        | program.Ring.Residue => ok false
        | program.Ring.K => ok false
        | program.Ring.F => ok false
        | program.Ring.Z _ => ok true
        | program.Ring.L _ => ok false
        | program.Ring.P => ok false
        | program.Ring.Six => ok false
        | program.Ring.Short => ok false
        | program.Ring.P26 => ok false
        | program.Ring.Large => ok false
        | program.Ring.Large6 => ok false
      if b
      then
        let l2 ← Slice.index_usize loads i
        let len ← m * l2.ask.count
        let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 len
        let out1 ← alloc.vec.Vec.push out (store.Data.Wide v)
        let most1 ← if len > most
                    then ok len
                    else ok most
        let l3 ← Slice.index_usize loads i
        ok (cont (iter1, out1, most1, l3.ask.slots))
      else
        let out1 ← alloc.vec.Vec.push out store.Data.None
        ok (cont (iter1, out1, most, slots))
    else
      let out1 ← alloc.vec.Vec.push out store.Data.None
      ok (cont (iter1, out1, most, slots))

/-- [seed_engine::bundle::firm::wide_room]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_room_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (loads : Slice program.firm.Load) (out : alloc.vec.Vec store.Data)
  (most : Std.Usize) (slots : (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec store.Data) × Std.Usize × (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1, most1, slots1) => bundle.firm.wide_room_loop.body m
      loads iter1 out1 most1 slots1)
    (iter, out, most, slots)

/-- [seed_engine::bundle::firm::wide_room]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_room
  (m : Std.Usize) (loads : Slice program.firm.Load) :
  Result ((alloc.vec.Vec store.Data) × Std.Usize × (Std.Usize × Std.Usize))
  := do
  let i := Slice.len loads
  bundle.firm.wide_room_loop { start := 0#usize, «end» := i } m loads
    (alloc.vec.Vec.new store.Data) 0#usize (0#usize, 0#usize)

/-- [seed_engine::bundle::firm::add_cover]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.add_cover_loop.body
  (n : Std.Usize) (units : Slice Std.U32) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pad : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pad)
  | some l =>
    let i ← firm.pads.value units n l len
    let s ← Slice.update pad l i
    ok (cont (iter1, s))

/-- [seed_engine::bundle::firm::add_cover]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.add_cover_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (units : Slice Std.U32) (pad : Slice Std.U64) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, pad1) => bundle.firm.add_cover_loop.body n units len iter1
      pad1)
    (iter, pad)

/-- [seed_engine::bundle::firm::add_cover]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.add_cover
  (p : (small.Small × Std.Usize)) (units : Slice Std.U32)
  (a : Array Std.U64 8#usize) (pad : Slice Std.U64) (sum : Slice Std.U64) :
  Result (Std.Usize × (Slice Std.U64) × (Slice Std.U64))
  := do
  let (e, n) := p
  let len := Slice.len sum
  let pad1 ←
    bundle.firm.add_cover_loop { start := 0#usize, «end» := len } n units pad
      len
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) pad1 { «end» := len }
  let sum1 ← gr.add_scaled e sum s a n
  let i ← firm.pads.units n
  let i1 ← i * len
  ok (i1, pad1, sum1)

/-- [seed_engine::bundle::firm::cover_load]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.cover_load
  (p : (small.Small × Std.Usize)) (p1 : ((Slice Std.U32) × Std.Usize))
  (a : Array Std.U64 8#usize) (pad : Slice Std.U64) (cover : store.Data) :
  Result (Std.Usize × (Slice Std.U64) × store.Data)
  := do
  let (units, «at») := p1
  match cover with
  | store.Data.None => ok (0#usize, pad, store.Data.None)
  | store.Data.Words _ => ok (0#usize, pad, cover)
  | store.Data.Residues _ => ok (0#usize, pad, cover)
  | store.Data.K _ => ok (0#usize, pad, cover)
  | store.Data.F _ => ok (0#usize, pad, cover)
  | store.Data.Wide sum =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) units
        { start := «at» }
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let (i, pad1, s2) ← bundle.firm.add_cover p s a pad s1
    let sum1 := deref_mut_back s2
    ok (i, pad1, store.Data.Wide sum1)
  | store.Data.L _ => ok (0#usize, pad, cover)
  | store.Data.Six _ => ok (0#usize, pad, cover)
  | store.Data.P _ => ok (0#usize, pad, cover)
  | store.Data.Large _ => ok (0#usize, pad, cover)

/-- [seed_engine::bundle::firm::cover_all]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.cover_all_loop.body
  (e : small.Small) (loads : Slice program.firm.Load) (units : Slice Std.U32)
  (a : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (pad : Slice Std.U64) (out : Slice store.Data) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice store.Data) × Std.Usize) ((Slice Std.U64) × (Slice store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, out))
  | some i =>
    let l ← Slice.index_usize loads i
    let i1 ← bundle.firm.bits l
    let (d, index_mut_back) ← Slice.index_mut_usize out i
    let (i2, pad1, d1) ← bundle.firm.cover_load (e, i1) (units, «at») a pad d
    let at1 ← «at» + i2
    let s := index_mut_back d1
    ok (cont (iter1, pad1, s, at1))

/-- [seed_engine::bundle::firm::cover_all]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.cover_all_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (loads : Slice program.firm.Load) (pad : Slice Std.U64)
  (out : Slice store.Data) (units : Slice Std.U32) (a : Array Std.U64 8#usize)
  («at» : Std.Usize) :
  Result ((Slice Std.U64) × (Slice store.Data))
  := do
  loop
    (fun (iter1, pad1, out1, at1) => bundle.firm.cover_all_loop.body e loads
      units a iter1 pad1 out1 at1)
    (iter, pad, out, «at»)

/-- [seed_engine::bundle::firm::cover_all]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.cover_all
  (e : small.Small) (loads : Slice program.firm.Load)
  (p : ((Slice Std.U32) × (Array Std.U64 8#usize))) (pad : Slice Std.U64)
  (out : Slice store.Data) :
  Result ((Slice Std.U64) × (Slice store.Data))
  := do
  let (units, a) := p
  let i := Slice.len loads
  bundle.firm.cover_all_loop { start := 0#usize, «end» := i } e loads pad out
    units a 0#usize

/-- [seed_engine::bundle::firm::wide_covers]: loop body 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_covers_loop0_loop0.body
  (i : Std.U32) (me : Std.Usize) (loads : Slice program.firm.Load)
  (terms1 : keys.Terms) (i1 : Std.Usize) (i2 : Std.U8)
  (slots : (Std.Usize × Std.Usize)) (sets : Array Std.U32 4#usize)
  (values : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data)
  (pad : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec store.Data) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, pad))
  | some k1 =>
    let i3 ← lift (UScalar.cast .U8 me)
    let i4 ← i3 + 1#u8
    let i5 ← Array.index_usize sets k1
    let i6 ← lift (~~~ i5)
    let i7 ← lift (i &&& i6)
    let a ← bundle.firm.wide_zeros terms1 i4 slots core.num.Usize.MAX i7
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) values k1
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out)
    let (s3, s4) ←
      bundle.firm.cover_all { m := i1, low := i2 } loads (s, a) s1 s2
    let out1 := deref_mut_back1 s4
    let pad1 := deref_mut_back s3
    ok (cont (iter1, out1, pad1))

/-- [seed_engine::bundle::firm::wide_covers]: loop 1:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_covers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (me : Std.Usize)
  (loads : Slice program.firm.Load) (terms1 : keys.Terms) (i1 : Std.Usize)
  (i2 : Std.U8) (out : alloc.vec.Vec store.Data)
  (slots : (Std.Usize × Std.Usize)) (sets : Array Std.U32 4#usize)
  (pad : alloc.vec.Vec Std.U64)
  (values : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((alloc.vec.Vec store.Data) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1, pad1) => bundle.firm.wide_covers_loop0_loop0.body i me
      loads terms1 i1 i2 slots sets values iter1 out1 pad1)
    (iter, out, pad)

/-- [seed_engine::bundle::firm::wide_covers]: loop body 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.bundle.firm.wide_covers_loop0.body
  (crew : firm.crew.Crew) (me : Std.Usize) (label : firm.pads.Label)
  (loads : Slice program.firm.Load) (terms1 : keys.Terms) (count : Std.Usize)
  (i : Std.Usize) (i1 : Std.U8) (slots : (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data)
  (keys1 : Array (Array Std.U8 32#usize) 4#usize)
  (sets : Array Std.U32 4#usize) (pad : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data) × (Array (Array Std.U8 32#usize) 4#usize) × (Array Std.U32
    4#usize) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec store.Data) × (Array
    (Array Std.U8 32#usize) 4#usize) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, keys1, pad))
  | some first =>
    let i2 := alloc.vec.Vec.len crew.sets
    let i3 ← lanes.LANES * first
    let i4 ← i2 - i3
    let here ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize lanes.LANES i4
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 32#usize)))
        keys1 { «end» := here }
    let i5 ← lanes.LANES * first
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        (Array Std.U8 32#usize)) crew.covers { start := i5 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 32#usize))
        s1 { «end» := here }
    let s3 ←
      core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 32#usize
        core.marker.CopyU8) s s2
    let (s4, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) sets
        { «end» := here }
    let i6 ← lanes.LANES * first
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) crew.sets { start := i6 }
    let s6 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s5
        { «end» := here }
    let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s4 s6
    let keys2 := index_mut_back s3
    let s8 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 32#usize)))
        keys2 { «end» := here }
    let sets1 := index_mut_back1 s7
    let s9 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) sets1
        { «end» := here }
    let (_, values) ← firm.pads.streams label s8 s9 count
    let (out1, pad1) ←
      bundle.firm.wide_covers_loop0_loop0 { start := 0#usize, «end» := here }
        crew.preparers me loads terms1 i i1 out slots sets1 pad values
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) values
    ok (cont (iter1, out1, keys2, sets1, pad1))

/-- [seed_engine::bundle::firm::wide_covers]: loop 0:
    Source: 'seed-engine/src/bundle/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.bundle.firm.wide_covers_loop0
  (iter : core.ops.range.Range Std.Usize) (crew : firm.crew.Crew)
  (me : Std.Usize) (label : firm.pads.Label) (loads : Slice program.firm.Load)
  (terms1 : keys.Terms) (count : Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (out : alloc.vec.Vec store.Data) (slots : (Std.Usize × Std.Usize))
  (keys1 : Array (Array Std.U8 32#usize) 4#usize)
  (sets : Array Std.U32 4#usize) (pad : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec store.Data) × (Array (Array Std.U8 32#usize) 4#usize)
    × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1, keys2, sets1, pad1) =>
      bundle.firm.wide_covers_loop0.body crew me label loads terms1 count i i1
      slots iter1 out1 keys2 sets1 pad1)
    (iter, out, keys1, sets, pad)

/-- [seed_engine::bundle::firm::wide_covers]:
    Source: 'seed-engine/src/bundle/firm.rs' -/
def _root_.seed_engine.bundle.firm.wide_covers
  (plan : program.Plan) (crew : firm.crew.Crew) (me : Std.Usize)
  (label : firm.pads.Label) (loads : Slice program.firm.Load) :
  Result (alloc.vec.Vec store.Data)
  := do
  let terms1 ← program.Plan.impl.terms plan
  let i := Slice.len loads
  let count ← program.firm.Plan.cover_at plan loads i
  let e ← keys.Terms.small terms1
  let (out, most, slots) ← bundle.firm.wide_room e.m loads
  let a := Array.repeat 32#usize 0#u8
  let keys1 := Array.repeat 4#usize a
  let sets := Array.repeat 4#usize 0#u32
  let pad ← alloc.vec.from_elem core.clone.CloneU64 0#u64 most
  let (crew1, i1) ←
    if count > 0#usize
    then
      do
      let i2 := alloc.vec.Vec.len crew.sets
      let i3 ← core.num.Usize.div_ceil i2 lanes.LANES
      ok (crew, i3)
    else ok (crew, 0#usize)
  let (out1, keys2, pad1) ←
    bundle.firm.wide_covers_loop0 { start := 0#usize, «end» := i1 } crew1 me
      label loads terms1 count e.m e.low out slots keys1 sets pad
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) keys2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) pad1
  ok out1

end seed_engine
