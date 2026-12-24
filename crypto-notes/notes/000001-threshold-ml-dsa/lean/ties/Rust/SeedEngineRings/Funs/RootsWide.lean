-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRings.Types
import Rust.SeedEngineRings.Funs.Prime
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::roots::wide::ODD]
    Source: 'seed-engine/src/roots/wide.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.roots.wide.ODD : Result Std.U64 := do
  let i ← prime.P
  let i1 ← i - 1#u64
  i1 >>> 18#i32

/-- [seed_engine::roots::wide::HALF]
    Source: 'seed-engine/src/roots/wide.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.roots.wide.HALF : Result Std.U64 := do
  let i ← prime.P
  let i1 ← i / 2#u64
  i1 + 1#u64

/-- [seed_engine::roots::wide::THIRD]
    Source: 'seed-engine/src/roots/wide.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.roots.wide.THIRD : Std.U64 := 80552121248427#u64

/-- [seed_engine::roots::wide::GAP]
    Source: 'seed-engine/src/roots/wide.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.roots.wide.GAP : Std.U64 := 16231567131392#u64

/-- [seed_engine::roots::wide::inverse_root]: loop body 0:
    Source: 'seed-engine/src/roots/wide.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.wide.inverse_root_loop.body
  (x : Std.U64) (iter : core.ops.range.Range Std.I32) (w : Std.U64)
  (c : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U64 × Std.U64)
    Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done w)
  | some i =>
    let i1 ← prime.mul w w
    let i2 ← prime.mul x i1
    let i3 ← 16#i32 - i
    let i4 ← 1#u64 <<< i3
    let i5 ← prime.power i2 i4
    let w1 ← if i5 != 1#u64
             then prime.mul w c
             else ok w
    let c1 ← prime.mul c c
    ok (cont (iter1, w1, c1))

/-- [seed_engine::roots::wide::inverse_root]: loop 0:
    Source: 'seed-engine/src/roots/wide.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.wide.inverse_root_loop
  (iter : core.ops.range.Range Std.I32) (x : Std.U64) (w : Std.U64)
  (c : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, w1, c1) => roots.wide.inverse_root_loop.body x iter1 w1 c1)
    (iter, w, c)

/-- [seed_engine::roots::wide::inverse_root]:
    Source: 'seed-engine/src/roots/wide.rs' -/
def _root_.seed_engine.roots.wide.inverse_root (x : Std.U64) : Result (Option Std.U64) := do
  let i ← roots.wide.ODD
  let i1 ← i / 2#u64
  let w ← prime.power x i1
  let i2 ← roots.wide.ODD
  let c ← prime.power prime.TWIST i2
  let w1 ←
    roots.wide.inverse_root_loop { start := 0#i32, «end» := 17#i32 } x w c
  let root ← prime.mul x w1
  let i3 ← prime.mul root root
  if i3 != x
  then ok none
  else
    let i4 ← prime.P
    let i5 ← i4 / 2#u64
    if root > i5
    then let i6 ← prime.P
         let w2 ← i6 - w1
         ok (some w2)
    else ok (some w1)

/-- [seed_engine::roots::wide::bits]: loop body 0:
    Source: 'seed-engine/src/roots/wide.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.wide.bits_loop0.body
  (squares : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (inverse : alloc.vec.Vec Std.U64) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Bool) ((alloc.vec.Vec Std.U64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (inverse, good))
  | some i =>
    let i1 ← Slice.index_usize squares i
    let o1 ← roots.wide.inverse_root i1
    match o1 with
    | none => ok (cont (iter1, inverse, false))
    | some x =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          inverse i
      let inverse1 := index_mut_back x
      ok (cont (iter1, inverse1, good))

/-- [seed_engine::roots::wide::bits]: loop 0:
    Source: 'seed-engine/src/roots/wide.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.wide.bits_loop0
  (iter : core.ops.range.Range Std.Usize) (squares : Slice Std.U64)
  (inverse : alloc.vec.Vec Std.U64) (good : Bool) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (iter1, inverse1, good1) => roots.wide.bits_loop0.body squares iter1
      inverse1 good1)
    (iter, inverse, good)

/-- [seed_engine::roots::wide::bits]: loop body 1:
    Source: 'seed-engine/src/roots/wide.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.wide.bits_loop1.body
  (points : Slice Std.U64) (pick1 : alloc.vec.Vec Std.Usize)
  (inverse : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 i
    let i2 ← Slice.index_usize points i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 i
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        inverse i3
    let sign ← prime.mul i2 i4
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) out
    let i5 ← prime.add sign 1#u64
    let i6 ← roots.wide.HALF
    let i7 ← prime.mul i5 i6
    let v1 ← alloc.vec.Vec.push v i7
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [seed_engine::roots::wide::bits]: loop 1:
    Source: 'seed-engine/src/roots/wide.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.wide.bits_loop1
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U64)
  (pick1 : alloc.vec.Vec Std.Usize) (inverse : alloc.vec.Vec Std.U64)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => roots.wide.bits_loop1.body points pick1 inverse iter1
      out1)
    (iter, out)

/-- [seed_engine::roots::wide::bits]:
    Source: 'seed-engine/src/roots/wide.rs' -/
def _root_.seed_engine.roots.wide.bits
  (points : Slice Std.U64) (squares : Slice Std.U64) (count : Std.Usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) Abort)
  := do
  let i := Slice.len points
  let i1 := Slice.len squares
  massert (i = i1)
  let i2 := Slice.len points
  massert (count <= i2)
  let i3 ← prime.P
  let r ←
    roots.picks core.marker.CopyU64 (core.convert.IntoFrom
      (core.convert.FromSame Std.U64)) squares count i3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i4 := Slice.len squares
    let inverse ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i4
    let i5 := Slice.len squares
    let (inverse1, good) ←
      roots.wide.bits_loop0 { start := 0#usize, «end» := i5 } squares inverse
        true
    if good
    then
      let v := alloc.vec.Vec.with_capacity Std.U64 count
      let out ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
      let out1 ←
        roots.wide.bits_loop1 { start := 0#usize, «end» := count } points val
          inverse1 out
      ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err Abort.Test)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (core.convert.FromSame Abort)
      residual

/-- [seed_engine::roots::wide::trits]: loop body 0:
    Source: 'seed-engine/src/roots/wide.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.wide.trits_loop0.body
  (cubes : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (inverse : alloc.vec.Vec Std.U64) (wrong : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Bool) ((alloc.vec.Vec Std.U64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (inverse, wrong))
  | some i =>
    let i1 ← Slice.index_usize cubes i
    let i2 ← prime.P
    let i3 ← i2 - 1#u64
    let i4 ← i3 - roots.wide.THIRD
    let i5 ← prime.power i1 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        inverse i
    let i6 ← Slice.index_usize cubes i
    let (inverse1, b) ←
      if i6 != 0#u64
      then
        do
        let inverse2 := index_mut_back i5
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
            inverse2 i
        let i8 ← prime.power i7 3#u64
        let i9 ← Slice.index_usize cubes i
        let i10 ← prime.mul i8 i9
        ok (inverse2, i10 != 1#u64)
      else let inverse2 := index_mut_back i5
           ok (inverse2, false)
    ok (cont (iter1, inverse1, wrong || b))

/-- [seed_engine::roots::wide::trits]: loop 0:
    Source: 'seed-engine/src/roots/wide.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.wide.trits_loop0
  (iter : core.ops.range.Range Std.Usize) (cubes : Slice Std.U64)
  (inverse : alloc.vec.Vec Std.U64) (wrong : Bool) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (iter1, inverse1, wrong1) => roots.wide.trits_loop0.body cubes iter1
      inverse1 wrong1)
    (iter, inverse, wrong)

/-- [seed_engine::roots::wide::trits]: loop body 1:
    Source: 'seed-engine/src/roots/wide.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.wide.trits_loop1.body
  (points : Slice Std.U64) (kept : Slice Std.U64)
  (pick1 : alloc.vec.Vec Std.Usize) (inverse : alloc.vec.Vec Std.U64)
  (scale : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 i
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        inverse i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 i
    let i3 ← Slice.index_usize points i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 i
    let i5 ← Slice.index_usize kept i4
    let i6 ← prime.mul i5 t
    let gap ← prime.sub i3 i6
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) out
    let i7 ← prime.mul t scale
    let i8 ← prime.mul gap i7
    let v1 ← alloc.vec.Vec.push v i8
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [seed_engine::roots::wide::trits]: loop 1:
    Source: 'seed-engine/src/roots/wide.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.wide.trits_loop1
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U64)
  (kept : Slice Std.U64) (pick1 : alloc.vec.Vec Std.Usize)
  (inverse : alloc.vec.Vec Std.U64)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (scale : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => roots.wide.trits_loop1.body points kept pick1 inverse
      scale iter1 out1)
    (iter, out)

/-- [seed_engine::roots::wide::trits]:
    Source: 'seed-engine/src/roots/wide.rs' -/
def _root_.seed_engine.roots.wide.trits
  (points : Slice Std.U64) (kept : Slice Std.U64) (cubes : Slice Std.U64)
  (count : Std.Usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) Abort)
  := do
  let i := Slice.len points
  let i1 := Slice.len cubes
  massert (i = i1)
  let i2 := Slice.len kept
  let i3 := Slice.len cubes
  massert (i2 = i3)
  let i4 := Slice.len points
  massert (count <= i4)
  let i5 ← prime.P
  let r ←
    roots.picks core.marker.CopyU64 (core.convert.IntoFrom
      (core.convert.FromSame Std.U64)) cubes count i5
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i6 := Slice.len cubes
    let inverse ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i6
    let i7 := Slice.len cubes
    let (inverse1, wrong) ←
      roots.wide.trits_loop0 { start := 0#usize, «end» := i7 } cubes inverse
        false
    if wrong
    then ok (core.result.Result.Err Abort.Test)
    else
      let v := alloc.vec.Vec.with_capacity Std.U64 count
      let out ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
      let scale ← prime.inverse roots.wide.GAP
      let out1 ←
        roots.wide.trits_loop1 { start := 0#usize, «end» := count } points kept
          val inverse1 out scale
      ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (core.convert.FromSame Abort)
      residual

end seed_engine
