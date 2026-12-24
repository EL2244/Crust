-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::items::square]:
    Source: 'serac/src/items.rs' -/
def _root_.serac.items.square
  (c : nunatak_cores.circuit.Builder) (n : Std.Usize) (lanes : Std.Usize) :
  Result ((seed_engine.program.Wire × seed_engine.program.Public) ×
    nunatak_cores.circuit.Builder)
  := do
  let (drawn, p) ←
    seed_engine.program.Program.source c.program seed_engine.program.Family.All
      (seed_engine.program.Ring.Z n) lanes
  let f ← seed_engine.program.Form.product drawn drawn (some drawn)
  let (p1, p2) ← seed_engine.program.Program.open p f c.wide 0#usize
  ok ((drawn, p1), { c with program := p2 })

/-- [serac::items::bits]: loop body 0:
    Source: 'serac/src/items.rs' -/
@[rust_loop_body]
def _root_.serac.items.bits_loop.body
  (lanes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : nunatak_cores.circuit.Builder)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec seed_engine.program.Wire))
    ((alloc.vec.Vec seed_engine.program.Wire) × nunatak_cores.circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some _ =>
    let (w, p) ←
      seed_engine.program.Program.source c.program
        seed_engine.program.Family.All seed_engine.program.Ring.Bit lanes
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, { c with program := p }, out1))

/-- [serac::items::bits]: loop 0:
    Source: 'serac/src/items.rs' -/
@[rust_loop]
def _root_.serac.items.bits_loop
  (iter : core.ops.range.Range Std.Usize) (c : nunatak_cores.circuit.Builder)
  (lanes : Std.Usize) (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) ×
    nunatak_cores.circuit.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => items.bits_loop.body lanes iter1 c1 out1)
    (iter, c, out)

/-- [serac::items::bits]:
    Source: 'serac/src/items.rs' -/
@[reducible]
def _root_.serac.items.bits
  (c : nunatak_cores.circuit.Builder) (count : Std.Usize) (lanes : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) ×
    nunatak_cores.circuit.Builder)
  := do
  items.bits_loop { start := 0#usize, «end» := count } c lanes
    (alloc.vec.Vec.new seed_engine.program.Wire)

/-- [serac::items::in_slot]:
    Source: 'serac/src/items.rs' -/
def _root_.serac.items.in_slot
  (count : Std.Usize) (slots : Std.Usize) (s : Std.Usize) :
  Result Std.Usize
  := do
  let i ← count + slots
  let i1 ← i - 1#usize
  let i2 ← i1 - s
  i2 / slots

/-- [serac::items::builder]: loop body 0:
    Source: 'serac/src/items.rs' -/
@[rust_loop_body]
def _root_.serac.items.builder_loop0.body
  (order1 : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (narrow : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done narrow)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        order1 i
    let i2 ← 1#u32 <<< i1
    let narrow1 ← lift (narrow ||| i2)
    ok (cont (iter1, narrow1))

/-- [serac::items::builder]: loop 0:
    Source: 'serac/src/items.rs' -/
@[rust_loop]
def _root_.serac.items.builder_loop0
  (iter : core.ops.range.Range Std.Usize) (order1 : alloc.vec.Vec Std.Usize)
  (narrow : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, narrow1) => items.builder_loop0.body order1 iter1 narrow1)
    (iter, narrow)

/-- [serac::items::builder]: loop body 1:
    Source: 'serac/src/items.rs' -/
@[rust_loop_body]
def _root_.serac.items.builder_loop1.body
  (order1 : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (narrow : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done narrow)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        order1 i
    let i2 ← 1#u32 <<< i1
    let narrow1 ← lift (narrow ||| i2)
    ok (cont (iter1, narrow1))

/-- [serac::items::builder]: loop 1:
    Source: 'serac/src/items.rs' -/
@[rust_loop]
def _root_.serac.items.builder_loop1
  (iter : core.ops.range.Range Std.Usize) (order1 : alloc.vec.Vec Std.Usize)
  (narrow : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, narrow1) => items.builder_loop1.body order1 iter1 narrow1)
    (iter, narrow)

/-- [serac::items::builder]:
    Source: 'serac/src/items.rs' -/
def _root_.serac.items.builder
  (p : profile.Profile) (terms : seed_engine.keys.Terms) (signers : Std.U32)
  (preparers : Std.U32) :
  Result (core.result.Result (nunatak_cores.circuit.Builder × Std.U32)
    seed_engine.Abort)
  := do
  let i ← core.num.U32.count_ones signers
  let i1 ← lift (UScalar.cast .Usize i)
  let sizes : Bool ←
    if i1 = p.t
    then
      do
      let i2 ← core.num.U32.count_ones preparers
      let i3 ← lift (UScalar.cast .Usize i2)
      let i4 ← nunatak_cores.profile.Profile.preparers p.cores
      ok (i3 = i4)
    else ok false
  let b ← profile.Profile.fits p terms
  if b
  then
    let b1 ←
      profile.Kind.Insts.CoreCmpPartialEqKind.eq p.kind profile.Kind.First
    if b1
    then
      if terms.slots > 1#usize
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        if sizes
        then
          let i2 ← lift (~~~ preparers)
          let i3 ← lift (signers &&& i2)
          if i3 != 0#u32
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let i4 ← lift (~~~ signers)
            let i5 ← lift (preparers &&& i4)
            let order1 ← seed_engine.program.members i5
            let v ← seed_engine.program.members signers
            let s := alloc.vec.Vec.deref v
            let order2 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneUsize order1 s
            let i6 ← terms.f + 1#usize
            let narrow ←
              items.builder_loop0 { start := 0#usize, «end» := i6 } order2
                0#u32
            let linear ←
              if terms.slots = 1#usize
              then ok narrow
              else ok preparers
            if p.sealed
            then
              let p1 ←
                sealed.Profile.panels p
                  {
                    preparers,
                    outsiders := 0#u32,
                    wide := preparers,
                    narrow,
                    folds := (terms.slots = 1#usize)
                  } signers
              let program ← seed_engine.program.Program.new terms p1
              let program1 ← sealed.Profile.guard p program signers
              ok (core.result.Result.Ok
                ({ program := program1, wide := preparers }, linear))
            else
              let p1 ←
                seed_engine.program.Program.new terms
                  {
                    preparers,
                    outsiders := 0#u32,
                    wide := preparers,
                    narrow,
                    folds := (terms.slots = 1#usize)
                  }
              ok (core.result.Result.Ok ({ program := p1, wide := preparers },
                linear))
        else ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      if sizes
      then
        let i2 ← lift (~~~ preparers)
        let i3 ← lift (signers &&& i2)
        if i3 != 0#u32
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let i4 ← lift (~~~ signers)
          let i5 ← lift (preparers &&& i4)
          let order1 ← seed_engine.program.members i5
          let v ← seed_engine.program.members signers
          let s := alloc.vec.Vec.deref v
          let order2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneUsize order1 s
          let i6 ← terms.f + 1#usize
          let narrow ←
            items.builder_loop1 { start := 0#usize, «end» := i6 } order2 0#u32
          let linear ←
            if terms.slots = 1#usize
            then ok narrow
            else ok preparers
          if p.sealed
          then
            let p1 ←
              sealed.Profile.panels p
                {
                  preparers,
                  outsiders := 0#u32,
                  wide := preparers,
                  narrow,
                  folds := (terms.slots = 1#usize)
                } signers
            let program ← seed_engine.program.Program.new terms p1
            let program1 ← sealed.Profile.guard p program signers
            ok (core.result.Result.Ok
              ({ program := program1, wide := preparers }, linear))
          else
            let p1 ←
              seed_engine.program.Program.new terms
                {
                  preparers,
                  outsiders := 0#u32,
                  wide := preparers,
                  narrow,
                  folds := (terms.slots = 1#usize)
                }
            ok (core.result.Result.Ok ({ program := p1, wide := preparers },
              linear))
      else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [serac::items::{impl core::ops::drop::Drop for serac::items::Nonce}::drop]:
    Source: 'serac/src/items.rs' -/
def _root_.serac.items.Nonce.Insts.CoreOpsDropDrop.drop
  (self : items.Nonce) : Result items.Nonce := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.share
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.u
  ok { self with share := v, u := v1 }

/-- Trait implementation: [serac::items::{impl core::ops::drop::Drop for serac::items::Nonce}]
    Source: 'serac/src/items.rs' -/
@[reducible]
def _root_.serac.items.Nonce.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Nonce := {
  drop := items.Nonce.Insts.CoreOpsDropDrop.drop
}

/-- [serac::items::{impl core::ops::drop::Drop for serac::items::Kit}::drop]:
    Source: 'serac/src/items.rs' -/
def _root_.serac.items.Kit.Insts.CoreOpsDropDrop.drop
  (self : items.Kit) : Result items.Kit := do
  let i ←
    zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes self.mask
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.products
  let p ←
    Pair.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)
      self.screens
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Pair.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes))
      self.factors
  ok { self with mask := i, products := a, screens := p, factors := v }

/-- [serac::items::{impl core::default::Default for serac::items::Blinds}::default]:
    Source: 'serac/src/items.rs' -/
def _root_.serac.items.Blinds.Insts.CoreDefaultDefault.default : Result items.Blinds := do
  let s ← seed_engine.prime.Six.Insts.CoreDefaultDefault.default
  let k ← seed_engine.k.K.Insts.CoreDefaultDefault.default
  ok (s, k)

/-- Trait implementation: [serac::items::{impl core::default::Default for serac::items::Blinds}]
    Source: 'serac/src/items.rs' -/
@[reducible]
def _root_.serac.items.Blinds.Insts.CoreDefaultDefault : core.default.Default items.Blinds
  := {
  default := items.Blinds.Insts.CoreDefaultDefault.default
}

/-- [serac::items::{impl core::ops::drop::Drop for serac::items::Blinds}::drop]:
    Source: 'serac/src/items.rs' -/
def _root_.serac.items.Blinds.Insts.CoreOpsDropDrop.drop
  (self : items.Blinds) : Result items.Blinds := do
  let (s, k) := self
  let s1 ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes s
  let k1 ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes k
  ok (s1, k1)

/-- Trait implementation: [serac::items::{impl core::ops::drop::Drop for serac::items::Blinds}]
    Source: 'serac/src/items.rs' -/
@[reducible]
def _root_.serac.items.Blinds.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Blinds := {
  drop := items.Blinds.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [serac::items::{impl core::ops::drop::Drop for serac::items::Kit}]
    Source: 'serac/src/items.rs' -/
@[reducible]
def _root_.serac.items.Kit.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Kit := {
  drop := items.Kit.Insts.CoreOpsDropDrop.drop
}

end serac
