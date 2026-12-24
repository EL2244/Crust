-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.AllocSrcVecMod
import Rust.Serac.Funs.Key
import Rust.Serac.Funs.Noise
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Rule
import Rust.Serac.Funs.View
import Rust.Serac.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::attempts::STACK]
    Source: 'serac/src/attempts.rs' -/
@[global_simps, irreducible]
def _root_.serac.attempts.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [serac::attempts::SIXTEENTH]
    Source: 'serac/src/attempts.rs' -/
@[global_simps, irreducible] def _root_.serac.attempts.SIXTEENTH : Std.U32 := 7856641#u32

/-- [serac::attempts::{impl core::ops::drop::Drop for serac::attempts::Block}::drop]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Block.Insts.CoreOpsDropDrop.drop
  (self : attempts.Block) : Result attempts.Block := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.points
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.bits
  ok { self with points := v, bits := v1 }

/-- Trait implementation: [serac::attempts::{impl core::ops::drop::Drop for serac::attempts::Block}]
    Source: 'serac/src/attempts.rs' -/
@[reducible]
def _root_.serac.attempts.Block.Insts.CoreOpsDropDrop : core.ops.drop.Drop attempts.Block
  := {
  drop := attempts.Block.Insts.CoreOpsDropDrop.drop
}

/-- [serac::attempts::{impl core::ops::drop::Drop for serac::attempts::Attempt}::drop]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Attempt.Insts.CoreOpsDropDrop.drop
  (self : attempts.Attempt) : Result attempts.Attempt := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.w
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.y
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Pair.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes))
      self.zeta
  let p ←
    Pair.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.shown
  ok { self with w := v, y := v1, zeta := v2, shown := p }

/-- Trait implementation: [serac::attempts::{impl core::ops::drop::Drop for serac::attempts::Attempt}]
    Source: 'serac/src/attempts.rs' -/
@[reducible]
def _root_.serac.attempts.Attempt.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  attempts.Attempt := {
  drop := attempts.Attempt.Insts.CoreOpsDropDrop.drop
}

/-- [serac::attempts::origins]: loop body 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.origins_loop0_loop0.body
  (names : Slice (alloc.vec.Vec (Option order.Name))) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (new : Std.Usize) (old : Std.Usize)
  (items1 : alloc.vec.Vec nunatak_cores.layout.Origin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × (alloc.vec.Vec nunatak_cores.layout.Origin)) (Std.Usize × Std.Usize ×
    (alloc.vec.Vec nunatak_cores.layout.Origin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (new, old, items1))
  | some part =>
    let v ← Slice.index_usize names k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        order.Name)) v part
    let b := core.option.Option.is_some o1
    if b
    then
      let items2 ←
        alloc.vec.Vec.push items1 (nunatak_cores.layout.Origin.Carried old old)
      let old1 ← old + 1#usize
      ok (cont (iter1, new, old1, items2))
    else
      let items2 ←
        alloc.vec.Vec.push items1 (nunatak_cores.layout.Origin.New new)
      let new1 ← new + 1#usize
      ok (cont (iter1, new1, old, items2))

/-- [serac::attempts::origins]: loop 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.origins_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (names : Slice (alloc.vec.Vec (Option order.Name))) (new : Std.Usize)
  (old : Std.Usize) (k : Std.Usize)
  (items1 : alloc.vec.Vec nunatak_cores.layout.Origin) :
  Result (Std.Usize × Std.Usize × (alloc.vec.Vec nunatak_cores.layout.Origin))
  := do
  loop
    (fun (iter1, new1, old1, items2) => attempts.origins_loop0_loop0.body names
      k iter1 new1 old1 items2)
    (iter, new, old, items1)

/-- [serac::attempts::origins]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.origins_loop0.body
  (names : Slice (alloc.vec.Vec (Option order.Name))) (stages : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin))
  (new : Std.Usize) (old : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec nunatak_cores.layout.Origin)) × Std.Usize × Std.Usize)
    ((alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin)) × Std.Usize ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («from», new, old))
  | some k =>
    let y ←
      lift (Std.Array.to_slice
        (Array.make 1#usize [ nunatak_cores.layout.Origin.Carried k k ] : Array
        nunatak_cores.layout.Origin 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let i ← 1#usize + stages
    let (new1, old1, items1) ←
      attempts.origins_loop0_loop0 { start := 1#usize, «end» := i } names new
        old k ret
    let from1 ← alloc.vec.Vec.push «from» items1
    ok (cont (iter1, from1, new1, old1))

/-- [serac::attempts::origins]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.origins_loop0
  (iter : core.ops.range.Range Std.Usize)
  (names : Slice (alloc.vec.Vec (Option order.Name))) (stages : Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin))
  (new : Std.Usize) (old : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin)) ×
    Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, from1, new1, old1) => attempts.origins_loop0.body names stages
      iter1 from1 new1 old1)
    (iter, «from», new, old)

/-- [serac::attempts::origins]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.origins
  (names : Slice (alloc.vec.Vec (Option order.Name))) (stages : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin)) ×
    Std.Usize × Std.Usize)
  := do
  let i := Slice.len names
  attempts.origins_loop0 { start := 0#usize, «end» := i } names stages
    (alloc.vec.Vec.new (alloc.vec.Vec nunatak_cores.layout.Origin)) 0#usize
    0#usize

/-- [serac::attempts::fresh]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.fresh
  (b : nunatak_cores.circuit.Builder) (c : nunatak_cores.profile.Profile)
  (roles : nunatak_cores.profile.Roles) (new : Std.Usize) (s : Std.Usize) :
  Result ((Option nunatak_cores.layout.Fresh) × nunatak_cores.circuit.Builder)
  := do
  if new > 0#usize
  then
    let (f, b1) ← nunatak_cores.layout.fresh b c roles new false s
    ok (some f, b1)
  else ok (none, b)

/-- [serac::attempts::inputs]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.inputs_loop0.body
  (old : Std.Usize) (a : Array Std.Usize 2#usize)
  (iter : core.ops.range.Range Std.Usize) (b : nunatak_cores.circuit.Builder)
  (a1 : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (Array (alloc.vec.Vec
    seed_engine.program.Wire) 2#usize)) (nunatak_cores.circuit.Builder × (Array
    (alloc.vec.Vec seed_engine.program.Wire) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (b, a1))
  | some _ =>
    let (v, index_mut_back) ← Array.index_mut_usize a1 1#usize
    let i ← Array.index_usize a 1#usize
    let i1 ← old * i
    let (w, p) ←
      seed_engine.program.Program.given b.program seed_engine.program.Ring.Bit
        i1 0#usize 0#u32
    let v1 ← alloc.vec.Vec.push v w
    let a2 := index_mut_back v1
    ok (cont (iter1, { b with program := p }, a2))

/-- [serac::attempts::inputs]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.inputs_loop0
  (iter : core.ops.range.Range Std.Usize) (b : nunatak_cores.circuit.Builder)
  (old : Std.Usize) (a : Array Std.Usize 2#usize)
  (a1 : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize) :
  Result (nunatak_cores.circuit.Builder × (Array (alloc.vec.Vec
    seed_engine.program.Wire) 2#usize))
  := do
  loop
    (fun (iter1, b1, a2) => attempts.inputs_loop0.body old a iter1 b1 a2)
    (iter, b, a1)

/-- [serac::attempts::inputs]: loop body 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.inputs_loop1.body
  (i : Std.Usize) (count : Std.Usize) (a : Array Std.Usize 2#usize)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (b : nunatak_cores.circuit.Builder)
  (v : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec seed_engine.program.Wire))
    (nunatak_cores.circuit.Builder × (alloc.vec.Vec seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (b, v))
  | some i1 =>
    let i2 ← count * i
    let i3 ← Array.index_usize a 1#usize
    let lanes ← i2 * i3
    let i4 ← i1 / 4#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i4
    let (w, p) ←
      seed_engine.program.Program.source b.program
        (seed_engine.program.Family.Known i5 0#u32)
        seed_engine.program.Ring.Bit lanes
    let v1 ← alloc.vec.Vec.push v w
    ok (cont (iter1, { b with program := p }, v1))

/-- [serac::attempts::inputs]: loop 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.inputs_loop1
  (iter : core.ops.range.Range Std.Usize) (b : nunatak_cores.circuit.Builder)
  (i : Std.Usize) (count : Std.Usize) (a : Array Std.Usize 2#usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (all : alloc.vec.Vec Std.Usize)
  :
  Result (nunatak_cores.circuit.Builder × (alloc.vec.Vec
    seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, b1, v1) => attempts.inputs_loop1.body i count a all iter1 b1
      v1)
    (iter, b, v)

/-- [serac::attempts::inputs]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.inputs
  (b : nunatak_cores.circuit.Builder) (c : nunatak_cores.profile.Profile)
  (roles : nunatak_cores.profile.Roles) (count : Std.Usize) (new : Std.Usize)
  (old : Std.Usize) (s : Std.Usize) :
  Result (nunatak_cores.layout.Slot × nunatak_cores.circuit.Builder)
  := do
  let l ← nunatak_cores.layout.Slot.new c s
  let all ← seed_engine.program.members roles.signers
  let p ← seed_engine.program.Program.turn_to b.program s
  let (o, b1) ← attempts.fresh { b with program := p } c roles new s
  let (c1, i) ←
    if old > 0#usize
    then
      do
      let i1 ← 4#usize + c.middle
      let i2 ← c.middle / 2#usize
      let i3 ← i1 + i2
      ok (c, i3)
    else ok (c, 0#usize)
  let (b2, a) ←
    attempts.inputs_loop0 { start := 0#usize, «end» := i } b1 old l.counts
      l.carried
  let i1 ← c1.f + 1#usize
  let i2 ← 4#usize * i1
  let (b3, v) ←
    attempts.inputs_loop1 { start := 0#usize, «end» := i2 } b2 c1.stages count
      l.counts l.dithers all
  ok ({ l with blocks := o, carried := a, dithers := v }, b3)

/-- [serac::attempts::above]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.above_loop.body
  (l : nunatak_cores.layout.Slot) (iter : core.ops.range.Range Std.Usize)
  (b : nunatak_cores.circuit.Builder) (last : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × Std.Usize) (Std.Usize ×
    nunatak_cores.circuit.Builder × nunatak_cores.layout.Slot))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (last, b, l))
  | some e =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) l.w e
    let p ← seed_engine.program.Program.output b.program w
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) l.w e
    let i ←
      nunatak_cores.circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.ready
        { b with program := p } w1
    let i1 ← i + 1#usize
    let last1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize last i1
    ok (cont (iter1, { b with program := p }, last1))

/-- [serac::attempts::above]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.above_loop
  (iter : core.ops.range.Range Std.Usize) (b : nunatak_cores.circuit.Builder)
  (l : nunatak_cores.layout.Slot) (last : Std.Usize) :
  Result (Std.Usize × nunatak_cores.circuit.Builder ×
    nunatak_cores.layout.Slot)
  := do
  loop
    (fun (iter1, b1, last1) => attempts.above_loop.body l iter1 b1 last1)
    (iter, b, last)

/-- [serac::attempts::above]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.above
  (b : nunatak_cores.circuit.Builder) (c : nunatak_cores.profile.Profile)
  («from» : Slice (alloc.vec.Vec nunatak_cores.layout.Origin))
  (l : nunatak_cores.layout.Slot) (round : Std.Usize) :
  Result (Std.Usize × nunatak_cores.circuit.Builder ×
    nunatak_cores.layout.Slot)
  := do
  let (b1, l1) ← nunatak_cores.layout.top b c «from» l round
  attempts.above_loop { start := 0#usize, «end» := 4#usize } b1 l1 0#usize

/-- [serac::attempts::tagged]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.tagged_loop.body
  (count : Std.Usize) (last : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (b : nunatak_cores.circuit.Builder)
  (tags : alloc.vec.Vec nunatak_cores.layout.Tags) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec nunatak_cores.layout.Tags))
    ((alloc.vec.Vec nunatak_cores.layout.Tags) ×
    nunatak_cores.circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tags, b))
  | some v =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        v
    let (residues, p) ←
      seed_engine.program.Program.loose b.program seed_engine.program.Ring.F
        count i b.wide last
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        v
    let (p1, p2) ←
      seed_engine.program.Program.loose p seed_engine.program.Ring.K count i1
        b.wide last
    let tags1 ←
      alloc.vec.Vec.push tags ({ residues, bits := p1 } :
        nunatak_cores.layout.Tags)
    ok (cont (iter1, { b with program := p2 }, tags1))

/-- [serac::attempts::tagged]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.tagged_loop
  (iter : core.ops.range.Range Std.Usize) (b : nunatak_cores.circuit.Builder)
  (count : Std.Usize) (last : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (tags : alloc.vec.Vec nunatak_cores.layout.Tags) :
  Result ((alloc.vec.Vec nunatak_cores.layout.Tags) ×
    nunatak_cores.circuit.Builder)
  := do
  loop
    (fun (iter1, b1, tags1) => attempts.tagged_loop.body count last all iter1
      b1 tags1)
    (iter, b, tags)

/-- [serac::attempts::tagged]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.tagged
  (b : nunatak_cores.circuit.Builder) (p : profile.Profile) (signers : Std.U32)
  (count : Std.Usize) (last : Std.Usize) :
  Result ((alloc.vec.Vec nunatak_cores.layout.Tags) ×
    nunatak_cores.circuit.Builder)
  := do
  let all ← seed_engine.program.members signers
  let b1 ← profile.Kind.Insts.CoreCmpPartialEqKind.eq p.kind profile.Kind.First
  let i ← if b1
          then ok p.t
          else ok 0#usize
  attempts.tagged_loop { start := 0#usize, «end» := i } b count last all
    (alloc.vec.Vec.new nunatak_cores.layout.Tags)

/-- [serac::attempts::{serac::attempts::Layout}::new]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Layout.impl.new_loop0.body
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (count : Std.Usize)
  (roles : nunatak_cores.profile.Roles) (new : Std.Usize) (old : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (b1 : nunatak_cores.circuit.Builder)
  (slots : alloc.vec.Vec nunatak_cores.layout.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec nunatak_cores.layout.Slot))
    (nunatak_cores.circuit.Builder × (alloc.vec.Vec
    nunatak_cores.layout.Slot)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (b1, slots))
  | some s =>
    let (s1, b2) ←
      attempts.inputs b1
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } roles count new old s
    let slots1 ← alloc.vec.Vec.push slots s1
    ok (cont (iter1, b2, slots1))

/-- [serac::attempts::{serac::attempts::Layout}::new]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Layout.impl.new_loop0
  (iter : core.ops.range.Range Std.Usize) (f : nunatak_cores.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (count : Std.Usize) (roles : nunatak_cores.profile.Roles) (new : Std.Usize)
  (old : Std.Usize) (b1 : nunatak_cores.circuit.Builder)
  (slots : alloc.vec.Vec nunatak_cores.layout.Slot) :
  Result (nunatak_cores.circuit.Builder × (alloc.vec.Vec
    nunatak_cores.layout.Slot))
  := do
  loop
    (fun (iter1, b2, slots1) => attempts.Layout.impl.new_loop0.body f i i1 i2
      i3 i4 i5 i6 a i7 i8 b count roles new old iter1 b2 slots1)
    (iter, b1, slots)

/-- [serac::attempts::{serac::attempts::Layout}::new]: loop body 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Layout.impl.new_loop1.body
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool)
  («from» : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin))
  (round : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (b1 : nunatak_cores.circuit.Builder)
  (slots : alloc.vec.Vec nunatak_cores.layout.Slot) (last : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec nunatak_cores.layout.Slot) ×
    Std.Usize) (nunatak_cores.circuit.Builder × (alloc.vec.Vec
    nunatak_cores.layout.Slot) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (b1, slots, last))
  | some s =>
    let p ← seed_engine.program.Program.turn_to b1.program s
    let s1 := alloc.vec.Vec.deref «from»
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Slot) slots s
    let (i9, b2, s3) ←
      attempts.above { b1 with program := p }
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } s1 s2 round
    let last1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize last i9
    let slots1 := index_mut_back s3
    ok (cont (iter1, b2, slots1, last1))

/-- [serac::attempts::{serac::attempts::Layout}::new]: loop 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Layout.impl.new_loop1
  (iter : core.ops.range.Range Std.Usize) (f : nunatak_cores.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  («from» : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin))
  (b1 : nunatak_cores.circuit.Builder)
  (slots : alloc.vec.Vec nunatak_cores.layout.Slot) (round : Std.Usize)
  (last : Std.Usize) :
  Result (nunatak_cores.circuit.Builder × (alloc.vec.Vec
    nunatak_cores.layout.Slot) × Std.Usize)
  := do
  loop
    (fun (iter1, b2, slots1, last1) => attempts.Layout.impl.new_loop1.body f i
      i1 i2 i3 i4 i5 i6 a i7 i8 b «from» round iter1 b2 slots1 last1)
    (iter, b1, slots, last)

/-- [serac::attempts::{serac::attempts::Layout}::new]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Layout.impl.new
  (p : profile.Profile) (terms : seed_engine.keys.Terms)
  (t : (Std.U32 × Std.U32 × Std.Usize))
  (names : Slice (alloc.vec.Vec (Option order.Name))) :
  Result (core.result.Result (attempts.Layout × seed_engine.program.Plan)
    seed_engine.Abort)
  := do
  let (signers, preparers, turn) := t
  let count := Slice.len names
  let o ← profile.Profile.roles p signers preparers turn
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some roles =>
    let b ← profile.Profile.valid p
    if b
    then
      let b1 ← profile.Profile.fits p terms
      if b1
      then
        if count = 0#usize
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let t1 ← attempts.origins names p.cores.stages
          let i ← p.cores.f + 1#usize
          let narrow ← nunatak_cores.profile.Roles.panel roles i p.cores.f
          let («from», new, old) := t1
          let parties ←
            sealed.Profile.panels p
              {
                preparers,
                outsiders := 0#u32,
                wide := preparers,
                narrow,
                folds := (p.cores.slots = 1#usize)
              } signers
          let p1 ← seed_engine.program.Program.new terms parties
          let p2 ← sealed.Profile.guard p p1 signers
          let (b2, slots) ←
            attempts.Layout.impl.new_loop0
              { start := 0#usize, «end» := p.cores.slots } p.cores.form
              p.cores.n p.cores.f p.cores.stages p.cores.nonce_digits
              p.cores.block_digits p.cores.middle p.cores.cell_bits
              p.cores.masks p.cores.slots p.cores.approvers p.cores.sealed
              count roles new old { program := p2, wide := preparers }
              (alloc.vec.Vec.new nunatak_cores.layout.Slot)
          let i1 ← p.cores.cell_bits - 5#usize
          let i2 ← 1#u32 <<< i1
          let i3 ← lift (UScalar.cast .U32 p.t)
          let i4 ← i3 / 2#u32
          let offset ← i2 + i4
          let i5 ← p.cores.middle + 4#usize
          let i6 ← lift (UScalar.cast_fromBool .Usize (new > 0#usize))
          let round ← 1#usize + i6
          let i7 ← count * profile.CORE
          let (difference, p3) ←
            seed_engine.program.Program.cut b2.program signers i7
              {
                group := profile.CORE,
                bits := p.cores.cell_bits,
                kept := i5,
                offset
              } round
          let last ← round + 1#usize
          let (b3, slots1, last1) ←
            attempts.Layout.impl.new_loop1
              { start := 0#usize, «end» := p.cores.slots } p.cores.form
              p.cores.n p.cores.f p.cores.stages p.cores.nonce_digits
              p.cores.block_digits p.cores.middle p.cores.cell_bits
              p.cores.masks p.cores.slots p.cores.approvers p.cores.sealed
              «from» { b2 with program := p3 } slots round last
          let p4 ← seed_engine.program.Program.turn_to b3.program 0#usize
          let (tags, b4) ←
            attempts.tagged { b3 with program := p4 } p signers count last1
          let r ← seed_engine.program.Program.finish b4.program
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (core.result.Result.Ok
              ({ signers, «from», new, slots := slots1, difference, tags },
              val))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (attempts.Layout × seed_engine.program.Plan)
              (core.convert.FromSame seed_engine.Abort) residual
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [serac::attempts::rank_of]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.rank_of
  (signers : Std.U32) (me : Std.Usize) : Result (Option Std.Usize) := do
  let i ← signers >>> me
  let i1 ← lift (i &&& 1#u32)
  if i1 = 1#u32
  then
    let i2 ← 1#u32 <<< me
    let i3 ← i2 - 1#u32
    let i4 ← lift (signers &&& i3)
    let i5 ← core.num.U32.count_ones i4
    let i6 ← lift (UScalar.cast .Usize i5)
    ok (some i6)
  else ok none

/-- [serac::attempts::of_kind]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.of_kind_loop.body
  (items1 : Slice pool.Held) (places : Slice Std.Usize) (blocks : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize places i
    let h ← Slice.index_usize items1 i1
    let b : Bool ←
      match h.item with
      | pool.Item.Block _ => ok true
      | pool.Item.Nonce _ _ => ok false
    if b = blocks
    then
      let i2 ← Slice.index_usize places i
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [serac::attempts::of_kind]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.of_kind_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice pool.Held)
  (places : Slice Std.Usize) (blocks : Bool) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => attempts.of_kind_loop.body items1 places blocks iter1
      out1)
    (iter, out)

/-- [serac::attempts::of_kind]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.of_kind
  (items1 : Slice pool.Held) (places : Slice Std.Usize) (blocks : Bool) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len places
  attempts.of_kind_loop { start := 0#usize, «end» := i } items1 places blocks
    (alloc.vec.Vec.new Std.Usize)

/-- [serac::attempts::room]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.room_loop.body
  (plan : seed_engine.program.Plan) (wires : Slice seed_engine.program.Wire)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) out
    let w ← Slice.index_usize wires i
    let i1 ← seed_engine.program.Plan.count plan w
    let i2 ← core.num.Usize.div_ceil i1 64#usize
    let i3 ← m * i2
    let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
    let v2 ← alloc.vec.Vec.push v v1
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [serac::attempts::room]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.room_loop
  (iter : core.ops.range.Range Std.Usize) (plan : seed_engine.program.Plan)
  (wires : Slice seed_engine.program.Wire) (m : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, out1) => attempts.room_loop.body plan wires m iter1 out1)
    (iter, out)

/-- [serac::attempts::room]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.room
  (plan : seed_engine.program.Plan) (wires : Slice seed_engine.program.Wire)
  (m : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U64))
  let i := Slice.len wires
  attempts.room_loop { start := 0#usize, «end» := i } plan wires m out

/-- [serac::attempts::gathered]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.gathered_loop.body
  (l : nunatak_cores.layout.Slot) (all : Slice (alloc.vec.Vec Std.U64))
  (x : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64))) (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some b =>
    let (v, index_mut_back) ← Slice.index_mut_usize parts b
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← Array.index_usize l.counts 1#usize
    let i1 ← x * i
    let v1 ← Slice.index_usize all b
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← Array.index_usize l.runs 1#usize
    let s2 ← nunatak_cores.values.gather_bits s i1 s1 0#usize m v2
    let v3 := deref_mut_back s2
    let s3 := index_mut_back v3
    ok (cont (iter1, s3))

/-- [serac::attempts::gathered]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.gathered_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U64)) (l : nunatak_cores.layout.Slot)
  (all : Slice (alloc.vec.Vec Std.U64)) (x : Std.Usize) (m : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, parts1) => attempts.gathered_loop.body l all x m iter1 parts1)
    (iter, parts)

/-- [serac::attempts::gathered]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.gathered
  (parts : Slice (alloc.vec.Vec Std.U64)) (l : nunatak_cores.layout.Slot)
  (all : Slice (alloc.vec.Vec Std.U64)) (x : Std.Usize) (m : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len all
  attempts.gathered_loop { start := 0#usize, «end» := i } parts l all x m

/-- [serac::attempts::copied]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.copied_loop.body
  (slots : Slice nunatak_cores.layout.Slot) (x : Std.Usize) (m : Std.Usize)
  (block : attempts.Block) (iter : core.ops.range.Range Std.Usize)
  (bits : Slice (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))))) ((Slice
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) ×
    attempts.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bits, block))
  | some s =>
    let (z, index_mut_back) ← Slice.index_mut_usize bits s
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) z
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 ← Slice.index_usize slots s
    let s3 := alloc.vec.Vec.deref block.bits
    let s4 ← attempts.gathered s1 s2 s3 x m
    let v1 := deref_mut_back1 s4
    let z1 := deref_mut_back v1
    let s5 := index_mut_back z1
    ok (cont (iter1, s5))

/-- [serac::attempts::copied]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.copied_loop
  (iter : core.ops.range.Range Std.Usize)
  (slots : Slice nunatak_cores.layout.Slot) (x : Std.Usize) (m : Std.Usize)
  (bits : Slice (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  (block : attempts.Block) :
  Result ((Slice (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) ×
    attempts.Block)
  := do
  loop
    (fun (iter1, bits1) => attempts.copied_loop.body slots x m block iter1
      bits1)
    (iter, bits)

/-- [serac::attempts::copied]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.copied
  (slots : Slice nunatak_cores.layout.Slot) (item : pool.Item) (x : Std.Usize)
  (m : Std.Usize)
  (bits : Slice (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  («to» : Slice Std.U32) :
  Result ((Slice (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) ×
    (Slice Std.U32))
  := do
  match item with
  | pool.Item.Block block =>
    let i := Slice.len slots
    let (bits1, block1) ←
      attempts.copied_loop { start := 0#usize, «end» := i } slots x m bits
        block
    let s := alloc.vec.Vec.deref block1.points
    let to1 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 «to» s
    ok (bits1, to1)
  | pool.Item.Nonce _ _ => ok (bits, «to»)

/-- [serac::attempts::taken]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.taken_loop0.body
  (v : alloc.vec.Vec nunatak_cores.layout.Slot)
  (plan : seed_engine.program.Plan) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))))
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Slot) v s
    let v1 ← Array.index_usize s1.carried 1#usize
    let s2 := alloc.vec.Vec.deref v1
    let z ← attempts.room plan s2 m
    let bits1 ← alloc.vec.Vec.push bits z
    ok (cont (iter1, bits1))

/-- [serac::attempts::taken]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.taken_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec nunatak_cores.layout.Slot)
  (plan : seed_engine.program.Plan) (m : Std.Usize)
  (bits : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))))
  := do
  loop
    (fun (iter1, bits1) => attempts.taken_loop0.body v plan m iter1 bits1)
    (iter, bits)

/-- [serac::attempts::taken]: loop body 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.taken_loop1.body
  (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin))
  (v1 : alloc.vec.Vec nunatak_cores.layout.Slot) (items1 : Slice pool.Held)
  (blocks : Slice Std.Usize) (m : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)))) (core1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core1, bits))
  | some i1 =>
    let i2 ← i1 / i
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        nunatak_cores.layout.Origin)) v i2
    let i3 ← i1 % i
    let i4 ← 1#usize + i3
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Origin) v2 i4
    match o1 with
    | nunatak_cores.layout.Origin.New _ => ok (cont (iter1, bits, core1))
    | nunatak_cores.layout.Origin.Carried x _ =>
      let s := alloc.vec.Vec.deref v1
      let i5 ← Slice.index_usize blocks x
      let h ← Slice.index_usize items1 i5
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bits)
      let (v3, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) core1
      let i6 ← i1 * n
      let i7 ← i1 + 1#usize
      let i8 ← i7 * n
      let (s2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v3 { start := i6, «end» := i8 }
      let (s3, s4) ← attempts.copied s h.item x m s1 s2
      let v4 := index_mut_back s4
      let core2 := deref_mut_back1 v4
      let bits1 := deref_mut_back s3
      ok (cont (iter1, bits1, core2))

/-- [serac::attempts::taken]: loop 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.taken_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin))
  (v1 : alloc.vec.Vec nunatak_cores.layout.Slot) (items1 : Slice pool.Held)
  (blocks : Slice Std.Usize) (m : Std.Usize) (n : Std.Usize)
  (bits : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)))) (core1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))))
  := do
  loop
    (fun (iter1, bits1, core2) => attempts.taken_loop1.body i v v1 items1
      blocks m n iter1 bits1 core2)
    (iter, bits, core1)

/-- [serac::attempts::taken]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.taken
  (c : nunatak_cores.profile.Profile) (layout : attempts.Layout)
  (plan : seed_engine.program.Plan) (items1 : Slice pool.Held)
  (blocks : Slice Std.Usize) (m : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))))
  := do
  let count := alloc.vec.Vec.len layout.from
  let n ← nunatak_cores.profile.Profile.block c
  let i ← count * profile.CORE
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let core1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := alloc.vec.Vec.len layout.slots
  let bits ←
    attempts.taken_loop0 { start := 0#usize, «end» := i1 } layout.slots plan m
      (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
      Std.U64))))
  let i2 ← count * c.stages
  attempts.taken_loop1 { start := 0#usize, «end» := i2 } c.stages layout.from
    layout.slots items1 blocks m n bits core1

/-- [serac::attempts::seed]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.seed
  (share : key.Share) (limits : view.Limits) (fresh : Array Std.U8 48#usize)
  (rid : Array Std.U8 64#usize) (k : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← lift (UScalar.cast .U8 share.me)
  if share.group.profile.sealed
  then
    let i1 ← rule.NOISE
    let b ← view.Limits.holds limits i1
    if b
    then sealed.Share.seed share rid k
    else
      let i2 ← rule.NOISE
      let b1 ← view.Limits.holds limits i2
      if b1
      then
        let s ← lift (Array.to_slice fresh)
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
        let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
        let s3 ← lift (Array.to_slice rid)
        let i3 ← lift (UScalar.cast .U8 k)
        let s4 ← lift (Array.to_slice (Array.make 1#usize [ i3 ]))
        let s5 ←
          lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
        seed_engine.hash.digest (Rust.toStr "serac/noise") s5
      else
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
        let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
        let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
        seed_engine.hash.digest (Rust.toStr "serac/noise") s2
  else
    let i1 ← rule.NOISE
    let b ← view.Limits.holds limits i1
    if b
    then
      let s ← lift (Array.to_slice fresh)
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
      let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
      let s3 ← lift (Array.to_slice rid)
      let i2 ← lift (UScalar.cast .U8 k)
      let s4 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
      let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
      seed_engine.hash.digest (Rust.toStr "serac/noise") s5
    else
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
      seed_engine.hash.digest (Rust.toStr "serac/noise") s2

/-- [serac::attempts::noised]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.noised
  (noise1 : noise.Noise) (seed : Array Std.U8 64#usize) (item : pool.Item)
  (y : alloc.vec.Vec Std.U32) (low : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  match item with
  | pool.Item.Block _ => ok (y, low)
  | pool.Item.Nonce nonce _ =>
    let s := alloc.vec.Vec.deref nonce.share
    noise.Noise.draw noise1 seed s y low

/-- [serac::attempts::noises]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.noises_loop.body
  (share : key.Share) (noise1 : noise.Noise) (limits : view.Limits)
  (fresh : Array Std.U8 48#usize) (rid : Array Std.U8 64#usize)
  (items1 : Slice pool.Held) (nonces1 : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (low : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
    ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (y, low))
  | some k =>
    let seed ← attempts.seed share limits fresh rid k
    let i ← Slice.index_usize nonces1 k
    let h ← Slice.index_usize items1 i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) y
    let (v1, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) low
    let (v2, v3) ← attempts.noised noise1 seed h.item v v1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) seed
    let low1 := deref_mut_back1 v3
    let y1 := deref_mut_back v2
    ok (cont (iter1, y1, low1))

/-- [serac::attempts::noises]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.noises_loop
  (iter : core.ops.range.Range Std.Usize) (share : key.Share)
  (noise1 : noise.Noise) (limits : view.Limits) (fresh : Array Std.U8 48#usize)
  (rid : Array Std.U8 64#usize) (items1 : Slice pool.Held)
  (nonces1 : Slice Std.Usize) (y : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (low : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, y1, low1) => attempts.noises_loop.body share noise1 limits
      fresh rid items1 nonces1 iter1 y1 low1)
    (iter, y, low)

/-- [serac::attempts::noises]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.noises
  (share : key.Share) (noise1 : noise.Noise) (limits : view.Limits)
  (fresh : Array Std.U8 48#usize) (rid : Array Std.U8 64#usize)
  (items1 : Slice pool.Held) (nonces1 : Slice Std.Usize) (count : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let i ← count * profile.NONCE
  let v := alloc.vec.Vec.with_capacity Std.U32 i
  let y ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← count * profile.CORE
  let v1 := alloc.vec.Vec.with_capacity Std.U32 i1
  let low ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  attempts.noises_loop { start := 0#usize, «end» := count } share noise1 limits
    fresh rid items1 nonces1 y low

/-- [serac::attempts::dealt]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.dealt
  (run : seed_engine.run.Run) (c : nunatak_cores.profile.Profile)
  (l : nunatak_cores.layout.Slot) (sums : Slice Std.U32) :
  Result (seed_engine.run.Run × (Slice Std.U32))
  := do
  match l.blocks with
  | none => ok (run, sums)
  | some new =>
    let run1 ← nunatak_cores.batch.deal run new
    let i ← nunatak_cores.profile.Profile.block c
    let v ← Array.index_usize l.runs 1#usize
    let v1 ← Array.index_usize l.runs 1#usize
    let z ← nunatak_cores.batch.summed run1 c new v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v2
    let sums1 ← nunatak_cores.values.scatter core.marker.CopyU32 sums i v s
    ok (run1, sums1)

/-- [serac::attempts::carry]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.carry_loop.body
  (wires : Slice seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (bits : Slice (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (Slice (alloc.vec.Vec Std.U64))) (seed_engine.run.Run × (Slice
    (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (run, bits))
  | some i =>
    let w ← Slice.index_usize wires i
    let (v, index_mut_back) ← Slice.index_mut_usize bits i
    let (v1, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v
    let run1 ← seed_engine.run.Run.give_bits run w v1
    let s := index_mut_back v2
    ok (cont (iter1, run1, s))

/-- [serac::attempts::carry]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.carry_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (wires : Slice seed_engine.program.Wire)
  (bits : Slice (alloc.vec.Vec Std.U64)) :
  Result (seed_engine.run.Run × (Slice (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, run1, bits1) => attempts.carry_loop.body wires iter1 run1
      bits1)
    (iter, run, bits)

/-- [serac::attempts::carry]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.carry
  (run : seed_engine.run.Run) (wires : Slice seed_engine.program.Wire)
  (bits : Slice (alloc.vec.Vec Std.U64)) :
  Result (seed_engine.run.Run × (Slice (alloc.vec.Vec Std.U64)))
  := do
  let i := Slice.len wires
  attempts.carry_loop { start := 0#usize, «end» := i } run wires bits

/-- [serac::attempts::elements]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.elements_loop.body
  (second : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec seed_engine.fq.F))) (zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes)) out
    let a := Array.repeat 256#usize 0#u32
    let a1 := Array.repeat 5#usize a
    let s1 ← lift (Array.to_slice a1)
    let s2 ← lift (Array.to_slice second)
    let f ← nunatak_cores.key.slot s1 s2 s
    let v1 ← alloc.vec.Vec.push v f
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [serac::attempts::elements]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.elements_loop
  (iter : core.ops.range.Range Std.Usize)
  (second : Array (Array Std.U32 256#usize) 6#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F))
  := do
  loop
    (fun (iter1, out1) => attempts.elements_loop.body second iter1 out1)
    (iter, out)

/-- [serac::attempts::elements]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.elements
  (points : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F))
  := do
  let a := Array.repeat 256#usize 0#u32
  let second := Array.repeat 6#usize a
  let v := alloc.vec.Vec.with_capacity seed_engine.fq.F nunatak_cores.key.SLOTS
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes))
      v
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut second)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 points
  let s3 := as_flattened_mut_back s2
  let second1 := to_slice_mut_back s3
  let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut second1)
  let s5 ← mldsa.ring.vector_ntt s4 6#usize
  let second2 := to_slice_mut_back1 s5
  let out1 ←
    attempts.elements_loop
      { start := 0#usize, «end» := nunatak_cores.key.SLOTS } second2 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) second2
  ok out1

/-- [serac::attempts::residue_tags]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.residue_tags_loop0.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.fq.F))) (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some _ =>
    let v := alloc.vec.Vec.with_capacity seed_engine.fq.F count
    let forms1 ← alloc.vec.Vec.push forms v
    ok (cont (iter1, forms1))

/-- [serac::attempts::residue_tags]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.residue_tags_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
  := do
  loop
    (fun (iter1, forms1) => attempts.residue_tags_loop0.body count iter1
      forms1)
    (iter, forms)

/-- [serac::attempts::residue_tags]: loop body 2:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.residue_tags_loop1_loop0.body
  (keys : Slice seed_engine.fq.F) (signers : Slice Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F))
  (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.fq.F))) (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some v =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec seed_engine.fq.F)) forms v
    let i ← Slice.index_usize signers v
    let i1 ← nunatak_cores.key.SLOTS * i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.fq.F) keys
        { start := i1 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice seed_engine.fq.F) s
        { «end» := nunatak_cores.key.SLOTS }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes)) all
    let s2 := alloc.vec.Vec.deref v2
    let f ← seed_engine.fq.F.dot s1 s2
    let v3 ← alloc.vec.Vec.push v1 f
    let forms1 := index_mut_back v3
    ok (cont (iter1, forms1))

/-- [serac::attempts::residue_tags]: loop 2:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.residue_tags_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (keys : Slice seed_engine.fq.F)
  (signers : Slice Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
  (all : zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
  := do
  loop
    (fun (iter1, forms1) => attempts.residue_tags_loop1_loop0.body keys signers
      all iter1 forms1)
    (iter, forms)

/-- [serac::attempts::residue_tags]: loop body 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.residue_tags_loop1.body
  (keys : Slice seed_engine.fq.F) (signers : Slice Std.Usize)
  (core1 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.fq.F))) (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some k =>
    let i ← profile.CORE * k
    let i1 ← k + 1#usize
    let i2 ← profile.CORE * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) core1 { start := i, «end» := i2 }
    let all ← attempts.elements s
    let i3 := Slice.len signers
    let forms1 ←
      attempts.residue_tags_loop1_loop0 { start := 0#usize, «end» := i3 } keys
        signers forms all
    ok (cont (iter1, forms1))

/-- [serac::attempts::residue_tags]: loop 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.residue_tags_loop1
  (iter : core.ops.range.Range Std.Usize) (keys : Slice seed_engine.fq.F)
  (signers : Slice Std.Usize) (core1 : Slice Std.U32)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
  := do
  loop
    (fun (iter1, forms1) => attempts.residue_tags_loop1.body keys signers core1
      iter1 forms1)
    (iter, forms)

/-- [serac::attempts::residue_tags]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.residue_tags
  (keys : Slice seed_engine.fq.F) (signers : Slice Std.Usize)
  (core1 : Slice Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
  := do
  let i := Slice.len core1
  let count ← i / profile.CORE
  let i1 := Slice.len signers
  let forms ←
    attempts.residue_tags_loop0 { start := 0#usize, «end» := i1 } count
      (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.fq.F))
  attempts.residue_tags_loop1 { start := 0#usize, «end» := count } keys signers
    core1 forms

/-- [serac::attempts::dither]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.dither_loop.body
  (run : seed_engine.run.Run) (v : alloc.vec.Vec seed_engine.program.Wire)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some e =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) part
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let i ← 4#usize * j
    let i1 ← i + e
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i1
    let s1 ← seed_engine.run.Run.known_bits run w
    let i2 ← 1#u32 <<< e
    let s2 ← nunatak_cores.values.add_plane s s1 i2
    let v2 := deref_mut_back1 s2
    let part1 := deref_mut_back v2
    ok (cont (iter1, part1))

/-- [serac::attempts::dither]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.dither_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec seed_engine.program.Wire) (j : Std.Usize)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, part1) => attempts.dither_loop.body run v j iter1 part1)
    (iter, part)

/-- [serac::attempts::dither]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.dither
  (run : seed_engine.run.Run) (c : nunatak_cores.profile.Profile)
  (l : nunatak_cores.layout.Slot) (j : Std.Usize) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let p ← seed_engine.run.Run.impl.plan run
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.program.Wire) l.dithers 0#usize
  let i ← seed_engine.program.Plan.count p w
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let part ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let part1 ←
    attempts.dither_loop { start := 0#usize, «end» := 4#usize } run l.dithers j
      part
  let i1 ← nunatak_cores.profile.Profile.block c
  let v1 ← Array.index_usize l.runs 1#usize
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) part1
  let s := alloc.vec.Vec.deref v2
  nunatak_cores.values.scatter core.marker.CopyU32 out i1 v1 s

/-- [serac::attempts::centre]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.centre
  (p : profile.Profile) (j : Std.Usize) : Result Std.U32 := do
  let i ← lift (UScalar.hcast .I32 mldsa.ring.Q)
  let i1 ← i - 1#i32
  let i2 ← p.cores.cell_bits + 1#usize
  let half ← i1 >>> i2
  let i3 ← p.t % 2#usize
  let i4 ← lift (UScalar.hcast .I32 i3)
  let i5 ← p.cores.middle + 4#usize
  let i6 ← lift (IScalar.cast_fromBool .I32 (i5 < p.cores.cell_bits))
  let lean ← i4 - i6
  let i7 ← half * lean
  let i8 ← lift (IScalar.cast_fromBool .I32 (j = 0#usize))
  let i9 ← i7 * i8
  mldsa.ring.from_signed i9

/-- [serac::attempts::term]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.term_loop.body
  (low : Slice Std.U32) (core1 : Slice Std.U32) (weight : Std.U32)
  (centre : Std.U32) (w : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Slice.index_usize out l
    let i1 ← Slice.index_usize core1 l
    let i2 ← mldsa.ring.mul weight i1
    let i3 ← mldsa.ring.sub i i2
    let part ← mldsa.ring.mul i3 attempts.SIXTEENTH
    let i4 ← Slice.index_usize low l
    let i5 ← mldsa.ring.add part i4
    let i6 ← l / 256#usize
    let i7 ← l % 256#usize
    let a ← Array.index_usize w i6
    let i8 ← Array.index_usize a i7
    let i9 ← mldsa.ring.add i8 centre
    let i10 ← mldsa.ring.add i5 i9
    let s ← Slice.update out l i10
    ok (cont (iter1, s))

/-- [serac::attempts::term]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.term_loop
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U32)
  (core1 : Slice Std.U32) (weight : Std.U32) (centre : Std.U32)
  (out : Slice Std.U32) (w : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => attempts.term_loop.body low core1 weight centre w
      iter1 out1)
    (iter, out)

/-- [serac::attempts::term]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.term
  (a : mldsa.ring.Matrix) (y : Slice Std.U32) (low : Slice Std.U32)
  (core1 : Slice Std.U32) (weight : Std.U32) (centre : Std.U32)
  (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let v := Array.repeat 5#usize a1
  let a2 := Array.repeat 256#usize 0#u32
  let w := Array.repeat 6#usize a2
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut v)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 y
  let s3 := as_flattened_mut_back s2
  let v1 := to_slice_mut_back s3
  let s4 ← lift (Array.to_slice v1)
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut w)
  let s6 ← mldsa.ring.Matrix.times a s4 s5
  let w1 := to_slice_mut_back1 s6
  let out1 ←
    attempts.term_loop { start := 0#usize, «end» := profile.CORE } low core1
      weight centre out w1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w1
  ok out1

/-- [serac::attempts::digits]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.digits_loop.body
  (v : alloc.vec.Vec seed_engine.program.Public)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (planes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Public) v i
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) planes i
    let (v2, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v1
    let run1 ← seed_engine.run.Run.give_public run p v2
    let planes1 := index_mut_back v3
    ok (cont (iter1, run1, planes1))

/-- [serac::attempts::digits]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.digits_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec seed_engine.program.Public)
  (planes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, planes1) => attempts.digits_loop.body v iter1 run1
      planes1)
    (iter, run, planes)

/-- [serac::attempts::digits]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.digits
  (run : seed_engine.run.Run) (c : nunatak_cores.profile.Profile)
  (l : nunatak_cores.layout.Slot) (reply : Slice Std.U32) :
  Result seed_engine.run.Run
  := do
  let i ← nunatak_cores.profile.Profile.block c
  let v ← Array.index_usize l.runs 1#usize
  let v1 ← nunatak_cores.values.gather core.marker.CopyU32 reply i v
  let s := alloc.vec.Vec.deref v1
  let planes ← nunatak_cores.values.planes s c.middle
  attempts.digits_loop { start := 0#usize, «end» := c.middle } run l.j planes

/-- [serac::attempts::packed]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.packed_loop.body
  (run : seed_engine.run.Run) (e : seed_engine.small.Small)
  (w : Slice seed_engine.program.Wire) (count : Std.Usize)
  (z : Array seed_engine.k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec seed_engine.k.K))) (zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← i % 24#usize
    let i2 ← i1 / 6#usize
    let w1 ← Slice.index_usize w i2
    let s ← seed_engine.run.Run.bits run w1
    let i3 ← 24#usize * count
    let i4 ← i / 24#usize
    let i5 ← 24#usize * i4
    let i6 ← i % 6#usize
    let i7 ← 4#usize * i6
    let i8 ← i5 + i7
    let k ← seed_engine.k.pack z e.m s i3 i8
    let v1 ← alloc.vec.Vec.push v k
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [serac::attempts::packed]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.packed_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (e : seed_engine.small.Small) (w : Slice seed_engine.program.Wire)
  (count : Std.Usize) (z : Array seed_engine.k.K 8#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  := do
  loop
    (fun (iter1, out1) => attempts.packed_loop.body run e w count z iter1 out1)
    (iter, out)

/-- [serac::attempts::packed]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.packed
  (run : seed_engine.run.Run) (e : seed_engine.small.Small)
  (w : Slice seed_engine.program.Wire) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  := do
  let z ← seed_engine.k.K.powers e
  let i ← 24#usize * count
  let v := alloc.vec.Vec.with_capacity seed_engine.k.K i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← 24#usize * count
  attempts.packed_loop { start := 0#usize, «end» := i1 } run e w count z out

/-- [serac::attempts::bit_tags]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.bit_tags_loop.body
  (key1 : Slice seed_engine.k.K) (packed : Slice seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec seed_engine.k.K)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← 24#usize * k
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.k.K) packed
        { start := i }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice seed_engine.k.K) s
        { «end» := 24#usize }
    let k1 ← seed_engine.k.K.dot key1 s1
    let out1 ← alloc.vec.Vec.push out k1
    ok (cont (iter1, out1))

/-- [serac::attempts::bit_tags]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.bit_tags_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : Slice seed_engine.k.K)
  (packed : Slice seed_engine.k.K) (out : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => attempts.bit_tags_loop.body key1 packed iter1 out1)
    (iter, out)

/-- [serac::attempts::bit_tags]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.bit_tags
  (key1 : Slice seed_engine.k.K) (packed : Slice seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  let i := Slice.len packed
  let i1 ← i / 24#usize
  let out := alloc.vec.Vec.with_capacity seed_engine.k.K i1
  let i2 := Slice.len packed
  let i3 ← i2 / 24#usize
  attempts.bit_tags_loop { start := 0#usize, «end» := i3 } key1 packed out

/-- [serac::attempts::kept]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.kept_loop.body
  (run : seed_engine.run.Run)
  (a : Array (alloc.vec.Vec (Std.Usize × Std.Usize)) 2#usize) (x : Std.Usize)
  (m : Std.Usize) (i : Std.Usize) (v : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (bits : Slice (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64))) (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some b =>
    let (v1, index_mut_back) ← Slice.index_mut_usize bits b
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v b
    let s1 ← seed_engine.run.Run.bits run w
    let i1 ← x * i
    let v2 ← Array.index_usize a 1#usize
    let s2 ← nunatak_cores.values.scatter_bits s 0#usize s1 i1 m v2
    let v3 := deref_mut_back s2
    let s3 := index_mut_back v3
    ok (cont (iter1, s3))

/-- [serac::attempts::kept]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.kept_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (a : Array (alloc.vec.Vec (Std.Usize × Std.Usize)) 2#usize) (x : Std.Usize)
  (m : Std.Usize) (bits : Slice (alloc.vec.Vec Std.U64)) (i : Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, bits1) => attempts.kept_loop.body run a x m i v iter1 bits1)
    (iter, bits)

/-- [serac::attempts::kept]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.kept
  (run : seed_engine.run.Run) (l : nunatak_cores.layout.Slot) (x : Std.Usize)
  (m : Std.Usize) (bits : Slice (alloc.vec.Vec Std.U64)) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  match l.blocks with
  | none => ok bits
  | some new =>
    let i := alloc.vec.Vec.len new.kept
    attempts.kept_loop { start := 0#usize, «end» := i } run l.runs x m bits
      new.places new.kept

/-- [serac::attempts::digit]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.digit_loop.body
  (run : seed_engine.run.Run) (i : Std.Usize)
  (slots : Slice nunatak_cores.layout.Slot) (k : Std.Usize) (e : Std.Usize)
  (m : Std.Usize) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (planes : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some i1 =>
    let i2 ← i1 / i
    let l ← Slice.index_usize slots i2
    let stage ← i1 % i
    let i3 ← k * i
    let i4 ← i3 + stage
    let i5 ← Array.index_usize l.counts 1#usize
    let «from» ← i4 * i5
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut planes)
    let i6 ← stage * n
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) l.w e
    let s1 ← seed_engine.run.Run.bits run w
    let v ← Array.index_usize l.runs 1#usize
    let s2 ← nunatak_cores.values.scatter_bits s i6 s1 «from» m v
    let planes1 := deref_mut_back s2
    ok (cont (iter1, planes1))

/-- [serac::attempts::digit]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.digit_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (i : Std.Usize) (slots : Slice nunatak_cores.layout.Slot) (k : Std.Usize)
  (e : Std.Usize) (m : Std.Usize) (n : Std.Usize)
  (planes : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, planes1) => attempts.digit_loop.body run i slots k e m n iter1
      planes1)
    (iter, planes)

/-- [serac::attempts::digit]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.digit
  (run : seed_engine.run.Run) (c : nunatak_cores.profile.Profile)
  (slots : Slice nunatak_cores.layout.Slot) (k : Std.Usize) (e : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let s ← nunatak_cores.profile.Profile.small c
  let n ← nunatak_cores.profile.Profile.block c
  let i ← s.m * profile.CORE
  let i1 ← i / 64#usize
  let planes ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 ← c.slots * c.stages
  attempts.digit_loop { start := 0#usize, «end» := i2 } run c.stages slots k e
    s.m n planes

/-- [serac::attempts::masks]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.masks_loop.body
  (run : seed_engine.run.Run) (tags : Slice nunatak_cores.layout.Tags)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.fq.F × seed_engine.k.K))) (alloc.vec.Vec (seed_engine.fq.F ×
    seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let t ← Slice.index_usize tags v
    let (_, w) := t.residues
    let s ← seed_engine.run.Run.f run w
    let f ← Slice.index_usize s k
    let t1 ← Slice.index_usize tags v
    let (_, w1) := t1.bits
    let s1 ← seed_engine.run.Run.k run w1
    let k1 ← Slice.index_usize s1 k
    let out1 ← alloc.vec.Vec.push out (f, k1)
    ok (cont (iter1, out1))

/-- [serac::attempts::masks]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.masks_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (tags : Slice nunatak_cores.layout.Tags) (k : Std.Usize)
  (out : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) :
  Result (alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K))
  := do
  loop
    (fun (iter1, out1) => attempts.masks_loop.body run tags k iter1 out1)
    (iter, out)

/-- [serac::attempts::masks]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.masks
  (run : seed_engine.run.Run) (tags : Slice nunatak_cores.layout.Tags)
  (k : Std.Usize) :
  Result (alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K))
  := do
  let i := Slice.len tags
  let out := alloc.vec.Vec.with_capacity (seed_engine.fq.F × seed_engine.k.K) i
  let i1 := Slice.len tags
  attempts.masks_loop { start := 0#usize, «end» := i1 } run tags k out

/-- [serac::attempts::shown]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.shown
  (run : seed_engine.run.Run) (tags : Slice nunatak_cores.layout.Tags)
  (k : Std.Usize) (j : Std.Usize) :
  Result (seed_engine.fq.F × seed_engine.k.K)
  := do
  let b ← core.slice.Slice.is_empty tags
  if b
  then ok (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO)
  else
    let t ← Slice.index_usize tags j
    let (p, _) := t.residues
    let s ← seed_engine.run.Run.private_f run p
    let f ← Slice.index_usize s k
    let t1 ← Slice.index_usize tags j
    let (p1, _) := t1.bits
    let s1 ← seed_engine.run.Run.private_k run p1
    let k1 ← Slice.index_usize s1 k
    ok (f, k1)

/-- [serac::attempts::{serac::attempts::Batch}::start]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.start
  (share : key.Share) (keys : seed_engine.keys.Keys) (noise1 : noise.Noise)
  (limits : view.Limits) (salt : seed_engine.name.Salt)
  (request : seed_engine.name.Request) (signers : Std.U32) (turn : Std.Usize)
  (names : Slice (alloc.vec.Vec (Option order.Name)))
  (items1 : Slice pool.Held) (places : Slice Std.Usize)
  (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (attempts.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let s ← seed_engine.keys.Terms.small keys.terms
  let rank ← attempts.rank_of signers share.me
  let r ←
    attempts.Layout.impl.new share.group.profile keys.terms (signers,
      request.preparers, turn) names
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (layout, plan) := val
    let v ← attempts.of_kind items1 places true
    let s1 := alloc.vec.Vec.deref v
    let (core1, carried) ←
      attempts.taken share.group.profile.cores layout plan items1 s1 s.m
    let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let r1 ← seed_engine.run.Run.start keys salt request s2 plan
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (run, out) := val1
      let b := core.option.Option.is_some rank
      let i ← lift (UScalar.cast_fromBool .Usize b)
      let i1 := Slice.len names
      let each ← i * i1
      let nonces1 ← attempts.of_kind items1 places false
      let a ← seed_engine.run.Run.impl.rid run
      let s3 := alloc.vec.Vec.deref nonces1
      let (y, low) ← attempts.noises share noise1 limits fresh a items1 s3 each
      ok (core.result.Result.Ok
        ({ run, layout, rank, core := core1, carried, y, low }, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (attempts.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (attempts.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [serac::attempts::{serac::attempts::Batch}::tag_bits]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Batch.tag_bits_loop.body
  (v : alloc.vec.Vec nunatak_cores.layout.Tags)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (signers : alloc.vec.Vec Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some v1 =>
    let (_, v2) := p
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers v1
    let i1 ← 24#usize * i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        seed_engine.k.K) v2 { start := i1 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice seed_engine.k.K) s
        { «end» := 24#usize }
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) all
    let s2 := alloc.vec.Vec.deref v3
    let forms ← attempts.bit_tags s1 s2
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Tags) v v1
    let (p1, _) := t.bits
    let r1 ← seed_engine.run.Run.hand_k r p1 forms
    ok (cont (iter1, r1))

/-- [serac::attempts::{serac::attempts::Batch}::tag_bits]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Batch.tag_bits_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec nunatak_cores.layout.Tags)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (signers : alloc.vec.Vec Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1) => attempts.Batch.tag_bits_loop.body v p signers all iter1
      r1)
    (iter, r)

/-- [serac::attempts::{serac::attempts::Batch}::tag_bits]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.tag_bits
  (self : attempts.Batch) (share : key.Share) : Result attempts.Batch := do
  let e ← nunatak_cores.profile.Profile.small share.group.profile.cores
  let signers ← seed_engine.program.members self.layout.signers
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      nunatak_cores.layout.Slot) self.layout.slots 0#usize
  let s1 := alloc.vec.Vec.deref s.w
  let i := alloc.vec.Vec.len self.layout.from
  let all ← attempts.packed self.run e s1 i
  let i1 := alloc.vec.Vec.len signers
  let r ←
    attempts.Batch.tag_bits_loop { start := 0#usize, «end» := i1 } self.run
      self.layout.tags share.tags signers all
  ok { self with run := r }

/-- [serac::attempts::{serac::attempts::Batch}::rounded]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Batch.rounded_loop.body
  (v : alloc.vec.Vec nunatak_cores.layout.Slot)
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (reply : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Slot) v s
    let s2 := alloc.vec.Vec.deref reply
    let r1 ←
      attempts.digits r
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } s1 s2
    ok (cont (iter1, r1))

/-- [serac::attempts::{serac::attempts::Batch}::rounded]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Batch.rounded_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec nunatak_cores.layout.Slot)
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (reply : alloc.vec.Vec Std.U32) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1) => attempts.Batch.rounded_loop.body v f i i1 i2 i3 i4 i5
      i6 a i7 i8 b reply iter1 r1)
    (iter, r)

/-- [serac::attempts::{serac::attempts::Batch}::rounded]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.rounded
  (self : attempts.Batch) (c : nunatak_cores.profile.Profile) :
  Result attempts.Batch
  := do
  let (_, p, _) := self.layout.difference
  let s ← seed_engine.run.Run.public_residues self.run p
  let reply ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let r ←
    attempts.Batch.rounded_loop { start := 0#usize, «end» := c.slots } 
      self.run self.layout.slots c.form c.n c.f c.stages c.nonce_digits
      c.block_digits c.middle c.cell_bits c.masks c.slots c.approvers 
      c.sealed reply
  ok { self with run := r }

/-- [serac::attempts::{serac::attempts::Batch}::tag_residues]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Batch.tag_residues_loop.body
  (v : alloc.vec.Vec nunatak_cores.layout.Tags)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some v1 =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Tags) v v1
    let (p, _) := t.residues
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec seed_engine.fq.F)) forms v1
    let (v3, v4) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault seed_engine.fq.F)
        v2
    let r1 ← seed_engine.run.Run.hand_f r p v3
    let forms1 := index_mut_back v4
    ok (cont (iter1, r1, forms1))

/-- [serac::attempts::{serac::attempts::Batch}::tag_residues]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Batch.tag_residues_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec nunatak_cores.layout.Tags)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1, forms1) => attempts.Batch.tag_residues_loop.body v iter1
      r1 forms1)
    (iter, r, forms)

/-- [serac::attempts::{serac::attempts::Batch}::tag_residues]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.tag_residues
  (self : attempts.Batch) (share : key.Share) : Result attempts.Batch := do
  let (v, _) := share.tags
  let s := alloc.vec.Vec.deref v
  let v1 ← seed_engine.program.members self.layout.signers
  let s1 := alloc.vec.Vec.deref v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.core
  let s2 := alloc.vec.Vec.deref v2
  let forms ← attempts.residue_tags s s1 s2
  let i := alloc.vec.Vec.len forms
  let r ←
    attempts.Batch.tag_residues_loop { start := 0#usize, «end» := i } 
      self.run self.layout.tags forms
  ok { self with run := r }

/-- [serac::attempts::{serac::attempts::Batch}::terms]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Batch.terms_loop0.body
  (r : seed_engine.run.Run) (v : alloc.vec.Vec nunatak_cores.layout.Slot)
  (j : Std.Usize) (f : nunatak_cores.profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Slot) v s
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s3 ←
      attempts.dither r
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } s1 j s2
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [serac::attempts::{serac::attempts::Batch}::terms]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Batch.terms_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec nunatak_cores.layout.Slot) (j : Std.Usize)
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => attempts.Batch.terms_loop0.body r v j f i i1 i2 i3 i4
      i5 i6 a i7 i8 b iter1 out1)
    (iter, out)

/-- [serac::attempts::{serac::attempts::Batch}::terms]: loop body 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Batch.terms_loop1.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (m : mldsa.ring.Matrix)
  (weight : Std.U32) (centre : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let «from» ← profile.CORE * k
    let i ← k + 1#usize
    let «to» ← profile.CORE * i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let i1 ← profile.NONCE * k
    let i2 ← k + 1#usize
    let i3 ← profile.NONCE * i2
    let y ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := i1, «end» := i3 }
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z2
    let low ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v1 { start := «from», «end» := «to» }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let core1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v2 { start := «from», «end» := «to» }
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) out { start := «from», «end» := «to» }
    let s1 ← attempts.term m y low core1 weight centre s
    let out1 := index_mut_back s1
    ok (cont (iter1, out1))

/-- [serac::attempts::{serac::attempts::Batch}::terms]: loop 1:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Batch.terms_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (m : mldsa.ring.Matrix)
  (out : alloc.vec.Vec Std.U32) (weight : Std.U32) (centre : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => attempts.Batch.terms_loop1.body z z1 z2 m weight
      centre iter1 out1)
    (iter, out)

/-- [serac::attempts::{serac::attempts::Batch}::terms]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.terms
  (self : attempts.Batch) (share : key.Share) (j : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × attempts.Batch)
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.core
  let i := alloc.vec.Vec.len v
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let weight ← seed_engine.fq.lagrange self.layout.signers share.me
  let centre ← attempts.centre share.group.profile j
  let i1 ←
    if j <= share.group.profile.cores.f
    then ok share.group.profile.cores.slots
    else ok 0#usize
  let out1 ←
    attempts.Batch.terms_loop0 { start := 0#usize, «end» := i1 } self.run
      self.layout.slots j share.group.profile.cores.form
      share.group.profile.cores.n share.group.profile.cores.f
      share.group.profile.cores.stages share.group.profile.cores.nonce_digits
      share.group.profile.cores.block_digits share.group.profile.cores.middle
      share.group.profile.cores.cell_bits share.group.profile.cores.masks
      share.group.profile.cores.slots share.group.profile.cores.approvers
      share.group.profile.cores.sealed out
  let i2 := alloc.vec.Vec.len out1
  let i3 ← i2 / profile.CORE
  let out2 ←
    attempts.Batch.terms_loop1 { start := 0#usize, «end» := i3 } self.core
      self.y self.low share.group.a out1 weight centre
  let z ←
    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.low
  ok (out2, { self with low := z })

/-- [serac::attempts::{serac::attempts::Batch}::joined]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Batch.joined_loop.body
  (v : alloc.vec.Vec nunatak_cores.layout.Slot)
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (iter : core.ops.range.Range Std.Usize)
  (r : seed_engine.run.Run)
  (v1 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)))) (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
    × (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (seed_engine.run.Run ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
    × (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, v1, sums))
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Slot) v s
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) sums
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let (r1, s3) ←
      attempts.dealt r
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } s1 s2
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Slot) v s
    let v3 ← Array.index_usize s4.carried 1#usize
    let s5 := alloc.vec.Vec.deref v3
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) v1 s
    let (v4, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) z
    let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
    let (r2, s7) ← attempts.carry r1 s5 s6
    let v5 := deref_mut_back3 s7
    let z1 := deref_mut_back2 v5
    let v6 := index_mut_back z1
    let v7 := deref_mut_back1 s3
    let sums1 := deref_mut_back v7
    ok (cont (iter1, r2, v6, sums1))

/-- [serac::attempts::{serac::attempts::Batch}::joined]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Batch.joined_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec nunatak_cores.layout.Slot)
  (v1 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)))) (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (seed_engine.run.Run × (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, r1, v2, sums1) => attempts.Batch.joined_loop.body v f i i1 i2
      i3 i4 i5 i6 a i7 i8 b iter1 r1 v2 sums1)
    (iter, r, v1, sums)

/-- [serac::attempts::{serac::attempts::Batch}::joined]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.joined
  (self : attempts.Batch) (share : key.Share) : Result attempts.Batch := do
  let i ← nunatak_cores.profile.Profile.block share.group.profile.cores
  let i1 ← self.layout.new * i
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let (r, v1, sums1) ←
    attempts.Batch.joined_loop
      { start := 0#usize, «end» := share.group.profile.cores.slots } 
      self.run self.layout.slots self.carried share.group.profile.cores.form
      share.group.profile.cores.n share.group.profile.cores.f
      share.group.profile.cores.stages share.group.profile.cores.nonce_digits
      share.group.profile.cores.block_digits share.group.profile.cores.middle
      share.group.profile.cores.cell_bits share.group.profile.cores.masks
      share.group.profile.cores.slots share.group.profile.cores.approvers
      share.group.profile.cores.sealed sums
  let s := alloc.vec.Vec.deref self.layout.from
  let i2 ← nunatak_cores.profile.Profile.block share.group.profile.cores
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) sums1
  let s1 := alloc.vec.Vec.deref v2
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.core
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s3 ← nunatak_cores.batch.place core.marker.CopyU32 s 1#usize i2 s1 s2
  let (r1, i3, v4, i4, v5, t, v6, o, z, v7, z1, z2) ←
    match self.rank with
    | none =>
      let v8 := deref_mut_back1 s3
      let z3 := deref_mut_back v8
      ok (r, self.layout.signers, self.layout.from, self.layout.new,
        self.layout.slots, self.layout.difference, self.layout.tags, none, z3,
        v1, self.y, self.low)
    | some j =>
      do
      let v8 := deref_mut_back1 s3
      let z3 := deref_mut_back v8
      let (terms, self1) ←
        attempts.Batch.terms { self with run := r, core := z3, carried := v1 }
          share j
      let (p, _, _) := self1.layout.difference
      let r2 ← seed_engine.run.Run.hand_residues self1.run p terms
      ok (r2, self1.layout.signers, self1.layout.from, self1.layout.new,
        self1.layout.slots, self1.layout.difference, self1.layout.tags,
        self1.rank, self1.core, self1.carried, self1.y, self1.low)
  let b ← alloc.vec.Vec.is_empty Global v6
  if b
  then
    ok
      {
        run := r1,
        layout :=
          {
            signers := i3,
            «from» := v4,
            new := i4,
            slots := v5,
            difference := t,
            tags := v6
          },
        rank := o,
        core := z,
        carried := v7,
        y := z1,
        low := z2
      }
  else
    attempts.Batch.tag_residues
      {
        run := r1,
        layout :=
          {
            signers := i3,
            «from» := v4,
            new := i4,
            slots := v5,
            difference := t,
            tags := v6
          },
        rank := o,
        core := z,
        carried := v7,
        y := z1,
        low := z2
      } share

/-- [serac::attempts::{serac::attempts::Batch}::work]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.work
  (self : attempts.Batch) (share : key.Share) :
  Result ((core.result.Result Unit seed_engine.Abort) × attempts.Batch)
  := do
  let done1 ← seed_engine.run.Run.impl.done self.run
  let self1 ←
    if done1 = 0#usize
    then attempts.Batch.joined self share
    else ok self
  let p ← seed_engine.run.Run.impl.plan self1.run
  let (p1, _, _) := self1.layout.difference
  let i ← seed_engine.program.Plan.round p p1
  let (self2, share1) ←
    if done1 = i
    then
      do
      let self3 ← attempts.Batch.rounded self1 share.group.profile.cores
      ok (self3, share)
    else ok (self1, share)
  let b ← alloc.vec.Vec.is_empty Global self2.layout.tags
  if b
  then ok (core.result.Result.Ok (), self2)
  else
    let i1 ← done1 + 1#usize
    let p2 ← seed_engine.run.Run.impl.plan self2.run
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Tags) self2.layout.tags 0#usize
    let (p3, _) := t.bits
    let i2 ← seed_engine.program.Plan.round p2 p3
    if i1 = i2
    then
      let (r, r1) ← seed_engine.run.Run.settle self2.run
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let self3 ← attempts.Batch.tag_bits { self2 with run := r1 } share1
        ok (core.result.Result.Ok (), self3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, { self2 with run := r1 })
    else ok (core.result.Result.Ok (), self2)

/-- [serac::attempts::{serac::attempts::Batch}::step]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.step
  (self : attempts.Batch) (share : key.Share) (keys : seed_engine.keys.Keys)
  (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    attempts.Batch)
  := do
  let (r, r1) ← seed_engine.run.Run.take self.run keys reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r2, self1) ← attempts.Batch.work { self with run := r1 } share
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r3, r4) ← seed_engine.run.Run.send self1.run keys
      ok (r3, { self1 with run := r4 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r3, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r2, { self with run := r1 })

/-- [serac::attempts::{serac::attempts::Batch}::waits_for_verdict]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.waits_for_verdict
  (self : attempts.Batch) : Result Bool := do
  seed_engine.run.Run.waits_for_verdict self.run

/-- [serac::attempts::{serac::attempts::Batch}::attempt]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Batch.attempt_loop.body
  (p : profile.Profile) (k : Std.Usize) (l : attempts.Layout)
  (run : seed_engine.run.Run) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (profile.Profile × attempts.Layout ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, l, w))
  | some e =>
    let s := alloc.vec.Vec.deref l.slots
    let v ← attempts.digit run p.cores s k e
    let w1 ← alloc.vec.Vec.push w v
    ok (cont (iter1, w1))

/-- [serac::attempts::{serac::attempts::Batch}::attempt]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Batch.attempt_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile) (k : Std.Usize)
  (l : attempts.Layout) (run : seed_engine.run.Run)
  (w : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (profile.Profile × attempts.Layout × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)))
  := do
  loop
    (fun (iter1, w1) => attempts.Batch.attempt_loop.body p k l run iter1 w1)
    (iter, w)

/-- [serac::attempts::{serac::attempts::Batch}::attempt]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.attempt
  (self : attempts.Batch) (p : profile.Profile) (k : Std.Usize) (j : Std.Usize)
  :
  Result attempts.Attempt
  := do
  let (p1, l, w) ←
    attempts.Batch.attempt_loop { start := 0#usize, «end» := 4#usize } p k
      self.layout self.run (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
  let (_, p2, p3) := l.difference
  let s ← seed_engine.run.Run.public_bits self.run p3
  let i := alloc.vec.Vec.len l.from
  let b ← nunatak_cores.batch.void s p1.t i k
  let s1 ← seed_engine.run.Run.public_residues self.run p2
  let i1 ← profile.CORE * k
  let i2 ← k + 1#usize
  let i3 ← profile.CORE * i2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) s1 { start := i1, «end» := i3 }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s2
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.y
  let i4 ← profile.NONCE * k
  let i5 ← k + 1#usize
  let i6 ← profile.NONCE * i5
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) v1
      { start := i4, «end» := i6 }
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s3
  let s4 := alloc.vec.Vec.deref l.tags
  let v3 ← attempts.masks self.run s4 k
  let s5 := alloc.vec.Vec.deref l.tags
  let p4 ← attempts.shown self.run s5 k j
  ok { void := b, difference := v, w, y := v2, zeta := v3, shown := p4 }

/-- [serac::attempts::{serac::attempts::Batch}::attempts]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Batch.attempts_loop.body
  (r : seed_engine.run.Run) (i : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin))
  (i1 : Std.Usize) (v1 : alloc.vec.Vec nunatak_cores.layout.Slot)
  (t : (seed_engine.program.Place × seed_engine.program.Public ×
  seed_engine.program.Public)) (v2 : alloc.vec.Vec nunatak_cores.layout.Tags)
  (j : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)))) (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (p : profile.Profile)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec attempts.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    attempts.Attempt)) (alloc.vec.Vec attempts.Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a ←
      attempts.Batch.attempt
        {
          run := r,
          layout :=
            {
              signers := i,
              «from» := v,
              new := i1,
              slots := v1,
              difference := t,
              tags := v2
            },
          rank := (some j),
          core := z,
          carried := v3,
          y := z1,
          low := z2
        } p k j
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [serac::attempts::{serac::attempts::Batch}::attempts]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Batch.attempts_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (i : Std.U32) (v : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin))
  (i1 : Std.Usize) (v1 : alloc.vec.Vec nunatak_cores.layout.Slot)
  (t : (seed_engine.program.Place × seed_engine.program.Public ×
  seed_engine.program.Public)) (v2 : alloc.vec.Vec nunatak_cores.layout.Tags)
  (j : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)))) (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (p : profile.Profile)
  (out : alloc.vec.Vec attempts.Attempt) :
  Result (alloc.vec.Vec attempts.Attempt)
  := do
  loop
    (fun (iter1, out1) => attempts.Batch.attempts_loop.body r i v i1 v1 t v2 j
      z v3 z1 z2 p iter1 out1)
    (iter, out)

/-- [serac::attempts::{serac::attempts::Batch}::attempts]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.attempts
  (self : attempts.Batch) (p : profile.Profile) :
  Result (alloc.vec.Vec attempts.Attempt)
  := do
  let i := alloc.vec.Vec.len self.layout.from
  let out := alloc.vec.Vec.with_capacity attempts.Attempt i
  match self.rank with
  | none => ok out
  | some j =>
    let i1 := alloc.vec.Vec.len self.layout.from
    attempts.Batch.attempts_loop { start := 0#usize, «end» := i1 } self.run
      self.layout.signers self.layout.from self.layout.new self.layout.slots
      self.layout.difference self.layout.tags j self.core self.carried 
      self.y self.low p out

/-- [serac::attempts::{serac::attempts::Batch}::block]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Batch.block_loop.body
  (self : attempts.Batch) (x : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (attempts.Batch × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, bits))
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Slot) self.layout.slots s
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bits)
    let s3 ← attempts.kept self.run s1 x m s2
    let bits1 := deref_mut_back s3
    ok (cont (iter1, bits1))

/-- [serac::attempts::{serac::attempts::Batch}::block]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Batch.block_loop
  (iter : core.ops.range.Range Std.Usize) (self : attempts.Batch)
  (x : Std.Usize) (m : Std.Usize)
  (bits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (attempts.Batch × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, bits1) => attempts.Batch.block_loop.body self x m iter1 bits1)
    (iter, bits)

/-- [serac::attempts::{serac::attempts::Batch}::block]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.block
  (self : attempts.Batch) (c : nunatak_cores.profile.Profile) (i : Std.Usize)
  (x : Std.Usize) :
  Result attempts.Block
  := do
  let s ← nunatak_cores.profile.Profile.small c
  let n ← nunatak_cores.profile.Profile.block c
  let i1 ← s.m * n
  let i2 ← i1 / 64#usize
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 ← 4#usize + c.middle
  let i4 ← c.middle / 2#usize
  let i5 ← i3 + i4
  let bits ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v i5
  let (self1, bits1) ←
    attempts.Batch.block_loop { start := 0#usize, «end» := c.slots } self x 
      s.m bits
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self1.core
  let i6 ← i * n
  let i7 ← i + 1#usize
  let i8 ← i7 * n
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) v1
      { start := i6, «end» := i8 }
  let points ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
  let i9 ← i % c.stages
  ok { signers := self1.layout.signers, stage := i9, points, bits := bits1 }

/-- [serac::attempts::{serac::attempts::Batch}::blocks]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.Batch.blocks_loop.body
  (r : seed_engine.run.Run) (i : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin))
  (i1 : Std.Usize) (v1 : alloc.vec.Vec nunatak_cores.layout.Slot)
  (t : (seed_engine.program.Place × seed_engine.program.Public ×
  seed_engine.program.Public)) (v2 : alloc.vec.Vec nunatak_cores.layout.Tags)
  (o : Option Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)))) (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (f : nunatak_cores.profile.Form) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.Usize 4#usize) (i9 : Std.Usize)
  (i10 : Std.Usize) (b : Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × attempts.Block)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × attempts.Block))) (alloc.vec.Vec (Std.Usize ×
    attempts.Block)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some i11 =>
    let i12 ← i11 / i4
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        nunatak_cores.layout.Origin)) v i12
    let i13 ← i11 % i4
    let i14 ← 1#usize + i13
    let o2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.layout.Origin) v4 i14
    match o2 with
    | nunatak_cores.layout.Origin.New x =>
      let b1 ←
        attempts.Batch.block
          {
            run := r,
            layout :=
              {
                signers := i,
                «from» := v,
                new := i1,
                slots := v1,
                difference := t,
                tags := v2
              },
            rank := o,
            core := z,
            carried := v3,
            y := z1,
            low := z2
          }
          {
            form := f,
            n := i2,
            f := i3,
            stages := i4,
            nonce_digits := i5,
            block_digits := i6,
            middle := i7,
            cell_bits := i8,
            masks := a,
            slots := i9,
            approvers := i10,
            sealed := b
          } i11 x
      let out1 ← alloc.vec.Vec.push out (i11, b1)
      ok (cont (iter1, out1))
    | nunatak_cores.layout.Origin.Carried _ _ => ok (cont (iter1, out))

/-- [serac::attempts::{serac::attempts::Batch}::blocks]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.Batch.blocks_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (i : Std.U32) (v : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin))
  (i1 : Std.Usize) (v1 : alloc.vec.Vec nunatak_cores.layout.Slot)
  (t : (seed_engine.program.Place × seed_engine.program.Public ×
  seed_engine.program.Public)) (v2 : alloc.vec.Vec nunatak_cores.layout.Tags)
  (o : Option Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)))) (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (f : nunatak_cores.profile.Form) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.Usize 4#usize) (i9 : Std.Usize)
  (i10 : Std.Usize) (b : Bool)
  (out : alloc.vec.Vec (Std.Usize × attempts.Block)) :
  Result (alloc.vec.Vec (Std.Usize × attempts.Block))
  := do
  loop
    (fun (iter1, out1) => attempts.Batch.blocks_loop.body r i v i1 v1 t v2 o z
      v3 z1 z2 f i2 i3 i4 i5 i6 i7 i8 a i9 i10 b iter1 out1)
    (iter, out)

/-- [serac::attempts::{serac::attempts::Batch}::blocks]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.blocks
  (self : attempts.Batch) (c : nunatak_cores.profile.Profile) :
  Result (alloc.vec.Vec (Std.Usize × attempts.Block))
  := do
  let i := alloc.vec.Vec.len self.layout.from
  let i1 ← i * c.stages
  attempts.Batch.blocks_loop { start := 0#usize, «end» := i1 } self.run
    self.layout.signers self.layout.from self.layout.new self.layout.slots
    self.layout.difference self.layout.tags self.rank self.core self.carried
    self.y self.low c.form c.n c.f c.stages c.nonce_digits c.block_digits
    c.middle c.cell_bits c.masks c.slots c.approvers c.sealed
    (alloc.vec.Vec.new (Std.Usize × attempts.Block))

/-- [serac::attempts::{serac::attempts::Batch}::finish]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.Batch.finish
  (self : attempts.Batch) (share : key.Share) (reply : Slice Std.U8) :
  Result (core.result.Result attempts.Made seed_engine.Abort)
  := do
  let (r, r1) ← seed_engine.run.Run.finish self.run reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      attempts.Batch.blocks { self with run := r1 } share.group.profile.cores
    let v1 ←
      attempts.Batch.attempts { self with run := r1 } share.group.profile
    ok (core.result.Result.Ok { digest := val, blocks := v, attempts := v1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      attempts.Made (core.convert.FromSame seed_engine.Abort) residual

/-- [serac::attempts::seen]: loop body 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop_body]
def _root_.serac.attempts.seen_loop.body
  (p : profile.Profile) (p1 : seed_engine.program.Public)
  (relay : seed_engine.relay.Relay) (count : Std.Usize) (all : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Bool × (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Bool
    × (alloc.vec.Vec Std.U32)))) (alloc.vec.Vec (Bool × (alloc.vec.Vec
    Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let s ← seed_engine.relay.Relay.public_bits relay p1
    let void ← nunatak_cores.batch.void s p.t count k
    let i ← profile.CORE * k
    let i1 ← k + 1#usize
    let i2 ← profile.CORE * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) all { start := i, «end» := i2 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    let out1 ← alloc.vec.Vec.push out (void, v)
    ok (cont (iter1, out1))

/-- [serac::attempts::seen]: loop 0:
    Source: 'serac/src/attempts.rs' -/
@[rust_loop]
def _root_.serac.attempts.seen_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (p1 : seed_engine.program.Public) (relay : seed_engine.relay.Relay)
  (count : Std.Usize) (all : Slice Std.U32)
  (out : alloc.vec.Vec (Bool × (alloc.vec.Vec Std.U32))) :
  Result (alloc.vec.Vec (Bool × (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, out1) => attempts.seen_loop.body p p1 relay count all iter1
      out1)
    (iter, out)

/-- [serac::attempts::seen]:
    Source: 'serac/src/attempts.rs' -/
def _root_.serac.attempts.seen
  (p : profile.Profile) (layout : attempts.Layout)
  (relay : seed_engine.relay.Relay) :
  Result (alloc.vec.Vec (Bool × (alloc.vec.Vec Std.U32)))
  := do
  let count := alloc.vec.Vec.len layout.from
  let (_, p1, p2) := layout.difference
  let all ← seed_engine.relay.Relay.public_residues relay p1
  attempts.seen_loop { start := 0#usize, «end» := count } p p2 relay count all
    (alloc.vec.Vec.new (Bool × (alloc.vec.Vec Std.U32)))

end serac
