-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.AllocSrcVecMod
import Rust.Serac.Funs.Items
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Rule
import Rust.Serac.Funs.Tables
import Rust.Serac.Funs.TablesData
import Rust.Serac.Funs.View
import Rust.Serac.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::nonces::under]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.under_loop.body
  (forms : Slice (seed_engine.program.Wire × seed_engine.program.Wire × (Option
  seed_engine.program.Wire)))
  (lifted : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (iter : core.ops.range.Range Std.Usize) (c : nunatak_cores.circuit.Builder)
  (kept : alloc.vec.Vec seed_engine.program.Public) (ready : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec seed_engine.program.Public)
    × Std.Usize) (nunatak_cores.circuit.Builder × (alloc.vec.Vec
    seed_engine.program.Public) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, kept, ready))
  | some i =>
    let (w, _, _) ← Slice.index_usize forms i
    let (_, w1, _) ← Slice.index_usize forms i
    let (_, _, o1) ← Slice.index_usize forms i
    let form ← seed_engine.program.Form.product w w1 o1
    let (w2, _) ← Slice.index_usize lifted i
    let ((_, p), p1) ←
      seed_engine.program.Program.keep_under c.program form c.wide 0#usize w2
    let kept1 ← alloc.vec.Vec.push kept p
    let p2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Public) kept1 i
    let i1 ← seed_engine.program.Program.ready_public p1 p2
    let ready1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize ready i1
    ok (cont (iter1, { c with program := p1 }, kept1, ready1))

/-- [serac::nonces::under]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.under_loop
  (iter : core.ops.range.Range Std.Usize) (c : nunatak_cores.circuit.Builder)
  (forms : Slice (seed_engine.program.Wire × seed_engine.program.Wire × (Option
  seed_engine.program.Wire)))
  (lifted : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (kept : alloc.vec.Vec seed_engine.program.Public) (ready : Std.Usize) :
  Result (nunatak_cores.circuit.Builder × (alloc.vec.Vec
    seed_engine.program.Public) × Std.Usize)
  := do
  loop
    (fun (iter1, c1, kept1, ready1) => nonces.under_loop.body forms lifted
      iter1 c1 kept1 ready1)
    (iter, c, kept, ready)

/-- [serac::nonces::under]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.under
  (c : nunatak_cores.circuit.Builder)
  (forms : Slice (seed_engine.program.Wire × seed_engine.program.Wire × (Option
  seed_engine.program.Wire)))
  (lifted : Slice (seed_engine.program.Wire × seed_engine.program.Public)) :
  Result (((alloc.vec.Vec seed_engine.program.Public) × Std.Usize) ×
    nunatak_cores.circuit.Builder)
  := do
  let (c1, kept, ready) ←
    nonces.under_loop { start := 0#usize, «end» := 5#usize } c forms lifted
      (alloc.vec.Vec.new seed_engine.program.Public) 0#usize
  ok ((kept, ready), c1)

/-- [serac::nonces::squares]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.squares_loop.body
  (lanes : Std.Usize) (sign1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : nunatak_cores.circuit.Builder)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public))) ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × nunatak_cores.circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    if i < 5#usize
    then
      let sign2 ← 17#usize - i
      let (p, c1) ← items.square c sign2 lanes
      let out1 ← alloc.vec.Vec.push out p
      ok (cont (iter1, c1, out1))
    else
      let (p, c1) ← items.square c sign1 lanes
      let out1 ← alloc.vec.Vec.push out p
      ok (cont (iter1, c1, out1))

/-- [serac::nonces::squares]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.squares_loop
  (iter : core.ops.range.Range Std.Usize) (c : nunatak_cores.circuit.Builder)
  (lanes : Std.Usize) (sign1 : Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  :
  Result ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × nunatak_cores.circuit.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => nonces.squares_loop.body lanes sign1 iter1 c1
      out1)
    (iter, c, out)

/-- [serac::nonces::squares]:
    Source: 'serac/src/nonces.rs' -/
@[reducible]
def _root_.serac.nonces.squares
  (c : nunatak_cores.circuit.Builder) (lanes : Std.Usize) (sign1 : Std.Usize) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × nunatak_cores.circuit.Builder)
  := do
  nonces.squares_loop { start := 0#usize, «end» := 6#usize } c lanes sign1
    (alloc.vec.Vec.new (seed_engine.program.Wire × seed_engine.program.Public))

/-- [serac::nonces::slot]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.slot
  (c : nunatak_cores.circuit.Builder) (count : Std.Usize) (sign1 : Std.Usize) :
  Result (nonces.Slot × nunatak_cores.circuit.Builder)
  := do
  let lanes ← profile.NONCE * count
  let (fair, c1) ← items.bits c 65#usize lanes
  let (lifted, c2) ← nonces.squares c1 lanes sign1
  let i ← 256#usize * count
  let ((r, second), p) ← seed_engine.program.Program.source_up c2.program i
  let (w, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (seed_engine.program.Wire × seed_engine.program.Public)) lifted 5#usize
  let (sign2, p1) ← seed_engine.program.Program.low p w
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.program.Wire) fair { «end» := 5#usize }
  let (products, c3) ←
    tables.products
      nunatak_cores.circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic
      { c2 with program := p1 } s
  let s1 ← lift (Array.to_slice tables.data.NONCE)
  let s2 := alloc.vec.Vec.deref products
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.program.Wire) fair { start := 5#usize }
  let (keep, c4) ←
    tables.below nunatak_cores.circuit.Builder.Insts.SeracTablesSumsWirePublic
      c3 s1 s2 s3
  let s4 ← lift (Array.to_slice tables.data.NONCE)
  let s5 := alloc.vec.Vec.deref products
  let s6 ← lift (Array.to_slice (Array.make 1#usize [ sign2 ]))
  let (forms, c5) ←
    tables.choice nunatak_cores.circuit.Builder.Insts.SeracTablesSumsWirePublic
      c4 s4 s5 keep s6
  let s7 := alloc.vec.Vec.deref forms
  let s8 := alloc.vec.Vec.deref lifted
  let ((kept, ready), c6) ← nonces.under c5 s7 s8
  let (x, p2) ←
    seed_engine.program.Program.given c6.program (seed_engine.program.Ring.Z
      17#usize) lanes ready 0#u32
  let (key1, p3) ←
    seed_engine.program.Program.given p2 (seed_engine.program.Ring.Z 17#usize)
      profile.NONCE 0#usize 0#u32
  let i1 ← 256#usize * count
  let (minus, p4) ←
    seed_engine.program.Program.given p3 (seed_engine.program.Ring.Z 17#usize)
      i1 0#usize 0#u32
  let (p5, p6) ←
    seed_engine.program.Program.open p4
      {
        products :=
          (alloc.vec.Vec.new
            (seed_engine.program.Wire
            ×
            seed_engine.program.Wire)),
        linear := (some minus),
        star := (some (x, key1))
      } c6.wide 0#usize
  ok
    ({
       lifted,
       kept,
       x,
       key := key1,
       mask := (Array.make 3#usize [ r, second, minus ]),
       shown := p5
     }, { c6 with program := p6 })

/-- [serac::nonces::MOST]
    Source: 'serac/src/nonces.rs' -/
@[global_simps, irreducible] def _root_.serac.nonces.MOST : Std.Usize := 128#usize

/-- [serac::nonces::{serac::nonces::Layout}::new]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.Layout.new_loop.body
  (p : profile.Profile) (v : alloc.vec.Vec (Std.I64 × Std.I64))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
  24#usize))) (i : Std.U64) (o : Option (Array Std.U8 64#usize))
  (i1 : Std.Usize) (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : nunatak_cores.circuit.Builder) (slots : alloc.vec.Vec nonces.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec nonces.Slot))
    (nunatak_cores.circuit.Builder × (alloc.vec.Vec nonces.Slot)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (c, slots))
  | some s =>
    let p1 ← seed_engine.program.Program.turn_to c.program s
    let i2 ← rule.SIGN
    let b ←
      view.Limits.holds
        { profile := p, window := v, slots := v1, without := i, kid := o } i2
    let sign1 ← if b
                then ok 17#usize
                else ok 12#usize
    let i3 ← items.in_slot count i1 s
    let (s1, c1) ← nonces.slot { c with program := p1 } i3 sign1
    let slots1 ← alloc.vec.Vec.push slots s1
    ok (cont (iter1, c1, slots1))

/-- [serac::nonces::{serac::nonces::Layout}::new]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.Layout.new_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (v : alloc.vec.Vec (Std.I64 × Std.I64))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
  24#usize))) (i : Std.U64) (o : Option (Array Std.U8 64#usize))
  (i1 : Std.Usize) (count : Std.Usize) (c : nunatak_cores.circuit.Builder)
  (slots : alloc.vec.Vec nonces.Slot) :
  Result (nunatak_cores.circuit.Builder × (alloc.vec.Vec nonces.Slot))
  := do
  loop
    (fun (iter1, c1, slots1) => nonces.Layout.new_loop.body p v v1 i o i1 count
      iter1 c1 slots1)
    (iter, c, slots)

/-- [serac::nonces::{serac::nonces::Layout}::new]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.Layout.new
  (limits : view.Limits) (terms : seed_engine.keys.Terms) (signers : Std.U32)
  (preparers : Std.U32) (count : Std.Usize) :
  Result (core.result.Result (nonces.Layout × seed_engine.program.Plan)
    seed_engine.Abort)
  := do
  let r ← items.builder limits.profile terms signers preparers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (c, _) := val
    if count = 0#usize
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      if count > nonces.MOST
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let i ←
          core.cmp.Ord.min.trait_default core.cmp.OrdUsize terms.slots count
        let (c1, slots) ←
          nonces.Layout.new_loop { start := 0#usize, «end» := i }
            limits.profile limits.window limits.slots limits.without 
            limits.kid terms.slots count c (alloc.vec.Vec.new nonces.Slot)
        let r1 ← seed_engine.program.Program.finish c1.program
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok
            ({ sets := (signers, preparers), count, slots }, val1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (nonces.Layout × seed_engine.program.Plan) (core.convert.FromSame
            seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (nonces.Layout × seed_engine.program.Plan) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [serac::nonces::STACK]
    Source: 'serac/src/nonces.rs' -/
@[global_simps, irreducible]
def _root_.serac.nonces.STACK : Result Std.Usize := 1#usize <<< 19#i32

/-- [serac::nonces::joined]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.joined_loop.body
  (iter : core.ops.range.Range Std.Usize) (minus : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done minus)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) minus
        i
    let i2 ← core.num.U64.wrapping_neg i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        minus i
    let minus1 := index_mut_back i2
    ok (cont (iter1, minus1))

/-- [serac::nonces::joined]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.joined_loop
  (iter : core.ops.range.Range Std.Usize) (minus : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, minus1) => nonces.joined_loop.body iter1 minus1)
    (iter, minus)

/-- [serac::nonces::joined]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.joined
  (run : seed_engine.run.Run) (l : nonces.Slot) (key1 : Slice Std.U64) :
  Result seed_engine.run.Run
  := do
  let w ← Array.index_usize l.mask 0#usize
  let s ← seed_engine.run.Run.wide run w
  let minus ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let i := alloc.vec.Vec.len minus
  let minus1 ← nonces.joined_loop { start := 0#usize, «end» := i } minus
  let w1 ← Array.index_usize l.mask 2#usize
  let run1 ← seed_engine.run.Run.give_wide run w1 minus1
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 key1
  seed_engine.run.Run.give_wide run1 l.key v

/-- [serac::nonces::odd]: loop body 1:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.odd_loop0_loop0.body
  (squares : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some k =>
    let i ← Slice.index_usize squares k
    let i1 ← lift (i &&& 1#u64)
    let any1 ← lift (any ||| i1)
    ok (cont (iter1, any1))

/-- [serac::nonces::odd]: loop 1:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.odd_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (any : Std.U64)
  (squares : Slice Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => nonces.odd_loop0_loop0.body squares iter1 any1)
    (iter, any)

/-- [serac::nonces::odd]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.odd_loop0.body
  (run : seed_engine.run.Run) (l : nonces.Slot)
  (iter : core.ops.range.Range Std.Usize) (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let (_, p) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public)) l.lifted i
    let squares ← seed_engine.run.Run.public_wide run p
    let i1 := Slice.len squares
    let any1 ←
      nonces.odd_loop0_loop0 { start := 0#usize, «end» := i1 } any squares
    ok (cont (iter1, any1))

/-- [serac::nonces::odd]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.odd_loop0
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (l : nonces.Slot) (any : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => nonces.odd_loop0.body run l iter1 any1)
    (iter, any)

/-- [serac::nonces::odd]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.odd
  (run : seed_engine.run.Run) (l : nonces.Slot) : Result Bool := do
  let any ← nonces.odd_loop0 { start := 0#usize, «end» := 6#usize } run l 0#u64
  ok (any = 1#u64)

/-- [serac::nonces::add_bit]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.add_bit
  (run : seed_engine.run.Run) (l : nonces.Slot) (i : Std.Usize)
  (x : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let (w, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (seed_engine.program.Wire × seed_engine.program.Public)) l.lifted i
  let rho ← seed_engine.run.Run.wide run w
  let (_, p) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (seed_engine.program.Wire × seed_engine.program.Public)) l.lifted i
  let squares ← seed_engine.run.Run.public_wide run p
  if i < 5#usize
  then
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Public) l.kept i
    let s ← seed_engine.run.Run.public_bits run p1
    let i1 ← 1#u64 <<< i
    seed_engine.lifts.add x rho squares (some s) i1
  else
    let i1 ← core.num.U64.wrapping_neg 31#u64
    seed_engine.lifts.add x rho squares none i1

/-- [serac::nonces::lifted]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.lifted_loop.body
  (run : seed_engine.run.Run)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (v1 : alloc.vec.Vec seed_engine.program.Public)
  (w : seed_engine.program.Wire) (w1 : seed_engine.program.Wire)
  (a : Array seed_engine.program.Wire 3#usize) (p : seed_engine.program.Public)
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (state : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × (core.result.Result Unit seed_engine.Abort))
    ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, state))
  | some i =>
    let b ← core.result.Result.is_ok state
    if b
    then
      let (v2, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) x
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
      let (state1, s1) ←
        nonces.add_bit run
          { lifted := v, kept := v1, x := w, key := w1, mask := a, shown := p }
          i s
      let v3 := deref_mut_back1 s1
      let x1 := deref_mut_back v3
      ok (cont (iter1, x1, state1))
    else ok (cont (iter1, x, state))

/-- [serac::nonces::lifted]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.lifted_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (v1 : alloc.vec.Vec seed_engine.program.Public)
  (w : seed_engine.program.Wire) (w1 : seed_engine.program.Wire)
  (a : Array seed_engine.program.Wire 3#usize) (p : seed_engine.program.Public)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (state : core.result.Result Unit seed_engine.Abort) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (core.result.Result
    Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, x1, state1) => nonces.lifted_loop.body run v v1 w w1 a p iter1
      x1 state1)
    (iter, x, state)

/-- [serac::nonces::lifted]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.lifted
  (run : seed_engine.run.Run) (l : nonces.Slot) :
  Result ((core.result.Result Unit seed_engine.Abort) × seed_engine.run.Run)
  := do
  let (w, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (seed_engine.program.Wire × seed_engine.program.Public)) l.lifted 0#usize
  let s ← seed_engine.run.Run.wide run w
  let i := Slice.len s
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let (x1, state) ←
    nonces.lifted_loop { start := 0#usize, «end» := 6#usize } run l.lifted
      l.kept l.x l.key l.mask l.shown x (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch state
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (v1, _) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) x1
    let (v2, _) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v1
    let run1 ← seed_engine.run.Run.give_wide run l.x v2
    ok (core.result.Result.Ok (), run1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, run)

/-- [serac::nonces::work]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.work
  (run : seed_engine.run.Run) (l : nonces.Slot) (key1 : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × seed_engine.run.Run)
  := do
  let done1 ← seed_engine.run.Run.impl.done run
  let run1 ← if done1 = 0#usize
             then nonces.joined run l key1
             else ok run
  if done1 = 1#usize
  then
    let b ← nonces.odd run1 l
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Test, run1)
    else
      let p ← seed_engine.run.Run.impl.plan run1
      let i ← seed_engine.program.Plan.ready p l.x
      if done1 = i
      then nonces.lifted run1 l
      else ok (core.result.Result.Ok (), run1)
  else
    let p ← seed_engine.run.Run.impl.plan run1
    let i ← seed_engine.program.Plan.ready p l.x
    if done1 = i
    then nonces.lifted run1 l
    else ok (core.result.Result.Ok (), run1)

/-- [serac::nonces::weighed]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.weighed_loop.body
  (scale : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (weight : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weight)
  | some c =>
    let i ← Array.index_usize weight c
    let i1 ← lift (UScalar.cast .U64 scale)
    let i2 ← lift (core.num.U64.wrapping_mul i i1)
    let a ← Array.update weight c i2
    ok (cont (iter1, a))

/-- [serac::nonces::weighed]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (scale : Std.Usize)
  (weight : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, weight1) => nonces.weighed_loop.body scale iter1 weight1)
    (iter, weight)

/-- [serac::nonces::weighed]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.weighed
  (run : seed_engine.run.Run) (l : nonces.Slot) (s : Std.Usize)
  (signers : Std.U32) (me : Std.Usize) (scale : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let p ← seed_engine.run.Run.impl.plan run
  let terms ← seed_engine.program.Plan.impl.terms p
  let s1 ← seed_engine.keys.Terms.small terms
  let i ← seed_engine.keys.Terms.slot terms s
  let weight ← seed_engine.gr.lagrange s1 signers me i
  let weight1 ←
    nonces.weighed_loop { start := 0#usize, «end» := 8#usize } scale weight
  let s2 ← seed_engine.keys.Terms.small terms
  let s3 ← seed_engine.run.Run.wide run l.x
  let v ← seed_engine.gr.first s2 s3 weight1
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v

/-- [serac::nonces::product]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.product_loop.body
  («at» : Std.Usize) (second : Slice Std.U64) (shown : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (u : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some i =>
    let i1 ← 256#usize * «at»
    let i2 ← i1 + i
    let i3 ← Slice.index_usize second i2
    let i4 ← 256#usize * «at»
    let i5 ← i4 + i
    let i6 ← Slice.index_usize shown i5
    let i7 ← seed_engine.prime.up i6
    let i8 ← seed_engine.prime.add i3 i7
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) u
        i
    let u1 := index_mut_back i8
    ok (cont (iter1, u1))

/-- [serac::nonces::product]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.product_loop
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (second : Slice Std.U64) (shown : Slice Std.U64) (u : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, u1) => nonces.product_loop.body «at» second shown iter1 u1)
    (iter, u)

/-- [serac::nonces::product]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.product
  (run : seed_engine.run.Run) (l : nonces.Slot) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let w ← Array.index_usize l.mask 1#usize
  let second ← seed_engine.run.Run.wide run w
  let shown ← seed_engine.run.Run.public_wide run l.shown
  let u ← alloc.vec.from_elem core.clone.CloneU64 0#u64 256#usize
  nonces.product_loop { start := 0#usize, «end» := 256#usize } «at» second
    shown u

/-- [serac::nonces::share_of]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.share_of_loop.body
  (shares : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (s : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let z ← Slice.index_usize shares s
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← profile.NONCE * «at»
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i2
    let i4 ← seed_engine.gr.mask 17#usize
    let i5 ← lift (i3 &&& i4)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i6 ← lift (UScalar.cast .U32 i5)
    let out1 := index_mut_back i6
    ok (cont (iter1, out1))

/-- [serac::nonces::share_of]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.share_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (shares : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (s : Std.Usize)
  («at» : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => nonces.share_of_loop.body shares s «at» iter1 out1)
    (iter, out)

/-- [serac::nonces::share_of]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.share_of
  (shares : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (s : Std.Usize)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let b ← core.slice.Slice.is_empty shares
  if b
  then ok (alloc.vec.Vec.new Std.U32)
  else
    let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.NONCE
    nonces.share_of_loop { start := 0#usize, «end» := profile.NONCE } shares s
      «at» out

/-- [serac::nonces::{serac::nonces::Batch}::begin]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.Batch.begin
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (request : seed_engine.name.Request)
  (limits : view.Limits) (p : (Std.U32 × Std.Usize)) (rules : Std.U64) :
  Result (core.result.Result (nonces.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (signers, count) := p
  let r ← nonces.Layout.new limits keys.terms signers request.preparers count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (layout, plan) := val
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 request.kid
        share.group.kid
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      if keys.me != share.me
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        if request.outsiders != 0#u32
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let r1 ← seed_engine.run.Run.start keys salt request s plan
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (run, out) := val1
            ok (core.result.Result.Ok ({ run, layout }, out))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (nonces.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (nonces.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [serac::nonces::{serac::nonces::Batch}::start]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.Batch.start
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (request : seed_engine.name.Request)
  (limits : view.Limits) (signers : Std.U32) (count : Std.Usize) :
  Result (core.result.Result (nonces.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  nonces.Batch.begin share keys salt request limits (signers, count) 0#u64

/-- [serac::nonces::{serac::nonces::Batch}::work]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.Batch.work_loop.body
  (v : alloc.vec.Vec nonces.Slot) (share : key.Share)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (state : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (core.result.Result Unit seed_engine.Abort)) (seed_engine.run.Run ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, state))
  | some s =>
    let b ← core.result.Result.is_ok state
    if b
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nonces.Slot)
          v s
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U64)) share.ring s
      let s2 := alloc.vec.Vec.deref v1
      let (state1, r1) ← nonces.work r s1 s2
      ok (cont (iter1, r1, state1))
    else ok (cont (iter1, r, state))

/-- [serac::nonces::{serac::nonces::Batch}::work]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.Batch.work_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec nonces.Slot) (share : key.Share)
  (state : core.result.Result Unit seed_engine.Abort) :
  Result (seed_engine.run.Run × (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, r1, state1) => nonces.Batch.work_loop.body v share iter1 r1
      state1)
    (iter, r, state)

/-- [serac::nonces::{serac::nonces::Batch}::work]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.Batch.work
  (self : nonces.Batch) (share : key.Share) :
  Result ((core.result.Result Unit seed_engine.Abort) × nonces.Batch)
  := do
  let i := alloc.vec.Vec.len self.layout.slots
  let (r, state) ←
    nonces.Batch.work_loop { start := 0#usize, «end» := i } self.run
      self.layout.slots share (core.result.Result.Ok ())
  ok (state, { self with run := r })

/-- [serac::nonces::{serac::nonces::Batch}::checked]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.Batch.checked
  (self : nonces.Batch) (share : key.Share) :
  Result ((core.result.Result Unit seed_engine.Abort) × nonces.Batch)
  := do
  let (result, self1) ← nonces.Batch.work self share
  let b ← core.result.Result.is_err result
  if b
  then
    let r ← seed_engine.run.Run.stop self1.run
    ok (result, { self1 with run := r })
  else ok (result, self1)

/-- [serac::nonces::{serac::nonces::Batch}::step]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.Batch.step
  (self : nonces.Batch) (share : key.Share) (keys : seed_engine.keys.Keys)
  (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    nonces.Batch)
  := do
  let (r, r1) ← seed_engine.run.Run.take self.run keys reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r2, self1) ← nonces.Batch.checked { self with run := r1 } share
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

/-- [serac::nonces::{serac::nonces::Batch}::waits_for_verdict]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.Batch.waits_for_verdict (self : nonces.Batch) : Result Bool := do
  seed_engine.run.Run.waits_for_verdict self.run

/-- [serac::nonces::{serac::nonces::Batch}::made]: loop body 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.Batch.made_loop0.body
  (signers : Std.U32) (r : seed_engine.run.Run) (v : alloc.vec.Vec nonces.Slot)
  (g : key.Group) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (shares : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nonces.Slot) v
        s
    let z ← nonces.weighed r s1 s signers i g.profile.scale
    let shares1 ← alloc.vec.Vec.push shares z
    ok (cont (iter1, shares1))

/-- [serac::nonces::{serac::nonces::Batch}::made]: loop 0:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.Batch.made_loop0
  (signers : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (r : seed_engine.run.Run) (v : alloc.vec.Vec nonces.Slot) (g : key.Group)
  (i : Std.Usize)
  (shares : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, shares1) => nonces.Batch.made_loop0.body signers r v g i iter1
      shares1)
    (iter, shares)

/-- [serac::nonces::{serac::nonces::Batch}::made]: loop body 1:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop_body]
def _root_.serac.nonces.Batch.made_loop1.body
  (signers : Std.U32) (preparers : Std.U32) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec nonces.Slot) (slots : Std.Usize)
  (shares : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec items.Nonce) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Nonce)) (alloc.vec.Vec items.Nonce))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let s ← y % slots
    let «at» ← y / slots
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nonces.Slot) v
        s
    let u ← nonces.product r s1 «at»
    let s2 := alloc.vec.Vec.deref shares
    let v1 ← nonces.share_of s2 s «at»
    let out1 ←
      alloc.vec.Vec.push out ({ signers, preparers, share := v1, u } :
        items.Nonce)
    ok (cont (iter1, out1))

/-- [serac::nonces::{serac::nonces::Batch}::made]: loop 1:
    Source: 'serac/src/nonces.rs' -/
@[rust_loop]
def _root_.serac.nonces.Batch.made_loop1
  (signers : Std.U32) (preparers : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec nonces.Slot) (slots : Std.Usize)
  (shares : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (out : alloc.vec.Vec items.Nonce) :
  Result (alloc.vec.Vec items.Nonce)
  := do
  loop
    (fun (iter1, out1) => nonces.Batch.made_loop1.body signers preparers r v
      slots shares iter1 out1)
    (iter, out)

/-- [serac::nonces::{serac::nonces::Batch}::made]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.Batch.made
  (self : nonces.Batch) (share : key.Share) :
  Result (alloc.vec.Vec items.Nonce)
  := do
  let p ← seed_engine.run.Run.impl.plan self.run
  let t ← seed_engine.program.Plan.impl.terms p
  let (signers, preparers) := self.layout.sets
  let out := alloc.vec.Vec.with_capacity items.Nonce self.layout.count
  let i ← signers >>> share.me
  let i1 ← lift (i &&& 1#u32)
  let i2 ←
    if i1 = 1#u32
    then ok (alloc.vec.Vec.len self.layout.slots)
    else ok 0#usize
  let shares ←
    nonces.Batch.made_loop0 signers { start := 0#usize, «end» := i2 } 
      self.run self.layout.slots share.group share.me (alloc.vec.Vec.new
      (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  nonces.Batch.made_loop1 signers preparers
    { start := 0#usize, «end» := self.layout.count } self.run self.layout.slots
    t.slots shares out

/-- [serac::nonces::{serac::nonces::Batch}::finish]:
    Source: 'serac/src/nonces.rs' -/
def _root_.serac.nonces.Batch.finish
  (self : nonces.Batch) (share : key.Share) (reply : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec
    items.Nonce)) seed_engine.Abort)
  := do
  let (r, r1) ← seed_engine.run.Run.finish self.run reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← nonces.Batch.made { self with run := r1 } share
    ok (core.result.Result.Ok (val, v))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × (alloc.vec.Vec items.Nonce))
      (core.convert.FromSame seed_engine.Abort) residual

end serac
