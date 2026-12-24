-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
import Rust.SeedEngineAccount.Funs.CheckProve
import Rust.SeedEngineAccount.Funs.FirmAccount
import Rust.SeedEngineAccount.Funs.FirmAccountForms
import Rust.SeedEngineAccount.Funs.FirmAccountSheet
import Rust.SeedEngineAccount.Funs.FirmProbe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::account::shape::coins]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.coins
  (h : Array Std.U8 64#usize) : Result mldsa.keccak.Stream := do
  let s ← lift (Array.to_slice h)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  hash.oracle (Rust.toStr "seed-engine/firm-account-coins") s1

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::at]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.Shape.at_loop.body
  (a : Array (alloc.vec.Vec Std.Usize) 6#usize) (ring : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← Array.index_usize a ring
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let i1 ← 2#usize * i
    let i2 ← i1 - 2#usize
    let out1 ← out + i2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::at]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.Shape.at_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.Usize) 6#usize) (ring : Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => firm.account.shape.Shape.at_loop.body a ring iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::at]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.at
  (self : firm.account.shape.Shape) (ring : Std.Usize) (level : Std.Usize) :
  Result Std.Usize
  := do
  let i ← 1#usize + ring
  let out ← Array.index_usize self.inputs i
  firm.account.shape.Shape.at_loop { start := 0#usize, «end» := level }
    self.blocks ring out

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::last]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.last
  (self : firm.account.shape.Shape) (masks : Slice store.Data)
  (ring : Std.Usize) :
  Result store.Data
  := do
  let v ← Array.index_usize self.blocks ring
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then ok store.Data.None
  else
    let i ← 1#usize + ring
    let d ← Slice.index_usize masks i
    let v1 ← Array.index_usize self.blocks ring
    let i1 := alloc.vec.Vec.len v1
    let i2 ← firm.account.shape.Shape.at self ring i1
    firm.account.forms.cut d i2 1#usize

/-- [seed_engine::firm::account::shape::lasts]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.lasts
  (shape : firm.account.shape.Shape) (masks : Slice store.Data) :
  Result (Array store.Data 6#usize)
  := do
  let k1 ← firm.account.shape.Shape.last shape masks 0#usize
  let f ← firm.account.shape.Shape.last shape masks 1#usize
  let p ← firm.account.shape.Shape.last shape masks 2#usize
  let d ← firm.account.shape.Shape.last shape masks 3#usize
  let d1 ← firm.account.shape.Shape.last shape masks 4#usize
  let d2 ← firm.account.shape.Shape.last shape masks 5#usize
  ok (Array.make 6#usize [ k1, f, p, d, d1, d2 ])

/-- [seed_engine::firm::account::shape::HEAD]
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.account.shape.HEAD : Std.Usize := 131#usize

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::tail]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.Shape.tail_loop.body
  (a : Array (alloc.vec.Vec Std.Usize) 6#usize) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let ring ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let r ← Array.index_usize check.prove.RINGS ring
    let i1 ← program.Ring.bytes r 1#usize
    let v1 ← Array.index_usize a ring
    let b ← alloc.vec.Vec.is_empty Global v1
    let i2 ← lift (UScalar.cast_fromBool .Usize (¬ b))
    let i3 ← 1#usize + i2
    let i4 ← i1 * i3
    let out1 ← out + i4
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::tail]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.Shape.tail_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.Usize) 6#usize) (v : alloc.vec.Vec Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => firm.account.shape.Shape.tail_loop.body a v iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::tail]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.tail
  (self : firm.account.shape.Shape) : Result Std.Usize := do
  let i ← self.levels + 2#usize
  let i1 ← 64#usize * i
  let out ← firm.account.shape.HEAD + i1
  let i2 := alloc.vec.Vec.len self.rings
  firm.account.shape.Shape.tail_loop { start := 0#usize, «end» := i2 }
    self.blocks self.rings out

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::head]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.Shape.head_loop.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rings : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rings)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← 1#u8 <<< i1
    let rings1 ← lift (rings ||| i2)
    ok (cont (iter1, rings1))

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::head]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.Shape.head_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (rings : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, rings1) => firm.account.shape.Shape.head_loop.body v iter1
      rings1)
    (iter, rings)

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::head]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.head
  (self : firm.account.shape.Shape) (j : Std.Usize) :
  Result (Array Std.U8 3#usize)
  := do
  let i := alloc.vec.Vec.len self.rings
  let rings ←
    firm.account.shape.Shape.head_loop { start := 0#usize, «end» := i }
      self.rings 0#u8
  let i1 ← lift (UScalar.cast .U8 j)
  let i2 ← lift (UScalar.cast .U8 self.levels)
  ok (Array.make 3#usize [ i1, i2, rings ])

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::rings]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.Shape.impl.rings_loop.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec program.Ring) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Ring)) (alloc.vec.Vec program.Ring))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let r ← Array.index_usize check.prove.RINGS i1
    let out1 ← alloc.vec.Vec.push out r
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::rings]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.Shape.impl.rings_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec program.Ring) :
  Result (alloc.vec.Vec program.Ring)
  := do
  loop
    (fun (iter1, out1) => firm.account.shape.Shape.impl.rings_loop.body v iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::rings]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.impl.rings
  (self : firm.account.shape.Shape) : Result (alloc.vec.Vec program.Ring) := do
  let i := alloc.vec.Vec.len self.rings
  firm.account.shape.Shape.impl.rings_loop { start := 0#usize, «end» := i }
    self.rings (alloc.vec.Vec.new program.Ring)

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::asks]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.Shape.asks_loop.body
  (a : Array Std.Usize 7#usize) (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (asks : alloc.vec.Vec (program.Ring × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Ring × Std.Usize))) (alloc.vec.Vec (program.Ring × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done asks)
  | some i1 =>
    let v1 ← Array.index_usize a1 i1
    let len := alloc.vec.Vec.len v1
    let r ← Array.index_usize check.prove.RINGS i1
    let i2 ←
      firm.account.shape.Shape.at
        { inputs := a, blocks := a1, levels := i, rings := v } i1 len
    let i3 ← lift (UScalar.cast_fromBool .Usize (len > 0#usize))
    let i4 ← i2 + i3
    let asks1 ← alloc.vec.Vec.push asks (r, i4)
    ok (cont (iter1, asks1))

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::asks]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.Shape.asks_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 7#usize)
  (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize)
  (asks : alloc.vec.Vec (program.Ring × Std.Usize)) :
  Result (alloc.vec.Vec (program.Ring × Std.Usize))
  := do
  loop
    (fun (iter1, asks1) => firm.account.shape.Shape.asks_loop.body a a1 i v
      iter1 asks1)
    (iter, asks)

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::asks]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.asks
  (self : firm.account.shape.Shape) :
  Result (alloc.vec.Vec (program.Ring × Std.Usize))
  := do
  let i ← Array.index_usize self.inputs 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (program.Ring.Short, i) ] :
      Array (program.Ring × Std.Usize) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  firm.account.shape.Shape.asks_loop
    { start := 0#usize, «end» := check.prove.COUNT } self.inputs self.blocks
    self.levels self.rings ret

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::masks]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.masks
  (self : firm.account.shape.Shape) (keys1 : keys.Keys) (j : Std.Usize)
  (statement : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec store.Data)
  := do
  let v ← firm.account.shape.Shape.asks self
  let s := alloc.vec.Vec.deref v
  firm.probe.masks keys1 j statement s

/-- [seed_engine::firm::account::shape::deepest]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.deepest_loop.body
  (blocks : Array (alloc.vec.Vec Std.Usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (levels : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done levels)
  | some i =>
    let v ← Array.index_usize blocks i
    let i1 := alloc.vec.Vec.len v
    let levels1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize levels i1
    ok (cont (iter1, levels1))

/-- [seed_engine::firm::account::shape::deepest]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.deepest_loop
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Array (alloc.vec.Vec Std.Usize) 6#usize) (levels : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, levels1) => firm.account.shape.deepest_loop.body blocks iter1
      levels1)
    (iter, levels)

/-- [seed_engine::firm::account::shape::deepest]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.shape.deepest
  (blocks : Array (alloc.vec.Vec Std.Usize) 6#usize) : Result Std.Usize := do
  firm.account.shape.deepest_loop
    { start := 0#usize, «end» := check.prove.COUNT } blocks 0#usize

/-- [seed_engine::firm::account::shape::counted]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.counted_loop.body
  (sizes : Array (Array Std.Usize 3#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (inputs : Array Std.Usize 7#usize)
  (rings : alloc.vec.Vec Std.Usize) (all : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    7#usize) × (alloc.vec.Vec Std.Usize) × Std.Usize) ((Array Std.Usize
    7#usize) × (alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (inputs, rings, all))
  | some i =>
    let a ← Array.index_usize sizes i
    let rows ← Array.index_usize a 0#usize
    let a1 ← Array.index_usize sizes i
    let products ← Array.index_usize a1 1#usize
    let a2 ← Array.index_usize sizes i
    let i1 ← Array.index_usize a2 2#usize
    let i2 ← 1#usize + i
    let a3 ← Array.update inputs i2 i1
    let rings1 ←
      if rows > 0#usize
      then alloc.vec.Vec.push rings i
      else ok rings
    let i3 ← rows + products
    let all1 ← all + i3
    ok (cont (iter1, a3, rings1, all1))

/-- [seed_engine::firm::account::shape::counted]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.counted_loop
  (iter : core.ops.range.Range Std.Usize)
  (sizes : Array (Array Std.Usize 3#usize) 6#usize)
  (inputs : Array Std.Usize 7#usize) (rings : alloc.vec.Vec Std.Usize)
  (all : Std.Usize) :
  Result ((Array Std.Usize 7#usize) × (alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, inputs1, rings1, all1) => firm.account.shape.counted_loop.body
      sizes iter1 inputs1 rings1 all1)
    (iter, inputs, rings, all)

/-- [seed_engine::firm::account::shape::counted]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.counted
  (sizes : Array (Array Std.Usize 3#usize) 6#usize) (shorts : Std.Usize) :
  Result ((Array Std.Usize 7#usize) × (alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  let inputs := Array.repeat 7#usize shorts
  firm.account.shape.counted_loop
    { start := 0#usize, «end» := check.prove.COUNT } sizes inputs
    (alloc.vec.Vec.new Std.Usize) 0#usize

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::of]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.of
  (book : check.prove.Book) :
  Result (core.result.Result firm.account.shape.Shape Abort)
  := do
  let sizes ← check.prove.Book.sizes book
  let blocks ← check.prove.Book.blocks book
  let t ← firm.account.shape.counted sizes book.shorts
  let levels ← firm.account.shape.deepest blocks
  let (inputs, rings, all) := t
  let b ← alloc.vec.Vec.is_empty Global rings
  if b
  then ok (core.result.Result.Err Abort.Order)
  else
    let i ← firm.account.MOST
    if all > i
    then ok (core.result.Result.Err Abort.Order)
    else ok (core.result.Result.Ok { inputs, blocks, levels, rings })

/-- [seed_engine::firm::account::shape::summary]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.summary
  (kid : Array Std.U8 64#usize) (case : Slice Std.U8) (tail : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice kid)
  let i := Slice.len case
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, case, tail ]))
  hash.digest (Rust.toStr "seed-engine/firm-summary") s2

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::kept]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.kept
  (self : firm.account.shape.Shape) (masks : Slice store.Data)
  (ring : Std.Usize) (level : Std.Usize) :
  Result store.Data
  := do
  let i ← 1#usize + ring
  let d ← Slice.index_usize masks i
  let i1 ← firm.account.shape.Shape.at self ring level
  let v ← Array.index_usize self.blocks ring
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
      level
  let i3 ← 2#usize * i2
  let i4 ← i3 - 2#usize
  firm.account.forms.cut d i1 i4

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::has]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.has
  (self : firm.account.shape.Shape) (ring : Std.Usize) (level : Std.Usize) :
  Result Bool
  := do
  let v ← Array.index_usize self.blocks ring
  let i := alloc.vec.Vec.len v
  ok (level < i)

/-- [seed_engine::firm::account::shape::step]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.step
  (before : Array Std.U8 64#usize) (part : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice before)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, part ]))
  hash.digest (Rust.toStr "seed-engine/firm-account") s1

/-- [seed_engine::firm::account::shape::INPUTS]
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.account.shape.INPUTS : Result (Array program.Ring 7#usize) := do
  let r ← Array.index_usize check.prove.RINGS 0#usize
  let r1 ← Array.index_usize check.prove.RINGS 1#usize
  let r2 ← Array.index_usize check.prove.RINGS 2#usize
  let r3 ← Array.index_usize check.prove.RINGS 3#usize
  let r4 ← Array.index_usize check.prove.RINGS 4#usize
  let r5 ← Array.index_usize check.prove.RINGS 5#usize
  ok (Array.make 7#usize [ program.Ring.Short, r, r1, r2, r3, r4, r5 ])

/-- [seed_engine::firm::account::shape::take]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.take_loop.body
  (part : Array Std.Usize 7#usize) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data) × Std.Usize) (core.result.Result (alloc.vec.Vec store.Data)
    Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let a ← firm.account.shape.INPUTS
    let r ← Array.index_usize a i
    let i1 ← Array.index_usize part i
    let len ← program.Ring.bytes r i1
    let a1 ← firm.account.shape.INPUTS
    let r1 ← Array.index_usize a1 i
    let i2 ← Array.index_usize part i
    let i3 ← «at» + len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «at», «end» := i3 }
    let r2 ← store.Data.decode r1 i2 s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      let at1 ← «at» + len
      ok (cont (iter1, out1, at1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec store.Data) (core.convert.FromSame Abort) residual
      ok (done r3)

/-- [seed_engine::firm::account::shape::take]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.take_loop
  (iter : core.ops.range.Range Std.Usize) (part : Array Std.Usize 7#usize)
  (b : Slice Std.U8) (out : alloc.vec.Vec store.Data) («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  loop
    (fun (iter1, out1, at1) => firm.account.shape.take_loop.body part b iter1
      out1 at1)
    (iter, out, «at»)

/-- [seed_engine::firm::account::shape::take]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.take
  (part : Array Std.Usize 7#usize) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  let i ← 1#usize + check.prove.COUNT
  let out := alloc.vec.Vec.with_capacity store.Data i
  let i1 ← 1#usize + check.prove.COUNT
  firm.account.shape.take_loop { start := 0#usize, «end» := i1 } part b out
    0#usize

/-- [seed_engine::firm::account::shape::bytes]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.bytes_loop.body
  (part : Array Std.Usize 7#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← firm.account.shape.INPUTS
    let r ← Array.index_usize a i
    let i1 ← Array.index_usize part i
    let i2 ← program.Ring.bytes r i1
    let out1 ← out + i2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::shape::bytes]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (part : Array Std.Usize 7#usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => firm.account.shape.bytes_loop.body part iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::shape::bytes]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.bytes
  (part : Array Std.Usize 7#usize) : Result Std.Usize := do
  let i ← 1#usize + check.prove.COUNT
  firm.account.shape.bytes_loop { start := 0#usize, «end» := i } part 0#usize

/-- [seed_engine::firm::account::shape::put_all]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.put_all_loop.body
  (all : Slice (program.Ring × store.Data))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (r, _) ← Slice.index_usize all i
    let (_, d) ← Slice.index_usize all i
    let out1 ← firm.account.forms.put out r d
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::shape::put_all]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.put_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : Slice (program.Ring × store.Data)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.account.shape.put_all_loop.body all iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::shape::put_all]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.put_all
  (all : Slice (program.Ring × store.Data)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len all
  firm.account.shape.put_all_loop { start := 0#usize, «end» := i } all
    (alloc.vec.Vec.new Std.U8)

/-- [seed_engine::firm::account::shape::statement]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.statement
  (kid : Array Std.U8 64#usize) (case : Slice Std.U8)
  (shadow : firm.account.sheet.Sheet) :
  Result (Array Std.U8 64#usize)
  := do
  let v ← check.prove.Book.constants shadow.book
  let s := alloc.vec.Vec.deref v
  let b ← firm.account.shape.put_all s
  let i := Slice.len case
  let i1 ← lift (UScalar.cast .U32 i)
  let len ← lift (core.num.U32.to_le_bytes i1)
  let s1 ← lift (Array.to_slice kid)
  let i2 ← lift (UScalar.cast .U8 shadow.j)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  let a ← firm.account.sheet.Sheet.form shadow
  let s3 ← lift (Array.to_slice a)
  let s4 ← lift (Array.to_slice len)
  let s5 := alloc.vec.Vec.deref b
  let s6 ←
    lift (Array.to_slice (Array.make 6#usize [ s1, s2, s3, s4, case, s5 ]))
  hash.digest (Rust.toStr "seed-engine/firm-statement") s6

/-- [seed_engine::firm::account::shape::noughts]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.noughts : Result (Array store.Data 6#usize) := do
  let r ← Array.index_usize check.prove.RINGS 0#usize
  let k1 ← firm.mirror.zeros r 1#usize 1#usize
  let r1 ← Array.index_usize check.prove.RINGS 1#usize
  let f ← firm.mirror.zeros r1 1#usize 1#usize
  let r2 ← Array.index_usize check.prove.RINGS 2#usize
  let p ← firm.mirror.zeros r2 1#usize 1#usize
  let r3 ← Array.index_usize check.prove.RINGS 3#usize
  let d ← firm.mirror.zeros r3 1#usize 1#usize
  let r4 ← Array.index_usize check.prove.RINGS 4#usize
  let d1 ← firm.mirror.zeros r4 1#usize 1#usize
  let r5 ← Array.index_usize check.prove.RINGS 5#usize
  let d2 ← firm.mirror.zeros r5 1#usize 1#usize
  ok (Array.make 6#usize [ k1, f, p, d, d1, d2 ])

/-- [seed_engine::firm::account::shape::count_in]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.count_in
  (blocks : Slice Std.Usize) (l : Std.Usize) (levels : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len blocks
  if l < i
  then let i1 ← Slice.index_usize blocks l
       let i2 ← 2#usize * i1
       i2 - 2#usize
  else
    if l = levels
    then
      let b ← core.slice.Slice.is_empty blocks
      ok (UScalar.cast_fromBool .Usize (¬ b))
    else ok 0#usize

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::part]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.Shape.part_loop.body
  (self : firm.account.shape.Shape) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    7#usize)) (Array Std.Usize 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Array.index_usize self.blocks i
    let s := alloc.vec.Vec.deref v
    let i1 ← firm.account.shape.count_in s l self.levels
    let i2 ← 1#usize + i
    let a ← Array.update out i2 i1
    ok (cont (iter1, a))

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::part]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.Shape.part_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.shape.Shape)
  (l : Std.Usize) (out : Array Std.Usize 7#usize) :
  Result (Array Std.Usize 7#usize)
  := do
  loop
    (fun (iter1, out1) => firm.account.shape.Shape.part_loop.body self l iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::part]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.part
  (self : firm.account.shape.Shape) (l : Std.Usize) :
  Result (Array Std.Usize 7#usize)
  := do
  let out := Array.repeat 7#usize 0#usize
  firm.account.shape.Shape.part_loop
    { start := 0#usize, «end» := check.prove.COUNT } self l out

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::parts]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.Shape.parts_loop.body
  (a : Array Std.Usize 7#usize) (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 7#usize))) (alloc.vec.Vec (Array Std.Usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a2 ←
      firm.account.shape.Shape.part
        { inputs := a, blocks := a1, levels := i, rings := v } l
    let out1 ← alloc.vec.Vec.push out a2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::parts]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.Shape.parts_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 7#usize)
  (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec (Array Std.Usize 7#usize))
  :
  Result (alloc.vec.Vec (Array Std.Usize 7#usize))
  := do
  loop
    (fun (iter1, out1) => firm.account.shape.Shape.parts_loop.body a a1 i v
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::shape::{seed_engine::firm::account::shape::Shape}::parts]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.Shape.parts
  (self : firm.account.shape.Shape) :
  Result (alloc.vec.Vec (Array Std.Usize 7#usize))
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ self.inputs ] : Array (Array
      Std.Usize 7#usize) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i ← self.levels + 1#usize
  firm.account.shape.Shape.parts_loop { start := 0#usize, «end» := i }
    self.inputs self.blocks self.levels self.rings ret

/-- [seed_engine::firm::account::shape::all_bytes]: loop body 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.shape.all_bytes_loop.body
  (parts : Slice (Array Std.Usize 7#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize parts l
    let i ← firm.account.shape.bytes a
    let out1 ← out + i
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::shape::all_bytes]: loop 0:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.shape.all_bytes_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Array Std.Usize 7#usize)) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => firm.account.shape.all_bytes_loop.body parts iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::account::shape::all_bytes]:
    Source: 'seed-engine/src/firm/account/shape.rs' -/
def _root_.seed_engine.firm.account.shape.all_bytes
  (parts : Slice (Array Std.Usize 7#usize)) (first : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len parts
  firm.account.shape.all_bytes_loop { start := 0#usize, «end» := i } parts
    first

end seed_engine
