-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Primes
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Funs.WeightsPlain
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_leaf]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_leaf_loop.body
  (leaf : registered.Leaf) (weights1 : Slice fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (first : fp.Fp) (second : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp × fp.Fp) (fp.Fp
    × fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, second))
  | some c =>
    let f ← Slice.index_usize weights1 c
    let i ← Array.index_usize leaf.digest c
    let f1 ← fp.Fp.scale f i
    let first1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add first f1
    let f2 ← Slice.index_usize weights1 c
    let i1 ← registered.DIGEST_COLUMNS / 2#usize
    let i2 ← i1 + c
    let i3 ← Array.index_usize leaf.digest i2
    let f3 ← fp.Fp.scale f2 i3
    let second1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add second f3
    ok (cont (iter1, first1, second1))

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_leaf]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_leaf_loop
  (iter : core.ops.range.Range Std.Usize) (leaf : registered.Leaf)
  (weights1 : Slice fp.Fp) (first : fp.Fp) (second : fp.Fp) :
  Result (fp.Fp × fp.Fp)
  := do
  loop
    (fun (iter1, first1, second1) =>
      registered.rounds.plain.digest_leaf_loop.body leaf weights1 iter1 first1
      second1)
    (iter, first, second)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_leaf]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_leaf
  (leaf : registered.Leaf) (weights1 : Slice fp.Fp) : Result fp.Fp := do
  let i ← registered.DIGEST_COLUMNS / 2#usize
  let (first, second) ←
    registered.rounds.plain.digest_leaf_loop { start := 0#usize, «end» := i }
      leaf weights1 fp.Fp.ZERO fp.Fp.ZERO
  let f ← fp.Fp.times_x second
  fp.Fp.Insts.CoreOpsArithAddFpFp.add first f

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_leaves]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_leaves_loop.body
  (leaves : Slice registered.Leaf) (weights1 : Slice fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    fp.Fp)) (alloc.vec.Vec fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize leaves i
    let f ← registered.rounds.plain.digest_leaf l weights1
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_leaves]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_leaves_loop
  (iter : core.ops.range.Range Std.Usize) (leaves : Slice registered.Leaf)
  (weights1 : Slice fp.Fp) (out : alloc.vec.Vec fp.Fp) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  loop
    (fun (iter1, out1) => registered.rounds.plain.digest_leaves_loop.body
      leaves weights1 iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_leaves]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_leaves
  (leaves : Slice registered.Leaf) (weights1 : Slice fp.Fp) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  let i := Slice.len leaves
  registered.rounds.plain.digest_leaves_loop { start := 0#usize, «end» := i }
    leaves weights1 (alloc.vec.Vec.new fp.Fp)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_leaf]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_leaf_loop.body
  (leaf : registered.Leaf) (weights1 : Slice fq.F)
  (iter : core.ops.range.Range Std.Usize) (sum : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let f ← Slice.index_usize weights1 c
    let i ← Array.index_usize leaf.ring c
    let f1 ← fq.F.scale f i
    let sum1 ← fq.F.Insts.CoreOpsArithAddFF.add sum f1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_leaf]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_leaf_loop
  (iter : core.ops.range.Range Std.Usize) (leaf : registered.Leaf)
  (weights1 : Slice fq.F) (sum : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, sum1) => registered.rounds.plain.ring_leaf_loop.body leaf
      weights1 iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_leaf]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_leaf
  (leaf : registered.Leaf) (weights1 : Slice fq.F) : Result fq.F := do
  registered.rounds.plain.ring_leaf_loop
    { start := 0#usize, «end» := registered.RING_COLUMNS } leaf weights1
    fq.F.ZERO

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_leaves]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_leaves_loop.body
  (leaves : Slice registered.Leaf) (weights1 : Slice fq.F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize leaves i
    let f ← registered.rounds.plain.ring_leaf l weights1
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_leaves]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_leaves_loop
  (iter : core.ops.range.Range Std.Usize) (leaves : Slice registered.Leaf)
  (weights1 : Slice fq.F) (out : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, out1) => registered.rounds.plain.ring_leaves_loop.body leaves
      weights1 iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_leaves]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_leaves
  (leaves : Slice registered.Leaf) (weights1 : Slice fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  let i := Slice.len leaves
  registered.rounds.plain.ring_leaves_loop { start := 0#usize, «end» := i }
    leaves weights1 (alloc.vec.Vec.new fq.F)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_power]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_power_loop.body
  (point : Slice fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (product : fp.Fp) (square : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp × Std.U64)
    fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some b =>
    let f ← Slice.index_usize point b
    let f1 ← fp.Fp.ONE
    let f2 ← fp.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f
    let f3 ← Slice.index_usize point b
    let f4 ← fp.Fp.scale f3 square
    let f5 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f2 f4
    let product1 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul product f5
    let square1 ← fp.mulp square square
    ok (cont (iter1, product1, square1))

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_power]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_power_loop
  (iter : core.ops.range.Range Std.Usize) (point : Slice fp.Fp)
  (product : fp.Fp) (square : Std.U64) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, product1, square1) =>
      registered.rounds.plain.digest_power_loop.body point iter1 product1
      square1)
    (iter, product, square)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_power]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_power
  (x : Std.U64) (point : Slice fp.Fp) : Result fp.Fp := do
  let product ← fp.Fp.ONE
  let i := Slice.len point
  registered.rounds.plain.digest_power_loop { start := 0#usize, «end» := i }
    point product x

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_powers]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_powers_loop.body
  («at» : Slice Std.U64) (point : Slice fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    fp.Fp)) (alloc.vec.Vec fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize «at» i
    let f ← registered.rounds.plain.digest_power i1 point
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_powers]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_powers_loop
  (iter : core.ops.range.Range Std.Usize) («at» : Slice Std.U64)
  (point : Slice fp.Fp) (out : alloc.vec.Vec fp.Fp) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  loop
    (fun (iter1, out1) => registered.rounds.plain.digest_powers_loop.body «at»
      point iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::digest_powers]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.digest_powers
  («at» : Slice Std.U64) (point : Slice fp.Fp) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  let i := Slice.len «at»
  registered.rounds.plain.digest_powers_loop { start := 0#usize, «end» := i }
    «at» point (alloc.vec.Vec.new fp.Fp)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::{aggregate_flat_verify_registered::registered::rounds::plain::Transform}::total]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.Transform.total
  (self : registered.rounds.plain.Transform) : Result fq.F := do
  let s := alloc.vec.Vec.deref self
  primes.total s

/-- [aggregate_flat_verify_registered::registered::rounds::plain::{aggregate_flat_verify_registered::registered::rounds::plain::Transform}::new]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.Transform.new
  (rho : Array fq.F 8#usize) (xu : Array fq.F 8#usize) :
  Result registered.rounds.plain.Transform
  := do
  let s ← lift (Array.to_slice rho)
  let s1 ← lift (Array.to_slice xu)
  let v ← weights.plain.transform_table s s1
  ok v

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_power]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_power_loop.body
  (point : Slice fq.F) (iter : core.ops.range.Range Std.Usize) (product : fq.F)
  (square : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × Std.U32) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some b =>
    let f ← Slice.index_usize point b
    let f1 ← fq.F.ONE
    let f2 ← fq.F.Insts.CoreOpsArithSubFF.sub f1 f
    let f3 ← Slice.index_usize point b
    let f4 ← fq.F.scale f3 square
    let f5 ← fq.F.Insts.CoreOpsArithAddFF.add f2 f4
    let product1 ← fq.F.Insts.CoreOpsArithMulFF.mul product f5
    let square1 ← fq.mulq square square
    ok (cont (iter1, product1, square1))

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_power]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_power_loop
  (iter : core.ops.range.Range Std.Usize) (point : Slice fq.F) (product : fq.F)
  (square : Std.U32) :
  Result fq.F
  := do
  loop
    (fun (iter1, product1, square1) =>
      registered.rounds.plain.ring_power_loop.body point iter1 product1
      square1)
    (iter, product, square)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_power]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_power
  (x : Std.U32) (point : Slice fq.F) : Result fq.F := do
  let product ← fq.F.ONE
  let i := Slice.len point
  registered.rounds.plain.ring_power_loop { start := 0#usize, «end» := i }
    point product x

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_powers]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_powers_loop.body
  («at» : Slice Std.U32) (point : Slice fq.F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize «at» i
    let f ← registered.rounds.plain.ring_power i1 point
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_powers]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_powers_loop
  (iter : core.ops.range.Range Std.Usize) («at» : Slice Std.U32)
  (point : Slice fq.F) (out : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, out1) => registered.rounds.plain.ring_powers_loop.body «at»
      point iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::ring_powers]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.ring_powers
  («at» : Slice Std.U32) (point : Slice fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  let i := Slice.len «at»
  registered.rounds.plain.ring_powers_loop { start := 0#usize, «end» := i }
    «at» point (alloc.vec.Vec.new fq.F)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::{aggregate_flat_verify_registered::registered::rounds::plain::Transform}::at]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.Transform.at_loop.body
  (v : alloc.vec.Vec fq.F) (weights1 : alloc.vec.Vec fq.F)
  (iter : core.ops.range.Range Std.Usize) (sum : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) weights1
        i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) v i
    let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul f f1
    let sum1 ← fq.F.Insts.CoreOpsArithAddFF.add sum f2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::rounds::plain::{aggregate_flat_verify_registered::registered::rounds::plain::Transform}::at]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.Transform.at_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec fq.F)
  (weights1 : alloc.vec.Vec fq.F) (sum : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, sum1) => registered.rounds.plain.Transform.at_loop.body v
      weights1 iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::rounds::plain::{aggregate_flat_verify_registered::registered::rounds::plain::Transform}::at]:
    Source: 'aggregate/flat-verify/src/registered/rounds/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.rounds.plain.Transform.at
  (self : registered.rounds.plain.Transform) (point : Slice fq.F) :
  Result fq.F
  := do
  let weights1 ← fq.eq_table point
  let i := alloc.vec.Vec.len self
  registered.rounds.plain.Transform.at_loop { start := 0#usize, «end» := i }
    self weights1 fq.F.ZERO

end aggregate_flat_verify_registered
