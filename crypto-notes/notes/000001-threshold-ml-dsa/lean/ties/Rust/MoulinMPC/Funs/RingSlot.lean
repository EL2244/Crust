-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.RingMod
import Rust.MoulinMPC.Funs.RingNtt
import Rust.MoulinMPC.Funs.RingPrime
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::ring::slot::ZETA]
    Source: 'moulin/mpc/src/ring/slot.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.ring.slot.ZETA : Result Std.U64 := do
  let i ← moulin_core.field.P
  let i1 ← i - 1#u64
  let i2 ← lift (UScalar.cast .U64 ring.N)
  let i3 ← 2#u64 * i2
  let i4 ← i1 / i3
  let i5 ← moulin_core.field.P
  ring.prime.power 7#u64 i4 i5

/-- [moulin_mpc::ring::slot::SLOTS]
    Source: 'moulin/mpc/src/ring/slot.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.ring.slot.SLOTS : Result ring.ntt.Ntt := do
  let i ← moulin_core.field.P
  let i1 ← ring.slot.ZETA
  ring.ntt.Ntt.new i i1

/-- [moulin_mpc::ring::slot::from_slots]: loop body 0:
    Source: 'moulin/mpc/src/ring/slot.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.slot.from_slots_loop0.body
  (slots : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← ring.ntt.reversed i
    let f ← Slice.index_usize slots i1
    let i2 ← moulin_core.field.Fp.value f
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) values
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let v1 := index_mut_back i2
    let values1 := deref_mut_back v1
    ok (cont (iter1, values1))

/-- [moulin_mpc::ring::slot::from_slots]: loop 0:
    Source: 'moulin/mpc/src/ring/slot.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.slot.from_slots_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : Slice moulin_core.field.Fp)
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, values1) => ring.slot.from_slots_loop0.body slots iter1
      values1)
    (iter, values)

/-- [moulin_mpc::ring::slot::from_slots]: loop body 1:
    Source: 'moulin/mpc/src/ring/slot.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.slot.from_slots_loop1.body
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) values
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i2 ← moulin_core.field.P
    let i3 ← ring.ntt.less i1 i2
    let p ← ring.prime.FIELD
    let i4 ← ring.prime.Prime.centre p i3
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v1 i
    let v2 := index_mut_back i4
    let x1 := deref_mut_back v2
    ok (cont (iter1, x1))

/-- [moulin_mpc::ring::slot::from_slots]: loop 1:
    Source: 'moulin/mpc/src/ring/slot.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.slot.from_slots_loop1
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, x1) => ring.slot.from_slots_loop1.body values iter1 x1)
    (iter, x)

/-- [moulin_mpc::ring::slot::from_slots]:
    Source: 'moulin/mpc/src/ring/slot.rs' -/
def _root_.moulin_mpc.ring.slot.from_slots
  (slots : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i := Slice.len slots
  massert (i = ring.N)
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 ring.N
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let values1 ←
    ring.slot.from_slots_loop0 { start := 0#usize, «end» := ring.N } slots
      values
  let n ← ring.slot.SLOTS
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) values1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← ring.ntt.Ntt.backward n s
  let v2 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 ring.N
  let x ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v2
  let v3 := deref_mut_back1 s1
  let values2 := deref_mut_back v3
  ring.slot.from_slots_loop1 { start := 0#usize, «end» := ring.N } values2 x

/-- [moulin_mpc::ring::slot::slots]: loop body 0:
    Source: 'moulin/mpc/src/ring/slot.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.slot.slots_loop0.body
  (x : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← Slice.index_usize x i
    let p ← ring.prime.FIELD
    let i2 ← ring.prime.Prime.of p i1
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) values
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let v1 := index_mut_back i2
    let values1 := deref_mut_back v1
    ok (cont (iter1, values1))

/-- [moulin_mpc::ring::slot::slots]: loop 0:
    Source: 'moulin/mpc/src/ring/slot.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.slot.slots_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64)
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, values1) => ring.slot.slots_loop0.body x iter1 values1)
    (iter, values)

/-- [moulin_mpc::ring::slot::slots]: loop body 1:
    Source: 'moulin/mpc/src/ring/slot.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.slot.slots_loop1.body
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) values
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let f ← moulin_core.field.Fp.reduce i1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots
    let i2 ← ring.ntt.reversed i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i2
    let v2 := index_mut_back f
    let slots1 := deref_mut_back v2
    ok (cont (iter1, slots1))

/-- [moulin_mpc::ring::slot::slots]: loop 1:
    Source: 'moulin/mpc/src/ring/slot.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.slot.slots_loop1
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, slots1) => ring.slot.slots_loop1.body values iter1 slots1)
    (iter, slots)

/-- [moulin_mpc::ring::slot::slots]:
    Source: 'moulin/mpc/src/ring/slot.rs' -/
def _root_.moulin_mpc.ring.slot.slots
  (x : Slice Std.I64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len x
  massert (i = ring.N)
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 ring.N
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let values1 ←
    ring.slot.slots_loop0 { start := 0#usize, «end» := ring.N } x values
  let n ← ring.slot.SLOTS
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) values1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← ring.ntt.Ntt.forward n s ring.N
  let v2 ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO ring.N
  let slots ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let v3 := deref_mut_back1 s1
  let values2 := deref_mut_back v3
  ring.slot.slots_loop1 { start := 0#usize, «end» := ring.N } values2 slots

end moulin_mpc
