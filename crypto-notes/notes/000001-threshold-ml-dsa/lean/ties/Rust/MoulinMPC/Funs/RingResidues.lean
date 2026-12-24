-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.RingEvals
import Rust.MoulinMPC.Funs.RingPrime
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::row_mut]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.row_mut
  (self : ring.residues.Residues) (g : Std.Usize) :
  Result ((Slice Std.U64) × (Slice Std.U64 → ring.residues.Residues))
  := do
  let i ← ring.prime.Modulus.first self.modulus
  let «at» ← g - i
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self.rows
  let i1 ← self.len * «at»
  let i2 ← «at» + 1#usize
  let i3 ← self.len * i2
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) v { start := i1, «end» := i3 }
  let back :=
    fun s1 =>
      let v1 := index_mut_back s1
      let s2 := deref_mut_back v1
      { self with rows := s2 }
  ok (s, back)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::zero]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.zero
  (modulus : ring.prime.Modulus) (len : Std.Usize) :
  Result ring.residues.Residues
  := do
  let i ← ring.prime.Modulus.count modulus
  let i1 ← i * len
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  ok { modulus, len, rows := s }

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::row]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.row
  (self : ring.residues.Residues) (g : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i ← ring.prime.Modulus.first self.modulus
  let «at» ← g - i
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self.rows
  let i1 ← self.len * «at»
  let i2 ← «at» + 1#usize
  let i3 ← self.len * i2
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) v
    { start := i1, «end» := i3 }

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::sub]: loop body 1:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.sub_loop0_loop0.body
  (prime : ring.prime.Prime) («from» : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← Slice.index_usize «from» i
    let i3 ← ring.prime.Prime.sub prime i1 i2
    let s ← Slice.update row i i3
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::sub]: loop 1:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.sub_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (prime : ring.prime.Prime)
  («from» : Slice Std.U64) (row : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, row1) => ring.residues.Residues.sub_loop0_loop0.body prime
      «from» iter1 row1)
    (iter, row)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::sub]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.sub_loop0.body
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (self : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let a ← ring.prime.PRIMES
    let prime ← Array.index_usize a g
    let «from» ←
      ring.residues.Residues.row { modulus := m, len := i, rows := s } g
    let (row, row_mut_back) ← ring.residues.Residues.row_mut self g
    let i1 := Slice.len row
    let row1 ←
      ring.residues.Residues.sub_loop0_loop0 { start := 0#usize, «end» := i1 }
        prime «from» row
    let self1 := row_mut_back row1
    ok (cont (iter1, self1))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::sub]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.sub_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ring.residues.Residues)
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, self1) => ring.residues.Residues.sub_loop0.body m i s iter1
      self1)
    (iter, self)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::sub]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.sub
  (self : ring.residues.Residues) (other : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  massert (self.len = other.len)
  let b ← ring.prime.Modulus.holds other.modulus self.modulus
  massert b
  let i ← ring.prime.Modulus.first self.modulus
  let i1 ← ring.prime.Modulus.end self.modulus
  ring.residues.Residues.sub_loop0 { start := i, «end» := i1 } self
    other.modulus other.len other.rows

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::write]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.write_loop.body
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (forms : alloc.vec.Vec moulin_core.pack.Vector)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms k
    let i1 ← ring.prime.Modulus.first m
    let i2 ← i1 + k
    let s1 ←
      ring.residues.Residues.row { modulus := m, len := i, rows := s } i2
    let out1 ← moulin_core.pack.Vector.write_words v out s1
    ok (cont (iter1, out1))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::write]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.write_loop
  (iter : core.ops.range.Range Std.Usize) (m : ring.prime.Modulus)
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (forms : alloc.vec.Vec moulin_core.pack.Vector) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ring.residues.Residues.write_loop.body m i s forms
      iter1 out1)
    (iter, out)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::write]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.write
  (self : ring.residues.Residues) : Result (alloc.vec.Vec Std.U8) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self.rows
  let s := alloc.vec.Vec.deref v
  ct.open_slice core.marker.CopyU64 s
  let forms ← ring.prime.Modulus.vectors self.modulus self.len
  let s1 := alloc.vec.Vec.deref forms
  let i ← moulin_core.pack.len s1
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := alloc.vec.Vec.len forms
  ring.residues.Residues.write_loop { start := 0#usize, «end» := i1 }
    self.modulus self.len self.rows forms out

/-- [moulin_mpc::ring::residues::{impl core::clone::Clone for moulin_mpc::ring::residues::Residues}::clone]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.Insts.CoreCloneClone.clone
  (self : ring.residues.Residues) : Result ring.residues.Residues := do
  let m ← ring.prime.Modulus.Insts.CoreCloneClone.clone self.modulus
  let i ← lift (core.clone.impls.CloneUsize.clone self.len)
  let s ←
    moulin_core.secret.Secret.Insts.CoreCloneClone.clone
      (core.clone.CloneallocvecVec core.clone.CloneU64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self.rows
  ok { modulus := m, len := i, rows := s }

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::centred_row]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.centred_row_loop.body
  (g : Std.Usize) (row : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let i1 ← Slice.index_usize row i
    let i2 ← ring.prime.Prime.centre p i1
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        i
    let v1 := index_mut_back i2
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::centred_row]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.centred_row_loop
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize) (row : Slice Std.U64)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, out1) => ring.residues.Residues.centred_row_loop.body g row
      iter1 out1)
    (iter, out)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::centred_row]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.centred_row
  (self : ring.residues.Residues) (g : Std.Usize) (start : Std.Usize)
  (len : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let s ← ring.residues.Residues.row self g
  let i ← start + len
  let row ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) s { start, «end» := i }
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 len
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  ring.residues.Residues.centred_row_loop { start := 0#usize, «end» := len } g
    row out

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::times]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.times_loop.body
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (e : ring.evals.Evals) (i1 : Std.Usize) (i2 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let a ← ring.prime.PRIMES
    let prime ← Array.index_usize a g
    let a1 ← ring.prime.PRIMES
    let p ← Array.index_usize a1 g
    let i3 ← p.bits - 1#u32
    let bits ← i3 + i2
    let sum ← ring.evals.Sums.zero i1 bits out.len
    let s1 ←
      ring.residues.Residues.centred_row { modulus := m, len := i, rows := s }
        g 0#usize i
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v
    let e1 ← ring.evals.Evals.of i1 bits s2
    let sum1 ← ring.evals.Sums.add_product sum e1 e
    let (s3, row_mut_back) ← ring.residues.Residues.row_mut out g
    let s4 ← ring.evals.Sums.residues sum1 prime s3
    let out1 := row_mut_back s4
    ok (cont (iter1, out1))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::times]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.times_loop
  (iter : core.ops.range.Range Std.Usize) (m : ring.prime.Modulus)
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (e : ring.evals.Evals) (i1 : Std.Usize) (i2 : Std.U32)
  (out : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1) => ring.residues.Residues.times_loop.body m i s e i1 i2
      iter1 out1)
    (iter, out)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::times]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.times
  (self : ring.residues.Residues) (vector : ring.residues.Factor) :
  Result ring.residues.Residues
  := do
  let i ← self.len / vector.columns
  let out ← ring.residues.Residues.zero self.modulus i
  let i1 ← ring.prime.Modulus.first self.modulus
  let i2 ← ring.prime.Modulus.end self.modulus
  ring.residues.Residues.times_loop { start := i1, «end» := i2 } self.modulus
    self.len self.rows vector.evals vector.degree vector.bits out

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::add_integers]: loop body 1:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.add_integers_loop0_loop0.body
  (values : Slice Std.I64) (prime : ring.prime.Prime)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← Slice.index_usize values i
    let i3 ← ring.prime.Prime.of prime i2
    let i4 ← ring.prime.Prime.add prime i1 i3
    let s ← Slice.update row i i4
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::add_integers]: loop 1:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.add_integers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.I64)
  (prime : ring.prime.Prime) (row : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, row1) => ring.residues.Residues.add_integers_loop0_loop0.body
      values prime iter1 row1)
    (iter, row)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::add_integers]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.add_integers_loop0.body
  (values : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (self : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let a ← ring.prime.PRIMES
    let prime ← Array.index_usize a g
    let (row, row_mut_back) ← ring.residues.Residues.row_mut self g
    let i := Slice.len row
    let row1 ←
      ring.residues.Residues.add_integers_loop0_loop0
        { start := 0#usize, «end» := i } values prime row
    let self1 := row_mut_back row1
    ok (cont (iter1, self1))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::add_integers]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.add_integers_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ring.residues.Residues)
  (values : Slice Std.I64) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, self1) => ring.residues.Residues.add_integers_loop0.body
      values iter1 self1)
    (iter, self)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::add_integers]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.add_integers
  (self : ring.residues.Residues) (values : Slice Std.I64) :
  Result ring.residues.Residues
  := do
  let i := Slice.len values
  massert (self.len = i)
  let i1 ← ring.prime.Modulus.first self.modulus
  let i2 ← ring.prime.Modulus.end self.modulus
  ring.residues.Residues.add_integers_loop0 { start := i1, «end» := i2 } self
    values

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::scale]: loop body 1:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.scale_loop0_loop0.body
  (prime : ring.prime.Prime) (grown : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← ring.prime.product i2 grown
    let i4 ← ring.prime.Prime.shrink prime i3
    let s ← Slice.update row i i4
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::scale]: loop 1:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.scale_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (prime : ring.prime.Prime)
  (row : Slice Std.U64) (grown : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, row1) => ring.residues.Residues.scale_loop0_loop0.body prime
      grown iter1 row1)
    (iter, row)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::scale]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.scale_loop0.body
  (factor : ring.int192.I192) (iter : core.ops.range.Range Std.Usize)
  (self : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let a ← ring.prime.PRIMES
    let prime ← Array.index_usize a g
    let (row, row_mut_back) ← ring.residues.Residues.row_mut self g
    let i ← ring.prime.Prime.of_big prime factor
    let grown ← ring.prime.Prime.grow prime i
    let i1 := Slice.len row
    let row1 ←
      ring.residues.Residues.scale_loop0_loop0
        { start := 0#usize, «end» := i1 } prime row grown
    let self1 := row_mut_back row1
    ok (cont (iter1, self1))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::scale]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.scale_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ring.residues.Residues)
  (factor : ring.int192.I192) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, self1) => ring.residues.Residues.scale_loop0.body factor iter1
      self1)
    (iter, self)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::scale]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.scale
  (self : ring.residues.Residues) (factor : ring.int192.I192) :
  Result ring.residues.Residues
  := do
  let i ← ring.prime.Modulus.first self.modulus
  let i1 ← ring.prime.Modulus.end self.modulus
  ring.residues.Residues.scale_loop0 { start := i, «end» := i1 } self factor

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::slice]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.slice_loop.body
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (start : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let (s1, row_mut_back) ← ring.residues.Residues.row_mut out g
    let s2 ← ring.residues.Residues.row { modulus := m, len := i, rows := s } g
    let i1 ← start + len
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) s2 { start, «end» := i1 }
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s3
    let out1 := row_mut_back s4
    ok (cont (iter1, out1))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::slice]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.slice_loop
  (iter : core.ops.range.Range Std.Usize) (m : ring.prime.Modulus)
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (start : Std.Usize) (len : Std.Usize) (out : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1) => ring.residues.Residues.slice_loop.body m i s start
      len iter1 out1)
    (iter, out)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::slice]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.slice
  (self : ring.residues.Residues) (modulus : ring.prime.Modulus)
  (start : Std.Usize) (len : Std.Usize) :
  Result ring.residues.Residues
  := do
  let b ← ring.prime.Modulus.holds self.modulus modulus
  massert b
  let out ← ring.residues.Residues.zero modulus len
  let i ← ring.prime.Modulus.first modulus
  let i1 ← ring.prime.Modulus.end modulus
  ring.residues.Residues.slice_loop { start := i, «end» := i1 } self.modulus
    self.len self.rows start len out

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::add]: loop body 1:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.add_loop0_loop0.body
  (prime : ring.prime.Prime) («from» : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← Slice.index_usize «from» i
    let i3 ← ring.prime.Prime.add prime i1 i2
    let s ← Slice.update row i i3
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::add]: loop 1:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (prime : ring.prime.Prime)
  («from» : Slice Std.U64) (row : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, row1) => ring.residues.Residues.add_loop0_loop0.body prime
      «from» iter1 row1)
    (iter, row)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::add]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.add_loop0.body
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (self : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let a ← ring.prime.PRIMES
    let prime ← Array.index_usize a g
    let «from» ←
      ring.residues.Residues.row { modulus := m, len := i, rows := s } g
    let (row, row_mut_back) ← ring.residues.Residues.row_mut self g
    let i1 := Slice.len row
    let row1 ←
      ring.residues.Residues.add_loop0_loop0 { start := 0#usize, «end» := i1 }
        prime «from» row
    let self1 := row_mut_back row1
    ok (cont (iter1, self1))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::add]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.add_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ring.residues.Residues)
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, self1) => ring.residues.Residues.add_loop0.body m i s iter1
      self1)
    (iter, self)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::add]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.add
  (self : ring.residues.Residues) (other : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  massert (self.len = other.len)
  let b ← ring.prime.Modulus.holds other.modulus self.modulus
  massert b
  let i ← ring.prime.Modulus.first self.modulus
  let i1 ← ring.prime.Modulus.end self.modulus
  ring.residues.Residues.add_loop0 { start := i, «end» := i1 } self
    other.modulus other.len other.rows

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::of]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.of
  (modulus : ring.prime.Modulus) (values : Slice Std.I64) :
  Result ring.residues.Residues
  := do
  let i := Slice.len values
  let out ← ring.residues.Residues.zero modulus i
  ring.residues.Residues.add_integers out values

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::lift]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.lift_loop.body
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (residues : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done residues)
  | some «at» =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s
    let i2 ← i * «at»
    let i3 ← i2 + i1
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i3
    let a ← Array.update residues «at» i4
    ok (cont (iter1, a))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::lift]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.lift_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (i1 : Std.Usize)
  (residues : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, residues1) => ring.residues.Residues.lift_loop.body i s i1
      iter1 residues1)
    (iter, residues)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::lift]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.lift
  (self : ring.residues.Residues) (i : Std.Usize) :
  Result ring.int192.I192
  := do
  let residues := Array.repeat 4#usize 0#u64
  let i1 ← ring.prime.Modulus.count self.modulus
  let residues1 ←
    ring.residues.Residues.lift_loop { start := 0#usize, «end» := i1 } 
      self.len self.rows i residues
  ring.prime.Modulus.value_of self.modulus residues1

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::centred]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.centred
  (self : ring.residues.Residues) (i : Std.Usize) :
  Result ring.int192.I192
  := do
  let i1 ← ring.residues.Residues.lift self i
  ring.prime.Modulus.centre self.modulus i1

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::read]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.read_loop.body
  (modulus : ring.prime.Modulus) (len : Std.Usize) (bytes : Slice Std.U8)
  (forms : alloc.vec.Vec moulin_core.pack.Vector)
  (iter : core.ops.range.Range Std.Usize) (out : ring.residues.Residues)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues × Std.Usize) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms k
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms k
    let i ← moulin_core.pack.Vector.len v1
    let i1 ← «at» + i
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := «at», «end» := i1 }
    let values ← moulin_core.pack.Vector.read_words v s
    let i2 ← ring.prime.Modulus.first modulus
    let i3 ← i2 + k
    let (s1, row_mut_back) ← ring.residues.Residues.row_mut out i3
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) values { «end» := len }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s2
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms k
    let i4 ← moulin_core.pack.Vector.len v2
    let at1 ← «at» + i4
    let out1 := row_mut_back s3
    ok (cont (iter1, out1, at1))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::read]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.read_loop
  (iter : core.ops.range.Range Std.Usize) (modulus : ring.prime.Modulus)
  (len : Std.Usize) (bytes : Slice Std.U8) (out : ring.residues.Residues)
  (forms : alloc.vec.Vec moulin_core.pack.Vector) («at» : Std.Usize) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1, at1) => ring.residues.Residues.read_loop.body modulus
      len bytes forms iter1 out1 at1)
    (iter, out, «at»)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::read]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.read
  (modulus : ring.prime.Modulus) (len : Std.Usize) (bytes : Slice Std.U8) :
  Result ring.residues.Residues
  := do
  let out ← ring.residues.Residues.zero modulus len
  let forms ← ring.prime.Modulus.vectors modulus len
  let i := alloc.vec.Vec.len forms
  ring.residues.Residues.read_loop { start := 0#usize, «end» := i } modulus len
    bytes out forms 0#usize

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Factor}::new]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Factor.new
  (degree : Std.Usize) (coefficients : Slice Std.I64) (bits : Std.U32) :
  Result ring.residues.Factor
  := do
  let i := Slice.len coefficients
  let i1 ← core.num.Usize.next_power_of_two i
  let i2 ← core.num.Usize.ilog2 i1
  let bits1 ← bits + i2
  let i3 ← 49#u32 + bits1
  let evals ← ring.evals.Evals.of degree i3 coefficients
  let i4 := Slice.len coefficients
  let i5 ← i4 / degree
  ok { evals, degree, columns := i5, bits := bits1 }

/-- Trait implementation: [moulin_mpc::ring::residues::{impl core::clone::Clone for moulin_mpc::ring::residues::Residues}]
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.residues.Residues.Insts.CoreCloneClone : core.clone.Clone
  ring.residues.Residues := {
  clone := ring.residues.Residues.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::same]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.same
  (self : ring.residues.Residues) (other : ring.residues.Residues) :
  Result Bool
  := do
  let b ←
    ring.prime.Modulus.Insts.CoreCmpPartialEqModulus.eq self.modulus
      other.modulus
  if b
  then
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) self.rows
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U64) v
        ()
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) other.rows
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U64)
        v1 ()
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 s s1
  else ok false

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::of_wide]: loop body 1:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.of_wide_loop0_loop0.body
  (values : Slice Std.I128) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let i1 ← Slice.index_usize values i
    let i2 ← ring.prime.Prime.of_wide p i1
    let s ← Slice.update row i i2
    ok (cont (iter1, s))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::of_wide]: loop 1:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.of_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.I128)
  (g : Std.Usize) (row : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, row1) => ring.residues.Residues.of_wide_loop0_loop0.body
      values g iter1 row1)
    (iter, row)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::of_wide]: loop body 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.ring.residues.Residues.of_wide_loop0.body
  (values : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let (row, row_mut_back) ← ring.residues.Residues.row_mut out g
    let i := Slice.len values
    let row1 ←
      ring.residues.Residues.of_wide_loop0_loop0
        { start := 0#usize, «end» := i } values g row
    let out1 := row_mut_back row1
    ok (cont (iter1, out1))

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::of_wide]: loop 0:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
@[rust_loop]
def _root_.moulin_mpc.ring.residues.Residues.of_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.I128)
  (out : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1) => ring.residues.Residues.of_wide_loop0.body values
      iter1 out1)
    (iter, out)

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::of_wide]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.of_wide
  (modulus : ring.prime.Modulus) (values : Slice Std.I128) :
  Result ring.residues.Residues
  := do
  let i := Slice.len values
  let out ← ring.residues.Residues.zero modulus i
  let i1 ← ring.prime.Modulus.first modulus
  let i2 ← ring.prime.Modulus.end modulus
  ring.residues.Residues.of_wide_loop0 { start := i1, «end» := i2 } values out

/-- [moulin_mpc::ring::residues::{moulin_mpc::ring::residues::Residues}::empty]:
    Source: 'moulin/mpc/src/ring/residues.rs' -/
def _root_.moulin_mpc.ring.residues.Residues.empty : Result ring.residues.Residues := do
  ring.residues.Residues.zero ring.prime.Modulus.Q3 0#usize

end moulin_mpc
