-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.EngineParams
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Hash
import Rust.MoulinMPC.Funs.LongParams
import Rust.MoulinMPC.Funs.RingEvals
import Rust.MoulinMPC.Funs.RingInt192
import Rust.MoulinMPC.Funs.RingMod
import Rust.MoulinMPC.Funs.RingPrime
import Rust.MoulinMPC.Funs.RingResidues
import Rust.MoulinMPC.Funs.Toss
import Rust.MoulinMPC.Funs.Wire
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::engine::long::project::LIFT_BITS]
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.project.LIFT_BITS : Std.U32 := 122#u32

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::add]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Pass.add_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec ring.evals.Evals)
  (input : Std.Usize) (values : ring.residues.Residues) (start : Std.Usize)
  (modulus : ring.prime.Modulus) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec ring.evals.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.evals.Sums)) (alloc.vec.Vec ring.evals.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some g =>
    let i2 ← ring.prime.Modulus.first modulus
    let i3 ← i2 + g
    let centred ← ring.residues.Residues.centred_row values i3 start i1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) centred
    let s := alloc.vec.Vec.deref v2
    let x ← ring.evals.Evals.of_parts i engine.long.project.LIFT_BITS s
    let i4 ← ring.prime.Modulus.count modulus
    let i5 ← i4 * input
    let i6 ← i5 + g
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Sums) v1 i6
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) v g
    let s2 ← ring.evals.Sums.add_inner s1 e x
    let v3 := index_mut_back s2
    ok (cont (iter1, v3))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::add]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Pass.add_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec ring.evals.Evals) (v1 : alloc.vec.Vec ring.evals.Sums)
  (input : Std.Usize) (values : ring.residues.Residues) (start : Std.Usize)
  (modulus : ring.prime.Modulus) :
  Result (alloc.vec.Vec ring.evals.Sums)
  := do
  loop
    (fun (iter1, v2) => engine.long.project.Pass.add_loop.body i i1 v input
      values start modulus iter1 v2)
    (iter, v1)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::add]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Pass.add
  (self : engine.long.project.Pass) (input : Std.Usize)
  (values : ring.residues.Residues) (start : Std.Usize) :
  Result engine.long.project.Pass
  := do
  let modulus ← Array.index_usize engine.params.LINK_MODULI self.i
  let i ← ring.prime.Modulus.count modulus
  let v ←
    engine.long.project.Pass.add_loop { start := 0#usize, «end» := i }
      self.degree self.span self.weights self.sums input values start modulus
  ok { self with sums := v }

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::add_integers]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Pass.add_integers
  (self : engine.long.project.Pass) (input : Std.Usize)
  (values : Slice Std.I64) (start : Std.Usize) :
  Result engine.long.project.Pass
  := do
  let m ← Array.index_usize engine.params.LINK_MODULI self.i
  let i ← start + self.span
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) values { start, «end» := i }
  let r ← ring.residues.Residues.of m s
  engine.long.project.Pass.add self input r 0#usize

/-- [moulin_mpc::engine::long::project::BLOCK]
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.project.BLOCK : Std.Usize := 16#usize

/-- [moulin_mpc::engine::long::project::CODES]
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.project.CODES : Std.Usize := 81#usize

/-- [moulin_mpc::engine::long::project::add_entries]: loop body 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.add_entries_loop0_loop0_loop0.body
  (term : Array Std.I64 16#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.I64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    16#usize)) (Array Std.I64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i ← Array.index_usize sum l
    let i1 ← Array.index_usize term l
    let i2 ← lift (core.num.I64.wrapping_add i i1)
    let a ← Array.update sum l i2
    ok (cont (iter1, a))

/-- [moulin_mpc::engine::long::project::add_entries]: loop 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.add_entries_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 16#usize)
  (term : Array Std.I64 16#usize) :
  Result (Array Std.I64 16#usize)
  := do
  loop
    (fun (iter1, sum1) =>
      engine.long.project.add_entries_loop0_loop0_loop0.body term iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::engine::long::project::add_entries]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.add_entries_loop0_loop0.body
  (table : Slice (Array Std.I64 16#usize))
  (codes : Array (Array Std.U8 16#usize) 64#usize) (first : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.I64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    16#usize)) (Array Std.I64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← engine.long.project.CODES * k
    let i1 ← first + k
    let a ← Array.index_usize codes i1
    let i2 ← Array.index_usize a c
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← i + i3
    let term ← Slice.index_usize table i4
    let i5 ← 4#usize * engine.params.LINKS_EACH
    let sum1 ←
      engine.long.project.add_entries_loop0_loop0_loop0
        { start := 0#usize, «end» := i5 } sum term
    ok (cont (iter1, sum1))

/-- [moulin_mpc::engine::long::project::add_entries]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.add_entries_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (table : Slice (Array Std.I64 16#usize))
  (codes : Array (Array Std.U8 16#usize) 64#usize) (first : Std.Usize)
  (c : Std.Usize) (sum : Array Std.I64 16#usize) :
  Result (Array Std.I64 16#usize)
  := do
  loop
    (fun (iter1, sum1) => engine.long.project.add_entries_loop0_loop0.body
      table codes first c iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::engine::long::project::add_entries]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.add_entries_loop0.body
  (table : Slice (Array Std.I64 16#usize))
  (codes : Array (Array Std.U8 16#usize) 64#usize) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (Array Std.I64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    16#usize))) (Slice (Array Std.I64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some c =>
    let sum ← Slice.index_usize weights c
    let sum1 ←
      engine.long.project.add_entries_loop0_loop0
        { start := 0#usize, «end» := 8#usize } table codes first c sum
    let s ← Slice.update weights c sum1
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::long::project::add_entries]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.add_entries_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (Array Std.I64 16#usize))
  (table : Slice (Array Std.I64 16#usize))
  (codes : Array (Array Std.U8 16#usize) 64#usize) (first : Std.Usize) :
  Result (Slice (Array Std.I64 16#usize))
  := do
  loop
    (fun (iter1, weights1) => engine.long.project.add_entries_loop0.body table
      codes first iter1 weights1)
    (iter, weights)

/-- [moulin_mpc::engine::long::project::add_entries]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.long.project.add_entries
  (weights : Slice (Array Std.I64 16#usize))
  (table : Slice (Array Std.I64 16#usize))
  (codes : Array (Array Std.U8 16#usize) 64#usize) (first : Std.Usize) :
  Result (Slice (Array Std.I64 16#usize))
  := do
  engine.long.project.add_entries_loop0
    { start := 0#usize, «end» := engine.long.project.BLOCK } weights table
    codes first

/-- [moulin_mpc::engine::long::project::adjoints]: loop body 3:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.adjoints_loop0_loop0_loop0_loop0.body
  (weights : Slice (Array Std.I64 16#usize)) (len : Std.Usize)
  (width : Std.Usize) (g : Std.Usize) (prime : ring.prime.Prime)
  (run : Std.Usize) («to» : Std.Usize) (sign : Std.I64) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (factors : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some c =>
    let i ← width * run
    let i1 ← i + j
    let i2 ← engine.params.LINKS_EACH * g
    let i3 ← i2 + c
    let a ← Slice.index_usize weights i1
    let weight ← Array.index_usize a i3
    let i4 ← ring.prime.Prime.of prime weight
    let i5 ← ring.prime.Prime.centre prime i4
    let factor ← sign * i5
    let i6 ← len * c
    let i7 ← i6 + «to»
    let i8 ← i7 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        factors i8
    let factors1 := index_mut_back factor
    ok (cont (iter1, factors1))

/-- [moulin_mpc::engine::long::project::adjoints]: loop 3:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.adjoints_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (Array Std.I64 16#usize)) (len : Std.Usize)
  (width : Std.Usize) (g : Std.Usize) (prime : ring.prime.Prime)
  (factors : alloc.vec.Vec Std.I64) (run : Std.Usize) («to» : Std.Usize)
  (sign : Std.I64) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, factors1) =>
      engine.long.project.adjoints_loop0_loop0_loop0_loop0.body weights len
      width g prime run «to» sign j iter1 factors1)
    (iter, factors)

/-- [moulin_mpc::engine::long::project::adjoints]: loop body 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.adjoints_loop0_loop0_loop0.body
  (weights : Slice (Array Std.I64 16#usize)) (len : Std.Usize)
  (width : Std.Usize) (g : Std.Usize) (prime : ring.prime.Prime)
  (run : Std.Usize) («to» : Std.Usize) (sign : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (factors : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some j =>
    let factors1 ←
      engine.long.project.adjoints_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.params.LINKS_EACH } weights len
        width g prime factors run «to» sign j
    ok (cont (iter1, factors1))

/-- [moulin_mpc::engine::long::project::adjoints]: loop 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.adjoints_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (Array Std.I64 16#usize)) (len : Std.Usize)
  (width : Std.Usize) (g : Std.Usize) (prime : ring.prime.Prime)
  (factors : alloc.vec.Vec Std.I64) (run : Std.Usize) («to» : Std.Usize)
  (sign : Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, factors1) =>
      engine.long.project.adjoints_loop0_loop0_loop0.body weights len width g
      prime run «to» sign iter1 factors1)
    (iter, factors)

/-- [moulin_mpc::engine::long::project::adjoints]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.adjoints_loop0_loop0.body
  (degree : Std.Usize) (weights : Slice (Array Std.I64 16#usize))
  (len : Std.Usize) (width : Std.Usize) (g : Std.Usize)
  (prime : ring.prime.Prime) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some run =>
    let i ← run / ring.BASE
    let start ← i * degree
    let k ← run % ring.BASE
    let («to», sign) ←
      if k = 0#usize
      then ok (start, 1#i64)
      else
        do
        let i1 ← ring.BASE - k
        let i2 ← width * i1
        let i3 ← start + i2
        ok (i3, (-1)#i64)
    let factors1 ←
      engine.long.project.adjoints_loop0_loop0_loop0
        { start := 0#usize, «end» := width } weights len width g prime factors
        run «to» sign
    ok (cont (iter1, factors1))

/-- [moulin_mpc::engine::long::project::adjoints]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.adjoints_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (weights : Slice (Array Std.I64 16#usize)) (len : Std.Usize)
  (width : Std.Usize) (g : Std.Usize) (prime : ring.prime.Prime)
  (factors : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, factors1) => engine.long.project.adjoints_loop0_loop0.body
      degree weights len width g prime iter1 factors1)
    (iter, factors)

/-- [moulin_mpc::engine::long::project::adjoints]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.adjoints_loop0.body
  (degree : Std.Usize) (weights : Slice (Array Std.I64 16#usize))
  (modulus : ring.prime.Modulus) (len : Std.Usize) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ring.evals.Evals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.evals.Evals)) (alloc.vec.Vec ring.evals.Evals))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let a ← ring.prime.PRIMES
    let i ← ring.prime.Modulus.first modulus
    let i1 ← i + g
    let prime ← Array.index_usize a i1
    let i2 ← engine.params.LINKS_EACH * len
    let factors ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i2
    let i3 ← len / width
    let factors1 ←
      engine.long.project.adjoints_loop0_loop0
        { start := 0#usize, «end» := i3 } degree weights len width g prime
        factors
    let s := alloc.vec.Vec.deref factors1
    let e ← ring.evals.Evals.of_parts degree engine.long.project.LIFT_BITS s
    let out1 ← alloc.vec.Vec.push out e
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::long::project::adjoints]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.adjoints_loop0
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (weights : Slice (Array Std.I64 16#usize)) (modulus : ring.prime.Modulus)
  (len : Std.Usize) (width : Std.Usize) (out : alloc.vec.Vec ring.evals.Evals)
  :
  Result (alloc.vec.Vec ring.evals.Evals)
  := do
  loop
    (fun (iter1, out1) => engine.long.project.adjoints_loop0.body degree
      weights modulus len width iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::long::project::adjoints]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.adjoints
  (i : Std.Usize) (degree : Std.Usize)
  (weights : Slice (Array Std.I64 16#usize)) :
  Result (alloc.vec.Vec ring.evals.Evals)
  := do
  let modulus ← Array.index_usize engine.params.LINK_MODULI i
  let len := Slice.len weights
  let width ← degree / ring.BASE
  let i1 ← ring.prime.Modulus.count modulus
  engine.long.project.adjoints_loop0 { start := 0#usize, «end» := i1 } degree
    weights modulus len width (alloc.vec.Vec.new ring.evals.Evals)

/-- [moulin_mpc::engine::long::project::MOST_PASSED]
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.project.MOST_PASSED : Result Std.Usize := 1#usize <<< 24#i32

/-- [moulin_mpc::engine::long::project::codes_of]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.codes_of_loop0_loop0.body
  (words : Array Std.U64 4#usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (codes : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done codes)
  | some k =>
    let i ← 3#usize - k
    let i1 ← Array.index_usize words i
    let i2 ← 2#usize * s
    let word ← i1 >>> i2
    let first ← lift (word &&& 72340172838076673#u64)
    let i3 ← Array.index_usize codes s
    let i4 ← lift (core.num.U64.wrapping_mul i3 3#u64)
    let i5 ← lift (core.num.U64.wrapping_add i4 first)
    let i6 ← word >>> 1#i32
    let i7 ← lift (first &&& i6)
    let i8 ← lift (core.num.U64.wrapping_add i5 i7)
    let a ← Array.update codes s i8
    ok (cont (iter1, a))

/-- [moulin_mpc::engine::long::project::codes_of]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.codes_of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 4#usize)
  (codes : Array Std.U64 4#usize) (s : Std.Usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, codes1) => engine.long.project.codes_of_loop0_loop0.body words
      s iter1 codes1)
    (iter, codes)

/-- [moulin_mpc::engine::long::project::codes_of]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.codes_of_loop0.body
  (words : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (codes : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done codes)
  | some s =>
    let codes1 ←
      engine.long.project.codes_of_loop0_loop0
        { start := 0#usize, «end» := 4#usize } words codes s
    ok (cont (iter1, codes1))

/-- [moulin_mpc::engine::long::project::codes_of]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.codes_of_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 4#usize)
  (codes : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, codes1) => engine.long.project.codes_of_loop0.body words iter1
      codes1)
    (iter, codes)

/-- [moulin_mpc::engine::long::project::codes_of]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.codes_of
  (words : Array Std.U64 4#usize) : Result (Array Std.U64 4#usize) := do
  let codes := Array.repeat 4#usize 0#u64
  engine.long.project.codes_of_loop0 { start := 0#usize, «end» := 4#usize }
    words codes

/-- [moulin_mpc::engine::long::project::GROUPS]
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.project.GROUPS : Result Std.Usize :=
  engine.params.ROWS / 4#usize

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Matrix}::next_span]: loop body 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Matrix.next_span_loop0_loop0_loop0.body
  (group : Std.Usize) (pair : Std.Usize) (codes : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U8 16#usize) 64#usize))) (alloc.vec.Vec (Array (Array Std.U8
    16#usize) 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let i ← c % 4#usize
    let i1 ← Array.index_usize codes i
    let i2 ← c / 4#usize
    let i3 ← 8#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← 2#usize * pair
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (Array Std.U8 16#usize) 64#usize)) v i5
    let (a1, index_mut_back1) ← Array.index_mut_usize a group
    let i6 ← lift (UScalar.cast .U8 i4)
    let a2 ← Array.update a1 c i6
    let i7 ← c % 4#usize
    let i8 ← Array.index_usize codes i7
    let i9 ← c / 4#usize
    let i10 ← 8#usize * i9
    let i11 ← 32#usize + i10
    let i12 ← i8 >>> i11
    let a3 := index_mut_back1 a2
    let v1 := index_mut_back a3
    let i13 ← 2#usize * pair
    let i14 ← i13 + 1#usize
    let (a4, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (Array Std.U8 16#usize) 64#usize)) v1 i14
    let (a5, index_mut_back3) ← Array.index_mut_usize a4 group
    let i15 ← lift (UScalar.cast .U8 i12)
    let a6 ← Array.update a5 c i15
    let a7 := index_mut_back3 a6
    let v2 := index_mut_back2 a7
    ok (cont (iter1, v2))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Matrix}::next_span]: loop 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Matrix.next_span_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize))
  (group : Std.Usize) (pair : Std.Usize) (codes : Array Std.U64 4#usize) :
  Result (alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize))
  := do
  loop
    (fun (iter1, v1) =>
      engine.long.project.Matrix.next_span_loop0_loop0_loop0.body group pair
      codes iter1 v1)
    (iter, v)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Matrix}::next_span]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Matrix.next_span_loop0_loop0.body
  (group : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.hash.Four)
  (v1 : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.hash.Four) × (alloc.vec.Vec (Array (Array Std.U8 16#usize)
    64#usize))) ((alloc.vec.Vec moulin_core.hash.Four) × (alloc.vec.Vec (Array
    (Array Std.U8 16#usize) 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some pair =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.hash.Four) v group
    let (a, f1) ← moulin_core.hash.Four.Insts.Moulin_mpcHashWords.four f
    let codes ← engine.long.project.codes_of a
    let v2 := index_mut_back f1
    let v3 ←
      engine.long.project.Matrix.next_span_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.long.project.BLOCK } v1 group pair
        codes
    ok (cont (iter1, v2, v3))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Matrix}::next_span]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Matrix.next_span_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.hash.Four)
  (v1 : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize))
  (group : Std.Usize) :
  Result ((alloc.vec.Vec moulin_core.hash.Four) × (alloc.vec.Vec (Array (Array
    Std.U8 16#usize) 64#usize)))
  := do
  loop
    (fun (iter1, v2, v3) =>
      engine.long.project.Matrix.next_span_loop0_loop0.body group iter1 v2 v3)
    (iter, v, v1)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Matrix}::next_span]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Matrix.next_span_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.project.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Matrix) engine.long.project.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some group =>
    let i := alloc.vec.Vec.len self.codes
    let i1 ← i / 2#usize
    let (v, v1) ←
      engine.long.project.Matrix.next_span_loop0_loop0
        { start := 0#usize, «end» := i1 } self.streams self.codes group
    ok (cont (iter1, { streams := v, codes := v1 }))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Matrix}::next_span]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Matrix.next_span_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.project.Matrix) :
  Result engine.long.project.Matrix
  := do
  loop
    (fun (iter1, self1) => engine.long.project.Matrix.next_span_loop0.body
      iter1 self1)
    (iter, self)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Matrix}::next_span]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Matrix.next_span
  (self : engine.long.project.Matrix) : Result engine.long.project.Matrix := do
  let i ← engine.long.project.GROUPS
  engine.long.project.Matrix.next_span_loop0 { start := 0#usize, «end» := i }
    self

/-- [moulin_mpc::engine::long::project::SPANS]
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.project.SPANS : Result (Array Std.Usize 3#usize) := do
  let i ← 2#usize * ring.ESCROW
  ok (Array.make 3#usize [ ring.N, ring.N, i ])

/-- [moulin_mpc::engine::long::project::DEGREES]
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.project.DEGREES : Array Std.Usize 3#usize :=
  Array.make 3#usize [ ring.N, ring.N, ring.ESCROW ]

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::next_span]: loop body 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Pass.next_span_loop0_loop0_loop0.body
  (v : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize))
  (eighth : Std.Usize) (table : Slice (Array Std.I64 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 16#usize))) (alloc.vec.Vec (Array Std.I64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some b =>
    let i ← engine.long.project.BLOCK * b
    let i1 ← b + 1#usize
    let i2 ← engine.long.project.BLOCK * i1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I64 16#usize)) weights { start := i, «end» := i2 }
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U8 16#usize) 64#usize)) v b
    let i3 ← 8#usize * eighth
    let s1 ← engine.long.project.add_entries s table a i3
    let weights1 := index_mut_back s1
    ok (cont (iter1, weights1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::next_span]: loop 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Pass.next_span_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize))
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) (eighth : Std.Usize)
  (table : Slice (Array Std.I64 16#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 16#usize))
  := do
  loop
    (fun (iter1, weights1) =>
      engine.long.project.Pass.next_span_loop0_loop0_loop0.body v eighth table
      iter1 weights1)
    (iter, weights)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::next_span]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Pass.next_span_loop0_loop0.body
  (v : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize))
  (v1 : alloc.vec.Vec (Array Std.I64 16#usize)) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 16#usize))) (alloc.vec.Vec (Array Std.I64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some eighth =>
    let i ← 8#usize * engine.long.project.CODES
    let i1 ← i * eighth
    let i2 ← 8#usize * engine.long.project.CODES
    let i3 ← eighth + 1#usize
    let i4 ← i2 * i3
    let table ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.I64 16#usize)) v1 { start := i1, «end» := i4 }
    let i5 ← 32#usize * first
    let i6 ← first + 1#usize
    let i7 ← 32#usize * i6
    let weights1 ←
      engine.long.project.Pass.next_span_loop0_loop0_loop0
        { start := i5, «end» := i7 } v weights eighth table
    ok (cont (iter1, weights1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::next_span]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Pass.next_span_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize))
  (v1 : alloc.vec.Vec (Array Std.I64 16#usize))
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) (first : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 16#usize))
  := do
  loop
    (fun (iter1, weights1) =>
      engine.long.project.Pass.next_span_loop0_loop0.body v v1 first iter1
      weights1)
    (iter, weights)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::next_span]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Pass.next_span_loop0.body
  (v : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize))
  (v1 : alloc.vec.Vec (Array Std.I64 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 16#usize))) (alloc.vec.Vec (Array Std.I64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some first =>
    let i ← engine.long.project.GROUPS
    let i1 ← i / 8#usize
    let weights1 ←
      engine.long.project.Pass.next_span_loop0_loop0
        { start := 0#usize, «end» := i1 } v v1 weights first
    ok (cont (iter1, weights1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::next_span]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Pass.next_span_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize))
  (v1 : alloc.vec.Vec (Array Std.I64 16#usize))
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 16#usize))
  := do
  loop
    (fun (iter1, weights1) => engine.long.project.Pass.next_span_loop0.body v
      v1 iter1 weights1)
    (iter, weights)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::next_span]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Pass.next_span
  (self : engine.long.project.Pass) : Result engine.long.project.Pass := do
  let m ← engine.long.project.Matrix.next_span self.matrix
  let a := Array.repeat 16#usize 0#i64
  let a1 ← engine.long.project.SPANS
  let i ← Array.index_usize a1 self.i
  let weights ←
    alloc.vec.from_elem (core.clone.CloneArray 16#usize core.clone.CloneI64) a
      i
  let i1 := alloc.vec.Vec.len m.codes
  let i2 ← i1 / 32#usize
  let weights1 ←
    engine.long.project.Pass.next_span_loop0 { start := 0#usize, «end» := i2 }
      m.codes self.table weights
  let i3 ← Array.index_usize engine.long.project.DEGREES self.i
  let a2 ← engine.long.project.SPANS
  let i4 ← Array.index_usize a2 self.i
  let s := alloc.vec.Vec.deref weights1
  let v ← engine.long.project.adjoints self.i i3 s
  let i5 ← self.passed + i4
  let i6 ← engine.long.project.MOST_PASSED
  massert (i5 <= i6)
  ok
    {
      self
        with
        matrix := m, degree := i3, span := i4, weights := v, passed := i5
    }

/-- [moulin_mpc::engine::long::project::entry]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.entry
  (code : Std.Usize) (row : Std.Usize) : Result Std.I64 := do
  let i ←
    Array.index_usize
      (Array.make 4#usize [ 1#usize, 3#usize, 9#usize, 27#usize ]) row
  let i1 ← code / i
  let digit ← i1 % 3#usize
  if digit = 2#usize
  then ok (-1)#i64
  else ok (UScalar.hcast .I64 digit)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::finish]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Projector.finish_loop0_loop0.body
  (self : engine.long.project.Projector) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128))
    (engine.long.project.Projector × (Slice Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, masks))
  | some code =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) self.sums
    let i ← r / 4#usize
    let i1 ← 256#usize * i
    let i2 ← i1 + code
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v i2
    let i4 ← r % 4#usize
    let i5 ← engine.long.project.entry code i4
    let i6 ← lift (IScalar.cast .I128 i5)
    let term ← lift (core.num.I128.wrapping_mul i3 i6)
    let i7 ← Slice.index_usize masks r
    let i8 ← lift (core.num.I128.wrapping_add i7 term)
    let s ← Slice.update masks r i8
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::finish]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Projector.finish_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : engine.long.project.Projector) (masks : Slice Std.I128)
  (r : Std.Usize) :
  Result (engine.long.project.Projector × (Slice Std.I128))
  := do
  loop
    (fun (iter1, masks1) =>
      engine.long.project.Projector.finish_loop0_loop0.body self r iter1
      masks1)
    (iter, masks)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::finish]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Projector.finish_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (self : engine.long.project.Projector) (masks : Slice Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Projector × (Slice Std.I128)) (Slice Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some r =>
    let (self1, masks1) ←
      engine.long.project.Projector.finish_loop0_loop0
        { start := 0#usize, «end» := engine.long.project.CODES } self masks r
    ok (cont (iter1, self1, masks1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::finish]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Projector.finish_loop0
  (iter : core.ops.range.Range Std.Usize)
  (self : engine.long.project.Projector) (masks : Slice Std.I128) :
  Result (Slice Std.I128)
  := do
  loop
    (fun (iter1, self1, masks1) =>
      engine.long.project.Projector.finish_loop0.body iter1 self1 masks1)
    (iter, self, masks)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::finish]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.long.project.Projector.finish
  (self : engine.long.project.Projector) (masks : Slice Std.I128) :
  Result (Slice Std.I128)
  := do
  engine.long.project.Projector.finish_loop0
    { start := 0#usize, «end» := engine.params.ROWS } self masks

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::add]: loop body 3:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Projector.add_loop0_loop0_loop0_loop0.body
  (codes : Array Std.U8 16#usize) (x : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128))
    (Slice Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let i ← Array.index_usize codes c
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← Slice.index_usize sums i1
    let i3 ← Slice.index_usize x c
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← lift (core.num.I128.wrapping_add i2 i4)
    let i6 ← Array.index_usize codes c
    let i7 ← lift (UScalar.cast .Usize i6)
    let s ← Slice.update sums i7 i5
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::add]: loop 3:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Projector.add_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I128)
  (codes : Array Std.U8 16#usize) (x : Slice Std.I64) :
  Result (Slice Std.I128)
  := do
  loop
    (fun (iter1, sums1) =>
      engine.long.project.Projector.add_loop0_loop0_loop0_loop0.body codes x
      iter1 sums1)
    (iter, sums)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::add]: loop body 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Projector.add_loop0_loop0_loop0.body
  (m : engine.long.project.Matrix) (values : Slice Std.I64)
  (blocks : Std.Usize) (span : Std.Usize) (group : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128))
    (engine.long.project.Matrix × (Slice Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, sums))
  | some b =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U8 16#usize) 64#usize)) m.codes b
    let codes ← Array.index_usize a group
    let i ← blocks * span
    let i1 ← i + b
    let «at» ← engine.long.project.BLOCK * i1
    let i2 ← «at» + engine.long.project.BLOCK
    let x ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) values { start := «at», «end» := i2 }
    let sums1 ←
      engine.long.project.Projector.add_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.long.project.BLOCK } sums codes x
    ok (cont (iter1, sums1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::add]: loop 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Projector.add_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (m : engine.long.project.Matrix)
  (values : Slice Std.I64) (blocks : Std.Usize) (span : Std.Usize)
  (group : Std.Usize) (sums : Slice Std.I128) :
  Result (engine.long.project.Matrix × (Slice Std.I128))
  := do
  loop
    (fun (iter1, sums1) =>
      engine.long.project.Projector.add_loop0_loop0_loop0.body m values blocks
      span group iter1 sums1)
    (iter, sums)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::add]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Projector.add_loop0_loop0.body
  (values : Slice Std.I64) (blocks : Std.Usize) (span : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (m : engine.long.project.Matrix)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Matrix × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.I128))) (engine.long.project.Matrix × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.I128))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, s))
  | some group =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) s
    let i ← 256#usize * group
    let i1 ← group + 1#usize
    let i2 ← 256#usize * i1
    let (sums, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I128) v { start := i, «end» := i2 }
    let (m1, sums1) ←
      engine.long.project.Projector.add_loop0_loop0_loop0
        { start := 0#usize, «end» := blocks } m values blocks span group sums
    let v1 := index_mut_back sums1
    let s1 := deref_mut_back v1
    ok (cont (iter1, m1, s1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::add]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Projector.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (m : engine.long.project.Matrix)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  (values : Slice Std.I64) (blocks : Std.Usize) (span : Std.Usize) :
  Result (engine.long.project.Matrix × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.I128)))
  := do
  loop
    (fun (iter1, m1, s1) => engine.long.project.Projector.add_loop0_loop0.body
      values blocks span iter1 m1 s1)
    (iter, m, s)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::add]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Projector.add_loop0.body
  (values : Slice Std.I64) (blocks : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (m : engine.long.project.Matrix)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Matrix × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.I128))) (engine.long.project.Matrix × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.I128))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, s))
  | some span =>
    let m1 ← engine.long.project.Matrix.next_span m
    let i ← engine.long.project.GROUPS
    let (m2, s1) ←
      engine.long.project.Projector.add_loop0_loop0
        { start := 0#usize, «end» := i } m1 s values blocks span
    ok (cont (iter1, m2, s1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::add]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Projector.add_loop0
  (iter : core.ops.range.Range Std.Usize) (m : engine.long.project.Matrix)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  (values : Slice Std.I64) (blocks : Std.Usize) :
  Result (engine.long.project.Matrix × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.I128)))
  := do
  loop
    (fun (iter1, m1, s1) => engine.long.project.Projector.add_loop0.body values
      blocks iter1 m1 s1)
    (iter, m, s)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::add]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Projector.add
  (self : engine.long.project.Projector) (values : Slice Std.I64) :
  Result engine.long.project.Projector
  := do
  let blocks := alloc.vec.Vec.len self.matrix.codes
  let i := Slice.len values
  let i1 ← engine.long.project.BLOCK * blocks
  let i2 ← i / i1
  let (m, s) ←
    engine.long.project.Projector.add_loop0 { start := 0#usize, «end» := i2 }
      self.matrix self.sums values blocks
  ok { matrix := m, sums := s }

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::skip]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Projector.skip_loop.body
  (iter : core.ops.range.Range Std.Usize) (m : engine.long.project.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Matrix) engine.long.project.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some _ =>
    let m1 ← engine.long.project.Matrix.next_span m
    ok (cont (iter1, m1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::skip]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Projector.skip_loop
  (iter : core.ops.range.Range Std.Usize) (m : engine.long.project.Matrix) :
  Result engine.long.project.Matrix
  := do
  loop
    (fun (iter1, m1) => engine.long.project.Projector.skip_loop.body iter1 m1)
    (iter, m)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::skip]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Projector.skip
  (self : engine.long.project.Projector) (len : Std.Usize) :
  Result engine.long.project.Projector
  := do
  let i := alloc.vec.Vec.len self.matrix.codes
  let i1 ← engine.long.project.BLOCK * i
  let i2 ← len / i1
  let m ←
    engine.long.project.Projector.skip_loop { start := 0#usize, «end» := i2 }
      self.matrix
  ok { self with matrix := m }

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Matrix}::new]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Matrix.new_loop.body
  (toss1 : toss.Coin) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec moulin_core.hash.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.hash.Four)) (alloc.vec.Vec moulin_core.hash.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done streams)
  | some group =>
    let k ← i + 1#usize
    let r ← 4#usize * group
    let s ← toss.Coin.stream toss1 k r
    let i1 ← r + 1#usize
    let s1 ← toss.Coin.stream toss1 k i1
    let i2 ← r + 2#usize
    let s2 ← toss.Coin.stream toss1 k i2
    let i3 ← r + 3#usize
    let s3 ← toss.Coin.stream toss1 k i3
    let f ← moulin_core.hash.Four.new (Array.make 4#usize [ s, s1, s2, s3 ])
    let streams1 ← alloc.vec.Vec.push streams f
    ok (cont (iter1, streams1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Matrix}::new]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Matrix.new_loop
  (iter : core.ops.range.Range Std.Usize) (toss1 : toss.Coin) (i : Std.Usize)
  (streams : alloc.vec.Vec moulin_core.hash.Four) :
  Result (alloc.vec.Vec moulin_core.hash.Four)
  := do
  loop
    (fun (iter1, streams1) => engine.long.project.Matrix.new_loop.body toss1 i
      iter1 streams1)
    (iter, streams)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Matrix}::new]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Matrix.new
  (toss1 : toss.Coin) (i : Std.Usize) : Result engine.long.project.Matrix := do
  let i1 ← engine.long.project.GROUPS
  let streams := alloc.vec.Vec.with_capacity moulin_core.hash.Four i1
  let i2 ← engine.long.project.GROUPS
  let streams1 ←
    engine.long.project.Matrix.new_loop { start := 0#usize, «end» := i2 } toss1
      i streams
  let a := Array.repeat 16#usize 0#u8
  let a1 := Array.repeat 64#usize a
  let a2 ← engine.long.project.SPANS
  let i3 ← Array.index_usize a2 i
  let i4 ← i3 / engine.long.project.BLOCK
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize (core.clone.CloneArray
      16#usize core.clone.CloneU8)) a1 i4
  ok { streams := streams1, codes := v }

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Projector}::new]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Projector.new
  (toss1 : toss.Coin) (i : Std.Usize) :
  Result engine.long.project.Projector
  := do
  let m ← engine.long.project.Matrix.new toss1 i
  let i1 ← engine.long.project.GROUPS
  let i2 ← i1 * 256#usize
  let v ← alloc.vec.from_elem core.clone.CloneI128 0#i128 i2
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) v
  ok { matrix := m, sums := s }

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::finish]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Pass.finish_loop.body
  (modulus : ring.prime.Modulus) (v : alloc.vec.Vec ring.evals.Sums)
  (claims : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((alloc.vec.Vec ring.evals.Sums) × (alloc.vec.Vec
    ring.residues.Residues)) (alloc.vec.Vec ring.residues.Residues))
  := do
  let (o, v1) ← alloc.vec.Vec.pop Global v
  match o with
  | none => ok (done claims)
  | some sum =>
    let i := alloc.vec.Vec.len v1
    let i1 ← ring.prime.Modulus.count modulus
    let input ← i / i1
    let i2 ← ring.prime.Modulus.first modulus
    let i3 := alloc.vec.Vec.len v1
    let i4 ← ring.prime.Modulus.count modulus
    let i5 ← i3 % i4
    let g ← i2 + i5
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) claims input
    let (s, row_mut_back) ← ring.residues.Residues.row_mut r g
    let s1 ← ring.evals.Sums.residues sum p s
    let r1 := row_mut_back s1
    let claims1 := index_mut_back r1
    ok (cont (v1, claims1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::finish]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Pass.finish_loop
  (v : alloc.vec.Vec ring.evals.Sums) (modulus : ring.prime.Modulus)
  (claims : alloc.vec.Vec ring.residues.Residues) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  loop
    (fun (v1, claims1) => engine.long.project.Pass.finish_loop.body modulus v1
      claims1)
    (v, claims)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::finish]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Pass.finish
  (self : engine.long.project.Pass) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  let modulus ← Array.index_usize engine.params.LINK_MODULI self.i
  let i ← engine.params.LINKS_EACH * ring.BASE
  let r ← ring.residues.Residues.zero modulus i
  let i1 := alloc.vec.Vec.len self.sums
  let i2 ← ring.prime.Modulus.count modulus
  let i3 ← i1 / i2
  let claims ←
    alloc.vec.from_elem ring.residues.Residues.Insts.CoreCloneClone r i3
  engine.long.project.Pass.finish_loop self.sums modulus claims

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::skip]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Pass.skip_loop.body
  (iter : core.ops.range.Range Std.Usize) (m : engine.long.project.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Matrix) engine.long.project.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some _ =>
    let m1 ← engine.long.project.Matrix.next_span m
    ok (cont (iter1, m1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::skip]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Pass.skip_loop
  (iter : core.ops.range.Range Std.Usize) (m : engine.long.project.Matrix) :
  Result engine.long.project.Matrix
  := do
  loop
    (fun (iter1, m1) => engine.long.project.Pass.skip_loop.body iter1 m1)
    (iter, m)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Pass}::skip]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Pass.skip
  (self : engine.long.project.Pass) (len : Std.Usize) :
  Result engine.long.project.Pass
  := do
  let a ← engine.long.project.SPANS
  let i ← Array.index_usize a self.i
  let i1 ← len / i
  let m ←
    engine.long.project.Pass.skip_loop { start := 0#usize, «end» := i1 }
      self.matrix
  ok { self with matrix := m }

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::on_rows]: loop body 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.on_rows_loop0_loop0_loop0.body
  (c : Std.Usize) (g : Std.Usize) (row : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 16#usize))) (alloc.vec.Vec (Array Std.I64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some r =>
    let i ← Slice.index_usize row r
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 16#usize)) weights r
    let i1 ← engine.params.LINKS_EACH * g
    let i2 ← i1 + c
    let i3 ← lift (UScalar.hcast .I64 i)
    let a1 ← Array.update a i2 i3
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::on_rows]: loop 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.on_rows_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) (c : Std.Usize)
  (g : Std.Usize) (row : Slice Std.U64) :
  Result (alloc.vec.Vec (Array Std.I64 16#usize))
  := do
  loop
    (fun (iter1, weights1) =>
      engine.long.project.Links.on_rows_loop0_loop0_loop0.body c g row iter1
      weights1)
    (iter, weights)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::on_rows]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.on_rows_loop0_loop0.body
  (self : engine.long.project.Links) (i : Std.Usize)
  (modulus : ring.prime.Modulus) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 16#usize))) (engine.long.project.Links × (alloc.vec.Vec (Array
    Std.I64 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, weights))
  | some g =>
    let i1 ← engine.params.LINKS_EACH * i
    let i2 ← i1 + c
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) self.bw i2
    let i3 ← ring.prime.Modulus.first modulus
    let i4 ← i3 + g
    let row ← ring.residues.Residues.row r i4
    let weights1 ←
      engine.long.project.Links.on_rows_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.params.ROWS } weights c g row
    ok (cont (iter1, weights1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::on_rows]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.on_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.project.Links)
  (i : Std.Usize) (modulus : ring.prime.Modulus)
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) (c : Std.Usize) :
  Result (engine.long.project.Links × (alloc.vec.Vec (Array Std.I64 16#usize)))
  := do
  loop
    (fun (iter1, weights1) =>
      engine.long.project.Links.on_rows_loop0_loop0.body self i modulus c iter1
      weights1)
    (iter, weights)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::on_rows]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.on_rows_loop0.body
  (i : Std.Usize) (modulus : ring.prime.Modulus)
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.project.Links)
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Links × (alloc.vec.Vec (Array Std.I64 16#usize)))
    (alloc.vec.Vec (Array Std.I64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some c =>
    let i1 ← ring.prime.Modulus.count modulus
    let (self1, weights1) ←
      engine.long.project.Links.on_rows_loop0_loop0
        { start := 0#usize, «end» := i1 } self i modulus weights c
    ok (cont (iter1, self1, weights1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::on_rows]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.on_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.project.Links)
  (i : Std.Usize) (modulus : ring.prime.Modulus)
  (weights : alloc.vec.Vec (Array Std.I64 16#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 16#usize))
  := do
  loop
    (fun (iter1, self1, weights1) =>
      engine.long.project.Links.on_rows_loop0.body i modulus iter1 self1
      weights1)
    (iter, self, weights)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::on_rows]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Links.on_rows
  (self : engine.long.project.Links) (i : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 16#usize))
  := do
  let modulus ← Array.index_usize engine.params.LINK_MODULI i
  let a := Array.repeat 16#usize 0#i64
  let weights ←
    alloc.vec.from_elem (core.clone.CloneArray 16#usize core.clone.CloneI64) a
      engine.params.ROWS
  engine.long.project.Links.on_rows_loop0
    { start := 0#usize, «end» := engine.params.LINKS_EACH } self i modulus
    weights

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::pass]: loop body 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.pass_loop0_loop0_loop0.body
  (rows : alloc.vec.Vec (Array Std.I64 16#usize)) («at» : Std.Usize)
  (row : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.I64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    16#usize)) (Array Std.I64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i ← «at» % engine.long.project.CODES
    let i1 ← engine.long.project.entry i row
    let i2 ← «at» / engine.long.project.CODES
    let i3 ← 4#usize * i2
    let i4 ← i3 + row
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        16#usize)) rows i4
    let i5 ← Array.index_usize a l
    let i6 ← i1 * i5
    let i7 ← Array.index_usize sum l
    let i8 ← i7 + i6
    let a1 ← Array.update sum l i8
    ok (cont (iter1, a1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::pass]: loop 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.pass_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.I64 16#usize)) («at» : Std.Usize)
  (sum : Array Std.I64 16#usize) (row : Std.Usize) :
  Result (Array Std.I64 16#usize)
  := do
  loop
    (fun (iter1, sum1) => engine.long.project.Links.pass_loop0_loop0_loop0.body
      rows «at» row iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::pass]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.pass_loop0_loop0.body
  (rows : alloc.vec.Vec (Array Std.I64 16#usize)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    16#usize)) (Array Std.I64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some row =>
    let i ← 4#usize * engine.params.LINKS_EACH
    let sum1 ←
      engine.long.project.Links.pass_loop0_loop0_loop0
        { start := 0#usize, «end» := i } rows «at» sum row
    ok (cont (iter1, sum1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::pass]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.pass_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.I64 16#usize)) («at» : Std.Usize)
  (sum : Array Std.I64 16#usize) :
  Result (Array Std.I64 16#usize)
  := do
  loop
    (fun (iter1, sum1) => engine.long.project.Links.pass_loop0_loop0.body rows
      «at» iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::pass]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.pass_loop0.body
  (rows : alloc.vec.Vec (Array Std.I64 16#usize))
  (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (Array Std.I64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 16#usize))) (alloc.vec.Vec (Array Std.I64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some «at» =>
    let sum := Array.repeat 16#usize 0#i64
    let sum1 ←
      engine.long.project.Links.pass_loop0_loop0
        { start := 0#usize, «end» := 4#usize } rows «at» sum
    let table1 ← alloc.vec.Vec.push table sum1
    ok (cont (iter1, table1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::pass]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.pass_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.I64 16#usize))
  (table : alloc.vec.Vec (Array Std.I64 16#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 16#usize))
  := do
  loop
    (fun (iter1, table1) => engine.long.project.Links.pass_loop0.body rows
      iter1 table1)
    (iter, table)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::pass]: loop body 3:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.pass_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec ring.evals.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.evals.Sums)) (alloc.vec.Vec ring.evals.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some _ =>
    let i ← engine.params.LINKS_EACH * ring.BASE
    let s ← ring.evals.Sums.zero ring.BASE engine.long.project.LIFT_BITS i
    let sums1 ← alloc.vec.Vec.push sums s
    ok (cont (iter1, sums1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::pass]: loop 3:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.pass_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec ring.evals.Sums) :
  Result (alloc.vec.Vec ring.evals.Sums)
  := do
  loop
    (fun (iter1, sums1) => engine.long.project.Links.pass_loop1.body iter1
      sums1)
    (iter, sums)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::pass]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Links.pass
  (self : engine.long.project.Links) (i : Std.Usize) (inputs : Std.Usize) :
  Result engine.long.project.Pass
  := do
  let rows ← engine.long.project.Links.on_rows self i
  let i1 ← engine.long.project.GROUPS
  let i2 ← i1 * engine.long.project.CODES
  let table := alloc.vec.Vec.with_capacity (Array Std.I64 16#usize) i2
  let i3 ← engine.long.project.GROUPS
  let i4 ← i3 * engine.long.project.CODES
  let table1 ←
    engine.long.project.Links.pass_loop0 { start := 0#usize, «end» := i4 } rows
      table
  let m ← Array.index_usize engine.params.LINK_MODULI i
  let i5 ← ring.prime.Modulus.count m
  let i6 ← inputs * i5
  let sums ←
    engine.long.project.Links.pass_loop1 { start := 0#usize, «end» := i6 }
      (alloc.vec.Vec.new ring.evals.Sums)
  let matrix ← engine.long.project.Matrix.new self.toss i
  let s := alloc.vec.Vec.deref rows
  let weights ← engine.long.project.adjoints i ring.BASE s
  ok
    {
      i,
      matrix,
      table := table1,
      degree := ring.BASE,
      span := engine.params.ROWS,
      weights,
      sums,
      passed := engine.params.ROWS
    }

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::test]: loop body 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.test_loop0_loop0_loop0.body
  (v : alloc.vec.Vec Std.I128) («at» : Std.Usize) (prime : ring.prime.Prime)
  (weights : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let i ← Slice.index_usize weights r
    let i1 ← «at» + r
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v i1
    let i3 ← ring.prime.Prime.of_wide prime i2
    let i4 ← ring.prime.Prime.mul prime i i3
    let sum1 ← ring.prime.Prime.add prime sum i4
    ok (cont (iter1, sum1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::test]: loop 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.test_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  («at» : Std.Usize) (prime : ring.prime.Prime) (weights : Slice Std.U64)
  (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => engine.long.project.Links.test_loop0_loop0_loop0.body
      v «at» prime weights iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::test]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.test_loop0_loop0.body
  (v : alloc.vec.Vec Std.I128) (v1 : alloc.vec.Vec ring.residues.Residues)
  (claims : Slice ring.residues.Residues) (c : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some g =>
    let a ← ring.prime.PRIMES
    let prime ← Array.index_usize a g
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) v1 c
    let weights ← ring.residues.Residues.row r g
    let sum ←
      engine.long.project.Links.test_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.params.ROWS } v «at» prime weights
        0#u64
    let r1 ← Slice.index_usize claims c
    let s ← ring.residues.Residues.row r1 g
    let i ← Slice.index_usize s 0#usize
    ok (cont (iter1, holds && (sum = i)))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::test]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.test_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (v1 : alloc.vec.Vec ring.residues.Residues)
  (claims : Slice ring.residues.Residues) (holds : Bool) (c : Std.Usize)
  («at» : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => engine.long.project.Links.test_loop0_loop0.body v
      v1 claims c «at» iter1 holds1)
    (iter, holds)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::test]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.test_loop0.body
  (self : engine.long.project.Links) (claims : Slice ring.residues.Residues)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some c =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) self.bw c
    let i ← c / engine.params.LINKS_EACH
    let «at» ← engine.params.ROWS * i
    let i1 ← ring.prime.Modulus.first r.modulus
    let i2 ← ring.prime.Modulus.end r.modulus
    let holds1 ←
      engine.long.project.Links.test_loop0_loop0 { start := i1, «end» := i2 }
        self.projections self.bw claims holds c «at»
    ok (cont (iter1, holds1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::test]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.test_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.project.Links)
  (claims : Slice ring.residues.Residues) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => engine.long.project.Links.test_loop0.body self
      claims iter1 holds1)
    (iter, holds)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::test]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Links.test
  (self : engine.long.project.Links) (claims : Slice ring.residues.Residues) :
  Result (core.result.Result Unit error.Abort)
  := do
  let i ← engine.params.LINKS
  let holds ←
    engine.long.project.Links.test_loop0 { start := 0#usize, «end» := i } self
      claims true
  error.check error.Abort.Link holds

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::weigh]: loop body 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.weigh_loop0_loop0_loop0.body
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (stream : moulin_core.hash.Stream) (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × (Slice Std.U64)) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some r =>
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let (i, stream1) ← ring.prime.Prime.draw p stream
    let s ← Slice.update row r i
    ok (cont (iter1, stream1, s))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::weigh]: loop 2:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.weigh_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize)
  (stream : moulin_core.hash.Stream) (row : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, stream1, row1) =>
      engine.long.project.Links.weigh_loop0_loop0_loop0.body g iter1 stream1
      row1)
    (iter, stream, row)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::weigh]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.weigh_loop0_loop0.body
  (toss1 : toss.Coin) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (weights : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some g =>
    let stream ← toss.Coin.stream toss1 c g
    let (row, row_mut_back) ← ring.residues.Residues.row_mut weights g
    let row1 ←
      engine.long.project.Links.weigh_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.params.ROWS } g stream row
    let weights1 := row_mut_back row1
    ok (cont (iter1, weights1))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::weigh]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.weigh_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (toss1 : toss.Coin) (c : Std.Usize)
  (weights : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, weights1) => engine.long.project.Links.weigh_loop0_loop0.body
      toss1 c iter1 weights1)
    (iter, weights)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::weigh]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.Links.weigh_loop0.body
  (toss1 : toss.Coin) (iter : core.ops.range.Range Std.Usize)
  (self : engine.long.project.Links) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Links) engine.long.project.Links)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let i ← c / engine.params.LINKS_EACH
    let modulus ← Array.index_usize engine.params.LINK_MODULI i
    let weights ← ring.residues.Residues.zero modulus engine.params.ROWS
    let i1 ← ring.prime.Modulus.first modulus
    let i2 ← ring.prime.Modulus.end modulus
    let weights1 ←
      engine.long.project.Links.weigh_loop0_loop0 { start := i1, «end» := i2 }
        toss1 c weights
    let v ← alloc.vec.Vec.push self.bw weights1
    ok (cont (iter1, { self with bw := v }))

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::weigh]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.Links.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.project.Links)
  (toss1 : toss.Coin) :
  Result engine.long.project.Links
  := do
  loop
    (fun (iter1, self1) => engine.long.project.Links.weigh_loop0.body toss1
      iter1 self1)
    (iter, self)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::weigh]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Links.weigh
  (self : engine.long.project.Links) (toss1 : toss.Coin) :
  Result engine.long.project.Links
  := do
  let i ← engine.params.LINKS
  engine.long.project.Links.weigh_loop0 { start := 0#usize, «end» := i } self
    toss1

/-- [moulin_mpc::engine::long::project::short]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.short_loop0_loop0.body
  (projections : Slice Std.I128) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (squares : ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ring.int192.I192)
    ring.int192.I192)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares)
  | some r =>
    let i1 ← engine.params.ROWS * i
    let i2 ← i1 + r
    let x ← Slice.index_usize projections i2
    let i3 ← ring.int192.I192.from_i128 x
    let i4 ← ring.int192.I192.mul_i128 i3 x
    let squares1 ← ring.int192.I192.add squares i4
    ok (cont (iter1, squares1))

/-- [moulin_mpc::engine::long::project::short]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.short_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (projections : Slice Std.I128)
  (i : Std.Usize) (squares : ring.int192.I192) :
  Result ring.int192.I192
  := do
  loop
    (fun (iter1, squares1) => engine.long.project.short_loop0_loop0.body
      projections i iter1 squares1)
    (iter, squares)

/-- [moulin_mpc::engine::long::project::short]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.short_loop0.body
  (projections : Slice Std.I128) (parties1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (outside : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some i =>
    let squares ←
      engine.long.project.short_loop0_loop0
        { start := 0#usize, «end» := engine.params.ROWS } projections i
        ring.int192.I192.ZERO
    let a ← engine.long.params.SQUARES_BOUNDS
    let i1 ← Array.index_usize a i
    let i2 ← parties1 * parties1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← ring.int192.I192.mul_u64 i1 i3
    let i5 ← ring.int192.I192.sub i4 squares
    let i6 ← ring.int192.I192.sign i5
    let outside1 ← lift (outside ||| i6)
    ok (cont (iter1, outside1))

/-- [moulin_mpc::engine::long::project::short]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.short_loop0
  (iter : core.ops.range.Range Std.Usize) (projections : Slice Std.I128)
  (parties1 : Std.Usize) (outside : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, outside1) => engine.long.project.short_loop0.body projections
      parties1 iter1 outside1)
    (iter, outside)

/-- [moulin_mpc::engine::long::project::short]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.short
  (projections : Slice Std.I128) (parties1 : Std.Usize) : Result Bool := do
  let outside ←
    engine.long.project.short_loop0 { start := 0#usize, «end» := 3#usize }
      projections parties1 0#u64
  let i ← ct.open core.marker.CopyU64 outside
  ok (i = 0#u64)

/-- [moulin_mpc::engine::long::project::{moulin_mpc::engine::long::project::Links}::new]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.Links.new
  (toss1 : toss.Coin) (projections : alloc.vec.Vec Std.I128)
  (parties1 : Std.Usize) :
  Result (core.result.Result engine.long.project.Links error.Abort)
  := do
  let s := alloc.vec.Vec.deref projections
  let b ← engine.long.project.short s parties1
  let r ← error.check error.Abort.Projection b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok
      {
        toss := toss1,
        projections,
        bw := (alloc.vec.Vec.new ring.residues.Residues)
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      engine.long.project.Links (core.convert.FromSame error.Abort) residual

/-- [moulin_mpc::engine::long::project::read]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.read_loop.body
  (i : Std.Usize) (parties1 : Std.Usize) (sums : alloc.vec.Vec Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (projections : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done projections)
  | some r =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) sums
        r
    let i2 ← lift (UScalar.hcast .I128 i1)
    let i3 ← lift (UScalar.hcast .I128 parties1)
    let i4 ← Array.index_usize engine.long.params.PROJECTION_BITS i
    let i5 ← i4 - 1#u32
    let i6 ← i3 <<< i5
    let i7 ← i2 - i6
    let projections1 ← alloc.vec.Vec.push projections i7
    ok (cont (iter1, projections1))

/-- [moulin_mpc::engine::long::project::read]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.read_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (parties1 : Std.Usize) (projections : alloc.vec.Vec Std.I128)
  (sums : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, projections1) => engine.long.project.read_loop.body i parties1
      sums iter1 projections1)
    (iter, projections)

/-- [moulin_mpc::engine::long::project::read]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.read
  (i : Std.Usize) (summed : moulin_core.pack.Vector) (bytes : Slice Std.U8)
  (parties1 : Std.Usize) (projections : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  let sums ← wire.read_long summed bytes
  engine.long.project.read_loop
    { start := 0#usize, «end» := engine.params.ROWS } i parties1 projections
    sums

/-- [moulin_mpc::engine::long::project::form]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.form
  (i : Std.Usize) : Result moulin_core.pack.Vector := do
  let i1 ← Array.index_usize engine.long.params.PROJECTION_BITS i
  moulin_core.pack.Vector.integers engine.params.ROWS i1

/-- [moulin_mpc::engine::long::project::write]: loop body 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.write_loop0_loop0.body
  (projections : Slice Std.I128) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (shifted : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shifted)
  | some r =>
    let i1 ← engine.params.ROWS * i
    let i2 ← i1 + r
    let i3 ← Slice.index_usize projections i2
    let i4 ← ct.open core.marker.CopyI128 i3
    let i5 ← Array.index_usize engine.long.params.PROJECTION_BITS i
    let i6 ← i5 - 1#u32
    let i7 ← 1#i128 <<< i6
    let i8 ← lift (core.num.I128.wrapping_add i4 i7)
    let i9 ← lift (IScalar.hcast .U128 i8)
    let shifted1 ← alloc.vec.Vec.push shifted i9
    ok (cont (iter1, shifted1))

/-- [moulin_mpc::engine::long::project::write]: loop 1:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.write_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (projections : Slice Std.I128)
  (i : Std.Usize) (shifted : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, shifted1) => engine.long.project.write_loop0_loop0.body
      projections i iter1 shifted1)
    (iter, shifted)

/-- [moulin_mpc::engine::long::project::write]: loop body 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.project.write_loop0.body
  (projections : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (fields : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fields)
  | some i =>
    let shifted ←
      engine.long.project.write_loop0_loop0
        { start := 0#usize, «end» := engine.params.ROWS } projections i
        (alloc.vec.Vec.new Std.U128)
    let v ← engine.long.project.form i
    let s := alloc.vec.Vec.deref shifted
    let bytes ← wire.write_long v (alloc.vec.Vec.new Std.U8) s
    let fields1 ← alloc.vec.Vec.push fields bytes
    ok (cont (iter1, fields1))

/-- [moulin_mpc::engine::long::project::write]: loop 0:
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.project.write_loop0
  (iter : core.ops.range.Range Std.Usize) (projections : Slice Std.I128)
  (fields : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, fields1) => engine.long.project.write_loop0.body projections
      iter1 fields1)
    (iter, fields)

/-- [moulin_mpc::engine::long::project::write]:
    Source: 'moulin/mpc/src/engine/project.rs' -/
def _root_.moulin_mpc.engine.long.project.write
  (projections : Slice Std.I128) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort)
  := do
  let b ← engine.long.project.short projections 1#usize
  let r ← error.check error.Abort.OwnProjection b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let fields ←
      engine.long.project.write_loop0 { start := 0#usize, «end» := 3#usize }
        projections (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok fields)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      error.Abort) residual

/-- [moulin_mpc::engine::long::project::_]
    Source: 'moulin/mpc/src/engine/project.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.project._ : Result Unit := do
  let i ← 2#u32 * 49#u32
  let i1 ← engine.long.project.MOST_PASSED
  let i2 ← core.num.Usize.ilog2 i1
  let i3 ← i + i2
  massert (i3 <= engine.long.project.LIFT_BITS)

end moulin_mpc
