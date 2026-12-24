-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.CircuitHot
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hadamard
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Ntt
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.CoreSrcOpsArith
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::program::{moulin_majority_full::program::Wires}::wire]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.wire
  (self : program.Wires) (lists : Slice program.Wire) (i : Std.Usize) :
  Result Std.Usize
  := do
  if self.listed = 0#u32
  then
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← self.step * i1
    let i3 ← self.at + i2
    ok (UScalar.cast .Usize i3)
  else
    let i1 ← lift (UScalar.cast .Usize self.at)
    let i2 ← i1 + i
    let w ← Slice.index_usize lists i2
    ok (UScalar.cast .Usize w)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::added]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.added
  (self : program.Program) (claims : program.Claims) (k : Std.Usize) :
  Result field.Fp
  := do
  if claims.v.len = 0#u32
  then ok field.Fp.ZERO
  else
    if claims.less = 0#u32
    then
      let v ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points
      let s := alloc.vec.Vec.deref self.lists
      let i ← program.Wires.wire claims.v s k
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i
    else
      let v ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points
      let s := alloc.vec.Vec.deref self.lists
      let i ← program.Wires.wire claims.v s k
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v
          i
      field.Fp.Insts.CoreOpsArithNegFp.neg f

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::waiting]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.waiting (self : program.Program) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.values
  self.count - i

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::outbound]: loop body 2:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.outbound_loop0_loop0_loop0.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (w : program.Wires) (w1 : program.Wires)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some «at» =>
    let s1 := alloc.vec.Vec.deref v
    let x ← program.Wires.wire w s1 «at»
    let s2 := alloc.vec.Vec.deref v
    let y ← program.Wires.wire w1 s2 «at»
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1 x
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v2 y
    let i ← field.Fp.times f f1
    let sum1 ← lift (core.num.U128.wrapping_add sum i)
    ok (cont (iter1, sum1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::outbound]: loop 2:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.outbound_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (w : program.Wires) (w1 : program.Wires) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => program.Program.outbound_loop0_loop0_loop0.body s v w
      w1 iter1 sum1)
    (iter, sum)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::outbound]: loop body 1:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.outbound_loop0_loop0.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64)
  (w : program.Wires) (w1 : program.Wires) (w2 : program.Wires) (i7 : Std.U32)
  (i8 : Std.U32) (i9 : Std.U32) (per : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (outbound : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outbound)
  | some k =>
    let i10 ← per * k
    let i11 ← k + 1#usize
    let i12 ← per * i11
    let sum ←
      program.Program.outbound_loop0_loop0_loop0 { start := i10, «end» := i12 }
        s v4 w w1 0#u128
    let f ← field.Fp.reduce_sum sum
    let f1 ←
      program.Program.added
        {
          points := s,
          follows := i,
          received := i1,
          signs := i2,
          dealt := a,
          taken := a1,
          wires := i3,
          nodes := v,
          terms := v1,
          inputs := v2,
          maps := v3,
          floor := i4,
          lists := v4,
          bounds := v5,
          kept := v6,
          claims := v7,
          count := i5,
          products := i6,
          values := v8,
          used := v9
        } { x := w, y := w1, v := w2, len := i7, per := i8, less := i9 } k
    let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let outbound1 ←
      secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes outbound f2
    ok (cont (iter1, outbound1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::outbound]: loop 1:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.outbound_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64)
  (outbound : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (w1 : program.Wires) (w2 : program.Wires) (i7 : Std.U32) (i8 : Std.U32)
  (i9 : Std.U32) (per : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, outbound1) => program.Program.outbound_loop0_loop0.body s i i1
      i2 a a1 i3 v v1 v2 v3 i4 v4 v5 v6 v7 i5 i6 v8 v9 w w1 w2 i7 i8 i9 per
      iter1 outbound1)
    (iter, outbound)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::outbound]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.outbound_loop0.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (outbound : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outbound)
  | some c =>
    let claims ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Claims) v7 c
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Claims) v7 c
    let per ← lift (UScalar.cast .Usize c1.per)
    let i7 ← lift (UScalar.cast .Usize claims.len)
    let outbound1 ←
      program.Program.outbound_loop0_loop0 { start := 0#usize, «end» := i7 } s
        i i1 i2 a a1 i3 v v1 v2 v3 i4 v4 v5 v6 v7 i5 i6 v8 v9 outbound 
        claims.x claims.y claims.v claims.len claims.per claims.less per
    ok (cont (iter1, outbound1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::outbound]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.outbound_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64)
  (outbound : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, outbound1) => program.Program.outbound_loop0.body s i i1 i2 a
      a1 i3 v v1 v2 v3 i4 v4 v5 v6 v7 i5 i6 v8 v9 iter1 outbound1)
    (iter, outbound)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::outbound]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.outbound
  (self : program.Program) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  if self.follows = 1#usize
  then
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes)
  else
    let i ← program.Program.waiting self
    let v := alloc.vec.Vec.with_capacity field.Fp i
    let outbound ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    let i1 := alloc.vec.Vec.len self.claims
    program.Program.outbound_loop0 { start := self.received, «end» := i1 }
      self.points self.follows self.received self.signs self.dealt self.taken
      self.wires self.nodes self.terms self.inputs self.maps self.floor
      self.lists self.bounds self.kept self.claims self.count self.products
      self.values self.used outbound

/-- [moulin_majority_full::program::{moulin_majority_full::program::Wires}::dealt]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.dealt
  (places : core.ops.range.Range Std.Usize) : Result program.Wires := do
  let i ← lift (UScalar.cast .U32 places.start)
  let i1 ← places.end - places.start
  let i2 ← lift (UScalar.cast .U32 i1)
  ok { «at» := i, len := i2, step := 1#u32, listed := 0#u32 }

/-- [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Wires}::clone]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.Insts.CoreCloneClone.clone
  (self : program.Wires) : Result program.Wires := do
  ok self

/-- Trait implementation: [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Wires}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wires.Insts.CoreCloneClone : core.clone.Clone program.Wires := {
  clone := program.Wires.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::program::{moulin_majority_full::program::Dealt}::index]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Dealt.index (self : program.Dealt) : Result Std.Usize := do
  match self with
  | program.Dealt.Plain => ok 0#usize
  | program.Dealt.Kept => ok 1#usize

/-- [moulin_majority_full::program::LANES]
    Source: 'moulin/majority-full/src/program.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.program.LANES : Std.Usize := 1#usize

/-- [moulin_majority_full::program::TERMS]
    Source: 'moulin/majority-full/src/program.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.program.TERMS : Std.Usize := 0#usize

/-- [moulin_majority_full::program::{moulin_majority_full::program::Mapping}::apply]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Mapping.apply
  (self : program.Mapping) (x : Slice field.Fp) : Result (Slice field.Fp) := do
  match self with
  | program.Mapping.Slots => ntt.forward_each x
  | program.Mapping.Coefficients => ntt.inverse_each x
  | program.Mapping.Mixer => hadamard.on_blocks x
  | program.Mapping.OneHot => circuit.hot.one_hot x

/-- [moulin_majority_full::program::KEPT]
    Source: 'moulin/majority-full/src/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.program.KEPT : Result Std.U32 := 1#u32 <<< 31#i32

/-- [moulin_majority_full::program::NONE]
    Source: 'moulin/majority-full/src/program.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.program.NONE : Std.U32 := core.num.U32.MAX

/-- [moulin_majority_full::program::{moulin_majority_full::program::By}::lane]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.By.lane
  (self : program.By) (kept : Slice field.Fp) (revealed : Slice field.Fp)
  (i : Std.Usize) :
  Result field.Fp
  := do
  if self.first = program.NONE
  then ok self.scale
  else
    let i1 ← program.KEPT
    if self.first >= i1
    then
      let i2 ← program.KEPT
      let i3 ← self.first - i2
      let i4 ← lift (UScalar.cast .Usize i3)
      let i5 ← i4 + i
      let f ← Slice.index_usize kept i5
      field.Fp.Insts.CoreOpsArithMulFpFp.mul self.scale f
    else
      let i2 ← lift (UScalar.cast .Usize self.first)
      let i3 ← i2 + i
      let f ← Slice.index_usize revealed i3
      field.Fp.Insts.CoreOpsArithMulFpFp.mul self.scale f

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::evaluate]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.evaluate_loop0.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Term)
  (out : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Term)
        v t
    let (wire1, factor) := t1
    let i ← lift (UScalar.cast .Usize wire1)
    massert (i < out)
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← lift (UScalar.cast .Usize wire1)
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1
        i1
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f factor
    let sum1 ← field.Fp.Insts.CoreOpsArithAddFpFp.add sum f1
    ok (cont (iter1, sum1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::evaluate]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.evaluate_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Term)
  (out : Std.Usize) (sum : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, sum1) => program.Program.evaluate_loop0.body s v out iter1
      sum1)
    (iter, sum)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::evaluate]: loop body 2:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.evaluate_loop1_loop0.body
  (v : alloc.vec.Vec program.Wire) (v1 : alloc.vec.Vec field.Fp)
  (v2 : alloc.vec.Vec field.Fp) (out : Std.Usize) (wires : program.Wires)
  («by» : program.By) (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let s1 := alloc.vec.Vec.deref v
    let wire1 ← program.Wires.wire wires s1 i
    massert (wire1 < out)
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← out + i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v3
        i1
    let v4 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v4
        wire1
    let s2 := alloc.vec.Vec.deref v1
    let s3 := alloc.vec.Vec.deref v2
    let f2 ← program.By.lane «by» s2 s3 i
    let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let (v5, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i2 ← out + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v5 i2
    let v6 := index_mut_back f4
    let s4 := deref_mut_back v6
    ok (cont (iter1, s4))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::evaluate]: loop 2:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.evaluate_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (v1 : alloc.vec.Vec field.Fp) (v2 : alloc.vec.Vec field.Fp) (out : Std.Usize)
  (wires : program.Wires) («by» : program.By) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, s1) => program.Program.evaluate_loop1_loop0.body v v1 v2 out
      wires «by» iter1 s1)
    (iter, s)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::evaluate]: loop body 1:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.evaluate_loop1.body
  (v : alloc.vec.Vec (program.Wires × program.By))
  (v1 : alloc.vec.Vec program.Wire) (v2 : alloc.vec.Vec field.Fp)
  (v3 : alloc.vec.Vec field.Fp) (out : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some input =>
    let (wires, «by») ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wires
        × program.By)) v input
    let s1 ←
      program.Program.evaluate_loop1_loop0 { start := 0#usize, «end» := len } s
        v1 v2 v3 out wires «by»
    ok (cont (iter1, s1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::evaluate]: loop 1:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.evaluate_loop1
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (v : alloc.vec.Vec (program.Wires × program.By))
  (v1 : alloc.vec.Vec program.Wire) (v2 : alloc.vec.Vec field.Fp)
  (v3 : alloc.vec.Vec field.Fp) (out : Std.Usize) (len : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, s1) => program.Program.evaluate_loop1.body v v1 v2 v3 out len
      iter1 s1)
    (iter, s)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::evaluate]: loop body 3:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.evaluate_loop2.body
  (v : alloc.vec.Vec program.Wire) (out : Std.Usize) (input : program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let s1 := alloc.vec.Vec.deref v
    let wire1 ← program.Wires.wire input s1 i
    massert (wire1 < out)
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1
        wire1
    let (v2, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← out + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v2 i1
    let v3 := index_mut_back f
    let s2 := deref_mut_back v3
    ok (cont (iter1, s2))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::evaluate]: loop 3:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.evaluate_loop2
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (out : Std.Usize) (input : program.Wires) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, s1) => program.Program.evaluate_loop2.body v out input iter1
      s1)
    (iter, s)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::evaluate]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.evaluate
  (self : program.Program) (node : program.Node) : Result program.Program := do
  if self.follows = 1#usize
  then ok self
  else
    let out ← lift (UScalar.cast .Usize node.out)
    let len ← lift (UScalar.cast .Usize node.len)
    if node.kind = program.TERMS
    then
      let i ← node.first + node.count
      let sum ←
        program.Program.evaluate_loop0 { start := node.first, «end» := i }
          self.points self.terms out field.Fp.ZERO
      let (v, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          field.Fp) v out
      let v1 := index_mut_back sum
      let s := deref_mut_back v1
      ok { self with points := s }
    else
      if node.kind = program.LANES
      then
        let i ← node.first + node.count
        let s ←
          program.Program.evaluate_loop1 { start := node.first, «end» := i }
            self.points self.inputs self.lists self.kept self.values out len
        ok { self with points := s }
      else
        let (input, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (program.Wires × program.By)) self.inputs node.first
        let s ←
          program.Program.evaluate_loop2 { start := 0#usize, «end» := len }
            self.points self.lists out input
        let m ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Mapping) self.maps node.map
        let (v, deref_mut_back) ←
          secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) s
        let i ← out + len
        let (s1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            field.Fp) v { start := out, «end» := i }
        let s2 ← program.Mapping.apply m s1
        let v1 := index_mut_back s2
        let s3 := deref_mut_back v1
        ok { self with points := s3 }

/-- [moulin_majority_full::program::MAP]
    Source: 'moulin/majority-full/src/program.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.program.MAP : Std.Usize := 2#usize

/-- [moulin_majority_full::program::{moulin_majority_full::program::Wires}::run]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.run
  (first : program.Wire) (len : Std.Usize) : Result program.Wires := do
  let i ← lift (UScalar.cast .U32 len)
  ok { «at» := first, len := i, step := 1#u32, listed := 0#u32 }

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::node]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.node
  (self : program.Program) (len : Std.Usize) (kind : Std.Usize)
  (first : Std.Usize) (count : Std.Usize) (waits : Bool) :
  Result (program.Wires × program.Program)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.maps
  let map ←
    if b
    then ok 0#usize
    else let i := alloc.vec.Vec.len self.maps
         i - 1#usize
  let out ← lift (UScalar.cast .U32 self.wires)
  let i ← lift (UScalar.cast .U32 len)
  let i1 ← self.wires + len
  let i2 ← lift (UScalar.cast .Usize program.NONE)
  massert (i1 < i2)
  let s ←
    if self.follows = 0#usize
    then
      do
      let v ←
        alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO len
      let s1 := alloc.vec.Vec.deref v
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        self.points s1
    else ok self.points
  let (s1, i3, i4, i5, a, a1, i6, v, v1, v2, v3, i7, v4, v5, v6, v7, i8, i9,
    v8, v9) ←
    if waits
    then
      do
      let v10 ←
        alloc.vec.Vec.push self.nodes
          ({ out, len := i, kind, first, count, map } : program.Node)
      let i10 ← lift (UScalar.cast .Usize out)
      let i11 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize self.floor i10
      ok (s, self.follows, self.received, self.signs, self.dealt, self.taken,
        i1, v10, self.terms, self.inputs, self.maps, i11, self.lists,
        self.bounds, self.kept, self.claims, self.count, self.products,
        self.values, self.used)
    else
      do
      let self1 ←
        program.Program.evaluate { self with points := s, wires := i1 }
          { out, len := i, kind, first, count, map }
      let (v10, v11) ←
        if kind = program.TERMS
        then
          do
          let v12 ← alloc.vec.Vec.truncate Global self1.terms first
          ok (v12, self1.inputs)
        else
          do
          let v12 ← alloc.vec.Vec.truncate Global self1.inputs first
          ok (self1.terms, v12)
      let v12 ←
        if kind = program.MAP
        then
          do
          let i10 := alloc.vec.Vec.len self1.maps
          let i11 ← i10 - 1#usize
          alloc.vec.Vec.truncate Global self1.maps i11
        else ok self1.maps
      ok (self1.points, self1.follows, self1.received, self1.signs,
        self1.dealt, self1.taken, self1.wires, self1.nodes, v10, v11, v12,
        self1.floor, self1.lists, self1.bounds, self1.kept, self1.claims,
        self1.count, self1.products, self1.values, self1.used)
  let w ← program.Wires.run out len
  ok (w,
    {
      points := s1,
      follows := i3,
      received := i4,
      signs := i5,
      dealt := a,
      taken := a1,
      wires := i6,
      nodes := v,
      terms := v1,
      inputs := v2,
      maps := v3,
      floor := i7,
      lists := v4,
      bounds := v5,
      kept := v6,
      claims := v7,
      count := i8,
      products := i9,
      values := v8,
      used := v9
    })

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::waits_at]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.waits_at_loop.body
  (v : alloc.vec.Vec program.Node) (i : Std.U32) (low : Std.Usize)
  (high : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if low < high
  then
    let i1 ← high - low
    let i2 ← i1 / 2#usize
    let middle ← low + i2
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v middle
    if n.out <= i
    then let low1 ← middle + 1#usize
         ok (cont (low1, high))
    else ok (cont (low, middle))
  else ok (done low)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::waits_at]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.waits_at_loop
  (v : alloc.vec.Vec program.Node) (i : Std.U32) (low : Std.Usize)
  (high : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (low1, high1) => program.Program.waits_at_loop.body v i low1 high1)
    (low, high)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::waits_at]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.waits_at
  (self : program.Program) (wire1 : program.Wire) : Result Bool := do
  let i ← lift (UScalar.cast .Usize wire1)
  if i < self.floor
  then ok false
  else
    let high := alloc.vec.Vec.len self.nodes
    let low ← program.Program.waits_at_loop self.nodes wire1 0#usize high
    if low > 0#usize
    then
      let i1 ← low - 1#usize
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self.nodes i1
      let i2 ← low - 1#usize
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self.nodes i2
      let i3 ← n.out + n1.len
      ok (wire1 < i3)
    else ok false

/-- [moulin_majority_full::program::{moulin_majority_full::program::Wires}::len]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.impl.len (self : program.Wires) : Result Std.Usize := do
  ok (UScalar.cast .Usize self.len)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::at]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.at
  (self : program.Program) (wires : program.Wires) (i : Std.Usize) :
  Result program.Wire
  := do
  let i1 ← program.Wires.impl.len wires
  massert (i < i1)
  let s := alloc.vec.Vec.deref self.lists
  let i2 ← program.Wires.wire wires s i
  let i3 ← lift (UScalar.cast .U32 i2)
  ok i3

/-- [moulin_majority_full::program::{moulin_majority_full::program::Wires}::is_empty]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.is_empty (self : program.Wires) : Result Bool := do
  ok (self.len = 0#u32)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::waits]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.waits_loop.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64) (i7 : Std.U32)
  (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done false)
  | some i11 =>
    let w ←
      program.Program.at
        {
          points := s,
          follows := i,
          received := i1,
          signs := i2,
          dealt := a,
          taken := a1,
          wires := i3,
          nodes := v,
          terms := v1,
          inputs := v2,
          maps := v3,
          floor := i4,
          lists := v4,
          bounds := v5,
          kept := v6,
          claims := v7,
          count := i5,
          products := i6,
          values := v8,
          used := v9
        } { «at» := i7, len := i8, step := i9, listed := i10 } i11
    let b ←
      program.Program.waits_at
        {
          points := s,
          follows := i,
          received := i1,
          signs := i2,
          dealt := a,
          taken := a1,
          wires := i3,
          nodes := v,
          terms := v1,
          inputs := v2,
          maps := v3,
          floor := i4,
          lists := v4,
          bounds := v5,
          kept := v6,
          claims := v7,
          count := i5,
          products := i6,
          values := v8,
          used := v9
        } w
    if b
    then ok (done true)
    else ok (cont iter1)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::waits]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.waits_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64) (i7 : Std.U32)
  (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32) :
  Result Bool
  := do
  loop
    (fun iter1 => program.Program.waits_loop.body s i i1 i2 a a1 i3 v v1 v2 v3
      i4 v4 v5 v6 v7 i5 i6 v8 v9 i7 i8 i9 i10 iter1)
    iter

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::waits]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.waits
  (self : program.Program) (wires : program.Wires) : Result Bool := do
  let b ← program.Wires.is_empty wires
  if b
  then ok false
  else
    let b1 ← alloc.vec.Vec.is_empty Global self.nodes
    if b1
    then ok false
    else
      let (i, greatest) ←
        match wires.listed with
        | 0#uscalar =>
          do
          let w ← program.Program.at self wires 0#usize
          let i1 ← program.Wires.impl.len wires
          let i2 ← i1 - 1#usize
          let w1 ← program.Program.at self wires i2
          let greatest1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU32 w w1
          ok (0#u32, greatest1)
        | _ =>
          do
          let i1 ← lift (UScalar.cast .Usize wires.listed)
          let i2 ← i1 - 1#usize
          let a ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U32 2#usize)) self.bounds i2
          let greatest1 ← Array.index_usize a 1#usize
          ok (wires.listed, greatest1)
      let i1 ← lift (UScalar.cast .Usize greatest)
      if i1 < self.floor
      then ok false
      else
        let i2 ← program.Wires.impl.len { wires with listed := i }
        program.Program.waits_loop { start := 0#usize, «end» := i2 }
          self.points self.follows self.received self.signs self.dealt
          self.taken self.wires self.nodes self.terms self.inputs self.maps
          self.floor self.lists self.bounds self.kept self.claims self.count
          self.products self.values self.used wires.at wires.len wires.step i

/-- [moulin_majority_full::program::{moulin_majority_full::program::By}::reads_revealed]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.By.reads_revealed
  (self : program.By) (len : Std.Usize) : Result (Option Std.Usize) := do
  let i ← program.KEPT
  let i1 ← lift (self.first &&& i)
  if i1 = 0#u32
  then
    if len > 0#usize
    then
      let i2 ← lift (UScalar.cast .Usize self.first)
      let i3 ← i2 + len
      let i4 ← i3 - 1#usize
      ok (some i4)
    else ok none
  else ok none

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::lanes]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.lanes_loop.body
  (inputs : Slice (program.Wires × program.By)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (waits : Bool) (most : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Bool × (Option Std.Usize)) (program.Program × Bool × (Option Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, waits, most))
  | some i =>
    let (wires, _) ← Slice.index_usize inputs i
    let (_, «by») ← Slice.index_usize inputs i
    let i1 ← program.Wires.impl.len wires
    massert (i1 = len)
    let o1 ← program.By.reads_revealed «by» len
    let (self1, waits1, most1, iter2) ←
      match o1 with
      | none => ok (self, waits, most, iter1)
      | some last =>
        do
        let i2 := alloc.vec.Vec.len self.values
        let waits2 ← if last >= i2
                     then ok true
                     else ok waits
        let i3 ←
          match most with
          | none => ok last
          | some most2 => if most2 >= last
                          then ok most2
                          else ok last
        ok (self, waits2, some i3, iter1)
    if waits1
    then ok (cont (iter2, self1, true, most1))
    else
      let waits2 ← program.Program.waits self1 wires
      ok (cont (iter2, self1, waits2, most1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::lanes]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (inputs : Slice (program.Wires × program.By)) (len : Std.Usize)
  (waits : Bool) (most : Option Std.Usize) :
  Result (program.Program × Bool × (Option Std.Usize))
  := do
  loop
    (fun (iter1, self1, waits1, most1) => program.Program.lanes_loop.body
      inputs len iter1 self1 waits1 most1)
    (iter, self, waits, most)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::lanes]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.lanes
  (self : program.Program) (inputs : Slice (program.Wires × program.By)) :
  Result (program.Wires × program.Program)
  := do
  let b ← core.slice.Slice.is_empty inputs
  massert (¬ b)
  let (w, _) ← Slice.index_usize inputs 0#usize
  let len ← program.Wires.impl.len w
  let i := Slice.len inputs
  let (self1, waits, most) ←
    program.Program.lanes_loop { start := 0#usize, «end» := i } self inputs len
      false none
  let self2 ←
    match most with
    | none => ok self1
    | some last => do
                   massert (last < self1.count)
                   ok self1
  let first := alloc.vec.Vec.len self2.inputs
  let v ←
    alloc.vec.Vec.extend_from_slice (BuiltinClone (program.Wires × program.By))
      self2.inputs inputs
  let i1 := Slice.len inputs
  program.Program.node { self2 with inputs := v } len program.LANES first i1
    waits

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::one]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.one (self : program.Program) : Result program.Wire := do
  let i ← Array.index_usize self.dealt 0#usize
  let i1 ← Array.index_usize self.dealt 1#usize
  let i2 ← i + i1
  let i3 ← lift (UScalar.cast .U32 i2)
  ok i3

/-- [moulin_majority_full::program::{moulin_majority_full::program::By}::revealed_at]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.By.revealed_at (first : Std.Usize) : Result program.By := do
  let i ← lift (UScalar.cast .U32 first)
  ok { scale := field.Fp.ONE, first := i }

/-- [moulin_majority_full::program::{moulin_majority_full::program::By}::number]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.By.number (scale : field.Fp) : Result program.By := do
  ok { scale, first := program.NONE }

/-- [moulin_majority_full::program::{moulin_majority_full::program::By}::ONE]
    Source: 'moulin/majority-full/src/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.program.By.ONE : Result program.By := program.By.number field.Fp.ONE

/-- [moulin_majority_full::program::{moulin_majority_full::program::Wires}::repeat]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.repeat
  (wire1 : program.Wire) (len : Std.Usize) : Result program.Wires := do
  let i ← lift (UScalar.cast .U32 len)
  ok { «at» := wire1, len := i, step := 0#u32, listed := 0#u32 }

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::unmasked]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.unmasked
  (self : program.Program) (masks : program.Wires)
  (revealed : core.ops.range.Range Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let w ← program.Program.one self
  let i ← program.Wires.impl.len masks
  let one ← program.Wires.repeat w i
  let b ← program.By.ONE
  let b1 ← program.By.revealed_at revealed.start
  let s ← lift (Array.to_slice (Array.make 2#usize [ (masks, b), (one, b1) ]))
  program.Program.lanes self s

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::claim]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.claim
  (self : program.Program) (claims : program.Claims) :
  Result ((core.ops.range.Range Std.Usize) × program.Program)
  := do
  let b ← program.Program.waits self claims.x
  let waits : Bool ←
    if b
    then ok true
    else
      do
      let b1 ← program.Program.waits self claims.y
      if b1
      then ok true
      else program.Program.waits self claims.v
  massert (¬ waits)
  let self1 ←
    if claims.len > 0#u32
    then
      do
      let v ← alloc.vec.Vec.push self.claims claims
      ok { self with claims := v }
    else ok self
  let i ← lift (UScalar.cast .Usize claims.len)
  let i1 ← self1.count + i
  let i2 ← program.Wires.impl.len claims.x
  let i3 ← self1.products + i2
  let i4 ← lift (UScalar.cast .Usize claims.len)
  let i5 ← i1 - i4
  ok ({ start := i5, «end» := i1 }, { self1 with count := i1, products := i3 })

/-- [moulin_majority_full::program::{impl core::cmp::Ord for moulin_majority_full::program::Wire}::cmp]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wire.Insts.CoreCmpOrd.cmp
  (self : program.Wire) (other : program.Wire) : Result Ordering := do
  ok (core.cmp.impls.OrdU32.cmp self other)

/-- [moulin_majority_full::program::{impl core::cmp::PartialOrd<moulin_majority_full::program::Wire> for moulin_majority_full::program::Wire}::partial_cmp]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wire.Insts.CoreCmpPartialOrdWire.partial_cmp
  (self : program.Wire) (other : program.Wire) : Result (Option Ordering) := do
  let o ← program.Wire.Insts.CoreCmpOrd.cmp self other
  ok (some o)

/-- [moulin_majority_full::program::{impl core::cmp::PartialEq<moulin_majority_full::program::Wire> for moulin_majority_full::program::Wire}::eq]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wire.Insts.CoreCmpPartialEqWire.eq
  (self : program.Wire) (other : program.Wire) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [moulin_majority_full::program::{impl core::cmp::PartialEq<moulin_majority_full::program::Wire> for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
impl_def program.Wire.Insts.CoreCmpPartialEqWire : core.cmp.PartialEq
  program.Wire program.Wire := {
  eq := program.Wire.Insts.CoreCmpPartialEqWire.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Wire.Insts.CoreCmpPartialEqWire
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::cmp::PartialOrd<moulin_majority_full::program::Wire> for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
impl_def program.Wire.Insts.CoreCmpPartialOrdWire : core.cmp.PartialOrd
  program.Wire program.Wire := {
  partialEqInst := program.Wire.Insts.CoreCmpPartialEqWire
  partial_cmp := program.Wire.Insts.CoreCmpPartialOrdWire.partial_cmp
  lt := core.cmp.PartialOrd.lt.trait_default program.Wire.Insts.CoreCmpPartialOrdWire
}

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::use_once]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.use_once_loop.body
  (masks : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let mask ← program.Program.at self masks i
    let i1 ← mask % 64#u32
    let bit ← 1#u64 <<< i1
    let i2 ← lift (UScalar.cast .Usize mask)
    let word ← i2 / 64#usize
    let i3 := alloc.vec.Vec.len self.used
    massert (word < i3)
    let w ← program.Program.one self
    let b ←
      core.cmp.PartialOrd.lt.trait_default program.Wire.Insts.CoreCmpPartialOrdWire
        mask w
    massert b
    let before ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.used word
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.used word
    let i4 ← lift (before ||| bit)
    let i5 ← lift (before &&& bit)
    massert (i5 = 0#u64)
    let v := index_mut_back i4
    ok (cont (iter1, { self with used := v }))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::use_once]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.use_once_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (masks : program.Wires) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.use_once_loop.body masks iter1
      self1)
    (iter, self)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::use_once]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.use_once
  (self : program.Program) (masks : program.Wires) :
  Result program.Program
  := do
  let i ← program.Wires.impl.len masks
  program.Program.use_once_loop { start := 0#usize, «end» := i } self masks

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::combine]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.combine
  (self : program.Program) (x : program.Wires) (a : field.Fp)
  (y : program.Wires) (b : field.Fp) :
  Result (program.Wires × program.Program)
  := do
  let b1 ← program.By.number a
  let b2 ← program.By.number b
  let s ← lift (Array.to_slice (Array.make 2#usize [ (x, b1), (y, b2) ]))
  program.Program.lanes self s

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::reveal_less]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.reveal_less
  (self : program.Program) (a : Array program.Wires 2#usize)
  (v : Option program.Wires) (masks : program.Wires) :
  Result ((core.ops.range.Range Std.Usize) × program.Program)
  := do
  let x ← Array.index_usize a 0#usize
  let y ← Array.index_usize a 1#usize
  let (x1, per) ←
    if masks.len = 0#u32
    then ok (x, 0#u32)
    else do
         let per1 ← x.len / masks.len
         ok (x, per1)
  massert (x1.len = y.len)
  let i ← per * masks.len
  massert (x1.len = i)
  let self1 ← program.Program.use_once self masks
  let (self2, v1, less) ←
    match v with
    | none => ok (self1, masks, 1#u32)
    | some v2 =>
      do
      let f ← field.Fp.Insts.CoreOpsArithNegFp.neg field.Fp.ONE
      let (w, self3) ← program.Program.combine self1 v2 field.Fp.ONE masks f
      ok (self3, w, 0#u32)
  program.Program.claim self2
    { x := x1, y, v := v1, len := masks.len, per, less }

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::take]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.take
  (self : program.Program) (kind : program.Dealt) (count : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let k ← program.Dealt.index kind
  let (self1, first) ←
    if k = 0#usize
    then ok (self, 0#usize)
    else do
         let first1 ← Array.index_usize self.dealt 0#usize
         ok (self, first1)
  let i ← Array.index_usize self1.taken k
  let i1 ← i + count
  let a ← Array.update self1.taken k i1
  let i2 ← Array.index_usize a k
  let i3 ← Array.index_usize self1.dealt k
  massert (i2 <= i3)
  let i4 ← Array.index_usize a k
  let i5 ← first + i4
  let i6 ← i5 - count
  let i7 ← Array.index_usize a k
  let i8 ← first + i7
  let w ← program.Wires.dealt { start := i6, «end» := i8 }
  ok (w, { self1 with taken := a })

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::masked]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.masked
  (self : program.Program) (kind : program.Dealt) (count : Std.Usize)
  (products : Array program.Wires 2#usize) (v : Option program.Wires) :
  Result (program.Masked × program.Program)
  := do
  let (masks, self1) ← program.Program.take self kind count
  let (revealed, self2) ← program.Program.reveal_less self1 products v masks
  let i ← program.Dealt.index kind
  let «end» ← Array.index_usize self2.taken i
  let (w, self3) ← program.Program.unmasked self2 masks revealed
  let i1 ← «end» - count
  ok ({ masks := { start := i1, «end» }, revealed, values := w }, self3)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::times]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.times
  (self : program.Program) (x : program.Wires) (y : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let i ← program.Wires.impl.len x
  let (m, self1) ←
    program.Program.masked self program.Dealt.Plain i
      (Array.make 2#usize [ x, y ]) none
  ok (m.values, self1)

/-- [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Wire}::clone]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wire.Insts.CoreCloneClone.clone
  (self : program.Wire) : Result program.Wire := do
  ok self

/-- Trait implementation: [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wire.Insts.CoreCloneClone : core.clone.Clone program.Wire := {
  clone := program.Wire.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::list]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.list_loop.body
  (wires : Slice program.Wire) (iter : core.ops.range.Range Std.Usize)
  (bounds : Array Std.U32 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    2#usize)) (Array Std.U32 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bounds)
  | some i =>
    let i1 ← Array.index_usize bounds 0#usize
    let w ← Slice.index_usize wires i
    let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 i1 w
    let i3 ← Array.index_usize bounds 1#usize
    let w1 ← Slice.index_usize wires i
    let i4 ← core.cmp.Ord.max.trait_default core.cmp.OrdU32 i3 w1
    ok (cont (iter1, Array.make 2#usize [ i2, i4 ]))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::list]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.list_loop
  (iter : core.ops.range.Range Std.Usize) (wires : Slice program.Wire)
  (bounds : Array Std.U32 2#usize) :
  Result (Array Std.U32 2#usize)
  := do
  loop
    (fun (iter1, bounds1) => program.Program.list_loop.body wires iter1
      bounds1)
    (iter, bounds)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::list]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.list
  (self : program.Program) (wires : Slice program.Wire) :
  Result (program.Wires × program.Program)
  := do
  let i := alloc.vec.Vec.len self.lists
  let «at» ← lift (UScalar.cast .U32 i)
  let b ← core.slice.Slice.is_empty wires
  if b
  then ok ({ «at», len := 0#u32, step := 1#u32, listed := 1#u32 }, self)
  else
    let v ←
      alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone
        self.lists wires
    let i1 := Slice.len wires
    let bounds ←
      program.Program.list_loop { start := 0#usize, «end» := i1 } wires
        (Array.make 2#usize [ core.num.U32.MAX, 0#u32 ])
    let v1 ← alloc.vec.Vec.push self.bounds bounds
    let i2 := alloc.vec.Vec.len v
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← i3 - «at»
    let i5 := alloc.vec.Vec.len v1
    let i6 ← lift (UScalar.cast .U32 i5)
    ok ({ «at», len := i4, step := 1#u32, listed := i6 },
      { self with lists := v, bounds := v1 })

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::concat]: loop body 1:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.concat_loop0_loop0.body
  (self : program.Program) (parts : Slice program.Wires) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let w ← Slice.index_usize parts p
    let w1 ← program.Program.at self w i
    let all1 ← alloc.vec.Vec.push all w1
    ok (cont (iter1, all1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::concat]: loop 1:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.concat_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (parts : Slice program.Wires) (all : alloc.vec.Vec program.Wire)
  (p : Std.Usize) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, all1) => program.Program.concat_loop0_loop0.body self parts p
      iter1 all1)
    (iter, all)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::concat]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.concat_loop0.body
  (self : program.Program) (parts : Slice program.Wires)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some p =>
    let w ← Slice.index_usize parts p
    let i ← program.Wires.impl.len w
    let all1 ←
      program.Program.concat_loop0_loop0 { start := 0#usize, «end» := i } self
        parts all p
    ok (cont (iter1, all1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::concat]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.concat_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (parts : Slice program.Wires) (all : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, all1) => program.Program.concat_loop0.body self parts iter1
      all1)
    (iter, all)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::concat]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.concat
  (self : program.Program) (parts : Slice program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let i := Slice.len parts
  let all ←
    program.Program.concat_loop0 { start := 0#usize, «end» := i } self parts
      (alloc.vec.Vec.new program.Wire)
  let s := alloc.vec.Vec.deref all
  program.Program.list self s

/-- [moulin_majority_full::program::{moulin_majority_full::program::Wires}::every]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.every
  (self : program.Wires) (step : Std.Usize) : Result program.Wires := do
  massert (self.listed = 0#u32)
  let i ← lift (UScalar.cast .U32 step)
  let i1 ← core.num.U32.div_ceil self.len i
  let i2 ← lift (UScalar.cast .U32 step)
  let i3 ← self.step * i2
  ok { self with len := i1, step := i3 }

/-- [moulin_majority_full::program::{moulin_majority_full::program::Wires}::slice]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.slice
  (self : program.Wires) (range : core.ops.range.Range Std.Usize) :
  Result program.Wires
  := do
  massert (range.start <= range.end)
  let i ← program.Wires.impl.len self
  massert (range.end <= i)
  let «at» ←
    if self.listed != 0#u32
    then do
         let i1 ← lift (UScalar.cast .U32 range.start)
         self.at + i1
    else
      do
      let i1 ← lift (UScalar.cast .U32 range.start)
      let i2 ← self.step * i1
      self.at + i2
  let i1 ← range.end - range.start
  let i2 ← lift (UScalar.cast .U32 i1)
  ok { self with «at», len := i2 }

/-- [moulin_majority_full::program::HALF]
    Source: 'moulin/majority-full/src/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.program.HALF : Result field.Fp := do
  let i ← field.P
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← i1 + 1#i64
  let i3 ← i2 / 2#i64
  field.Fp.from_i64 i3

/-- [moulin_majority_full::program::{moulin_majority_full::program::By}::kept]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.By.kept
  (scale : field.Fp) (kept : program.Kept) : Result program.By := do
  let i ← program.KEPT
  let i1 ← lift (i ||| kept)
  ok { scale, first := i1 }

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::roots]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.roots
  (self : program.Program) (a : program.Wires) : Result program.Kept := do
  let (self1, fits) ←
    if a.listed = 0#u32
    then
      if a.step = 1#u32
      then
        do
        let i ← a.at + a.len
        let i1 ← lift (UScalar.cast .Usize i)
        ok (self, decide (i1 <= self.signs))
      else ok (self, false)
    else ok (self, false)
  massert fits
  massert (self1.received > 0#usize)
  ok a.at

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::sum]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.sum_loop.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec (program.Wires × program.By))
  (v2 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v3 : alloc.vec.Vec program.Wire)
  (v4 : alloc.vec.Vec (Array Std.U32 2#usize)) (v5 : alloc.vec.Vec field.Fp)
  (v6 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v7 : alloc.vec.Vec field.Fp) (v8 : alloc.vec.Vec Std.U64)
  (terms : Slice program.Term) (iter : core.ops.range.Range Std.Usize)
  (v9 : alloc.vec.Vec program.Term) (waits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Term) × Bool) ((alloc.vec.Vec program.Term) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v9, waits))
  | some i7 =>
    let t ← Slice.index_usize terms i7
    let (wire1, _) := t
    let t1 ← Slice.index_usize terms i7
    let (_, factor) := t1
    let b ←
      core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp
        factor field.Fp.ZERO
    if b
    then
      let v10 ← alloc.vec.Vec.push v9 (wire1, factor)
      if waits
      then ok (cont (iter1, v10, true))
      else
        let waits1 ←
          program.Program.waits_at
            {
              points := s,
              follows := i,
              received := i1,
              signs := i2,
              dealt := a,
              taken := a1,
              wires := i3,
              nodes := v,
              terms := v10,
              inputs := v1,
              maps := v2,
              floor := i4,
              lists := v3,
              bounds := v4,
              kept := v5,
              claims := v6,
              count := i5,
              products := i6,
              values := v7,
              used := v8
            } wire1
        ok (cont (iter1, v10, waits1))
    else ok (cont (iter1, v9, waits))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::sum]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64)
  (terms : Slice program.Term) (waits : Bool) :
  Result ((alloc.vec.Vec program.Term) × Bool)
  := do
  loop
    (fun (iter1, v10, waits1) => program.Program.sum_loop.body s i i1 i2 a a1
      i3 v v2 v3 i4 v4 v5 v6 v7 i5 i6 v8 v9 terms iter1 v10 waits1)
    (iter, v1, waits)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::sum]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.sum
  (self : program.Program) (terms : Slice program.Term) :
  Result (program.Wire × program.Program)
  := do
  let first := alloc.vec.Vec.len self.terms
  let i := Slice.len terms
  let (v, waits) ←
    program.Program.sum_loop { start := 0#usize, «end» := i } self.points
      self.follows self.received self.signs self.dealt self.taken self.wires
      self.nodes self.terms self.inputs self.maps self.floor self.lists
      self.bounds self.kept self.claims self.count self.products self.values
      self.used terms false
  let i1 := alloc.vec.Vec.len v
  let count ← i1 - first
  let (w, self1) ←
    program.Program.node { self with terms := v } 1#usize program.TERMS first
      count waits
  ok (w.at, self1)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::tie]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.tie
  (self : program.Program) (x : program.Wires) :
  Result (program.Masked × program.Program)
  := do
  let i ← program.Wires.impl.len x
  let w ← program.Wires.dealt { start := 0#usize, «end» := 0#usize }
  let a := Array.repeat 2#usize w
  program.Program.masked self program.Dealt.Kept i a (some x)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::map]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.map
  (self : program.Program) (input : program.Wires) (map : program.Mapping) :
  Result (program.Wires × program.Program)
  := do
  let waits ← program.Program.waits self input
  let first := alloc.vec.Vec.len self.inputs
  let b ← program.By.ONE
  let v ← alloc.vec.Vec.push self.inputs (input, b)
  let v1 ← alloc.vec.Vec.push self.maps map
  let i ← program.Wires.impl.len input
  program.Program.node { self with inputs := v, maps := v1 } i program.MAP
    first 1#usize waits

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::receive]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.receive_loop.body
  (nodes : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        nodes i
    let self1 ← program.Program.evaluate self n
    ok (cont (iter1, self1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::receive]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.receive_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (nodes : alloc.vec.Vec program.Node) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.receive_loop.body nodes iter1 self1)
    (iter, self)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::receive]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.receive
  (self : program.Program) (sums : Slice field.Fp) :
  Result program.Program
  := do
  let v ←
    alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone self.values
      sums
  let i := alloc.vec.Vec.len v
  massert (i = self.count)
  let i1 := alloc.vec.Vec.len self.claims
  let (nodes, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault program.Node)
      self.nodes
  let i2 := alloc.vec.Vec.len nodes
  let self1 ←
    program.Program.receive_loop { start := 0#usize, «end» := i2 }
      {
        self
          with
          received := i1, nodes := v1, floor := core.num.Usize.MAX, values := v
      } nodes
  ok
    {
      self1
        with
        terms := (alloc.vec.Vec.new program.Term),
        inputs := (alloc.vec.Vec.new (program.Wires × program.By)),
        maps := (alloc.vec.Vec.new program.Mapping)
    }

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::revealed]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.revealed
  (self : program.Program) (places : core.ops.range.Range Std.Usize) :
  Result (Slice field.Fp)
  := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp)
    self.values places

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::reveal]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.reveal
  (self : program.Program) (v : program.Wires) :
  Result ((core.ops.range.Range Std.Usize) × program.Program)
  := do
  let none1 ← program.Wires.dealt { start := 0#usize, «end» := 0#usize }
  program.Program.claim self
    { x := none1, y := none1, v, len := v.len, per := 0#u32, less := 0#u32 }

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::test_squares]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.test_squares_loop.body
  (roots : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (none1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none1)
  | some i =>
    if none1
    then ok (cont (iter1, true))
    else
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
          roots i
      let none2 ← field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ZERO
      ok (cont (iter1, none2))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::test_squares]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.test_squares_loop
  (iter : core.ops.range.Range Std.Usize) (roots : alloc.vec.Vec field.Fp)
  (none1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, none2) => program.Program.test_squares_loop.body roots iter1
      none2)
    (iter, none1)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::test_squares]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.test_squares
  (self : program.Program) :
  Result ((core.result.Result Unit End) × program.Program)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.kept
  massert b
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
      self.values { «end» := self.signs }
  let roots ← field.Fp.inverse_roots s
  let i := alloc.vec.Vec.len roots
  let none1 ←
    program.Program.test_squares_loop { start := 0#usize, «end» := i } roots
      false
  let r ← check Test.SquareOrBit (¬ none1)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if self.follows = 0#usize
    then ok (core.result.Result.Ok (), { self with kept := roots })
    else ok (core.result.Result.Ok (), self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, self)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::public]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.public
  (signs : Std.Usize) (dealt1 : Array Std.Usize 2#usize) (reveals : Std.Usize)
  :
  Result program.Program
  := do
  let s ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let a := Array.repeat 2#usize 0#usize
  let i ← Array.index_usize dealt1 0#usize
  let i1 ← Array.index_usize dealt1 1#usize
  let i2 ← i + i1
  let i3 ← i2 + 1#usize
  let v := alloc.vec.Vec.with_capacity field.Fp reveals
  let i4 ← Array.index_usize dealt1 0#usize
  let i5 ← Array.index_usize dealt1 1#usize
  let i6 ← i4 + i5
  let i7 ← core.num.Usize.div_ceil i6 64#usize
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i7
  let (a1, program1) ←
    program.Program.take
      {
        points := s,
        follows := 1#usize,
        received := 0#usize,
        signs,
        dealt := dealt1,
        taken := a,
        wires := i3,
        nodes := (alloc.vec.Vec.new program.Node),
        terms := (alloc.vec.Vec.new program.Term),
        inputs := (alloc.vec.Vec.new (program.Wires × program.By)),
        maps := (alloc.vec.Vec.new program.Mapping),
        floor := core.num.Usize.MAX,
        lists := (alloc.vec.Vec.new program.Wire),
        bounds := (alloc.vec.Vec.new (Array Std.U32 2#usize)),
        kept := (alloc.vec.Vec.new field.Fp),
        claims := (alloc.vec.Vec.new program.Claims),
        count := 0#usize,
        products := 0#usize,
        values := v,
        used := v1
      } program.Dealt.Plain signs
  let w ← program.Wires.dealt { start := 0#usize, «end» := 0#usize }
  let i8 ← lift (UScalar.cast .U32 signs)
  let (_, program2) ←
    program.Program.claim program1
      { x := a1, y := a1, v := w, len := i8, per := 1#u32, less := 0#u32 }
  ok program2

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::new]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.new
  (points : secret.Secret (alloc.vec.Vec field.Fp)) (signs : Std.Usize)
  (dealt1 : Array Std.Usize 2#usize) (reveals : Std.Usize) :
  Result program.Program
  := do
  let program1 ← program.Program.public signs dealt1 reveals
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) points
  let left_val := alloc.vec.Vec.len v
  let i ← Array.index_usize dealt1 0#usize
  let i1 ← Array.index_usize dealt1 1#usize
  let right_val ← i + i1
  if left_val = right_val
  then
    let points1 ←
      secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes points
        field.Fp.ONE
    ok { program1 with points := points1, follows := 0#usize }
  else
    let _ ←
      core.fmt.Arguments.from_str (Rust.toStr
        "a dealer holds a share of each dealt value")
    fail panic

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::points_at]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.points_at_loop.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (wires : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (out : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let i1 ← program.Wires.wire wires s1 i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1
        i1
    let out1 ←
      secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes out f
    ok (cont (iter1, out1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::points_at]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.points_at_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (wires : program.Wires) (out : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.Program.points_at_loop.body s v wires iter1
      out1)
    (iter, out)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::points_at]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.points_at
  (self : program.Program) (wires : program.Wires) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i ← program.Wires.impl.len wires
  let v := alloc.vec.Vec.with_capacity field.Fp i
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  if self.follows = 0#usize
  then
    let i1 ← program.Wires.impl.len wires
    program.Program.points_at_loop { start := 0#usize, «end» := i1 }
      self.points self.lists wires out
  else ok out

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::given]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.given
  (self : program.Program) (count : Std.Usize) (points : Slice field.Fp) :
  Result (program.Wires × program.Program)
  := do
  let i ← self.wires + count
  let i1 ← lift (UScalar.cast .Usize program.NONE)
  massert (i < i1)
  let s ←
    if self.follows = 0#usize
    then
      do
      let i2 := Slice.len points
      massert (i2 = count)
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        self.points points
    else ok self.points
  let i2 ← lift (UScalar.cast .U32 self.wires)
  let w ← program.Wires.run i2 count
  ok (w, { self with points := s, wires := i })

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::keep]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.keep
  (self : program.Program) (numbers : Slice field.Fp) :
  Result (program.Kept × program.Program)
  := do
  let i := alloc.vec.Vec.len self.kept
  let first ← lift (UScalar.cast .U32 i)
  let v ←
    if self.follows = 0#usize
    then
      alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone self.kept
        numbers
    else ok self.kept
  let i1 := alloc.vec.Vec.len v
  let i2 ← program.KEPT
  let i3 ← lift (UScalar.cast .Usize i2)
  massert (i1 < i3)
  ok (first, { self with kept := v })

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::forms_waiting]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.forms_waiting_loop.body
  (v : alloc.vec.Vec program.Claims) (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some c =>
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Claims) v c
    let i ← lift (UScalar.cast .Usize c1.len)
    let c2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Claims) v c
    let i1 ← program.Wires.impl.len c2.x
    let forms1 ←
      alloc.vec.Vec.push forms (Array.make 2#usize [ i, i1 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, forms1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::forms_waiting]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.forms_waiting_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Claims)
  (forms : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, forms1) => program.Program.forms_waiting_loop.body v iter1
      forms1)
    (iter, forms)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::forms_waiting]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.forms_waiting
  (self : program.Program) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  let i := alloc.vec.Vec.len self.claims
  let i1 ← i - self.received
  let forms := alloc.vec.Vec.with_capacity (Array Std.Usize 2#usize) i1
  let i2 := alloc.vec.Vec.len self.claims
  program.Program.forms_waiting_loop { start := self.received, «end» := i2 }
    self.claims forms

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::reveal_products]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.reveal_products
  (self : program.Program) (a : Array program.Wires 2#usize)
  (v : Option program.Wires) (count : Std.Usize) :
  Result ((core.ops.range.Range Std.Usize) × program.Program)
  := do
  let x ← Array.index_usize a 0#usize
  let y ← Array.index_usize a 1#usize
  let per ←
    if count = 0#usize
    then ok 0#usize
    else do
         let i ← program.Wires.impl.len x
         i / count
  massert (x.len = y.len)
  let i ← program.Wires.impl.len x
  let i1 ← per * count
  massert (i = i1)
  let v1 ←
    match v with
    | none => program.Wires.dealt { start := 0#usize, «end» := 0#usize }
    | some v2 => ok v2
  let b ← program.Wires.is_empty v1
  if b
  then ok ()
  else do
       let i2 ← program.Wires.impl.len v1
       massert (i2 = count)
  let i2 ← lift (UScalar.cast .U32 count)
  let i3 ← lift (UScalar.cast .U32 per)
  program.Program.claim self
    { x, y, v := v1, len := i2, per := i3, less := 0#u32 }

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::plain]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.plain
  (self : program.Program) : Result (Slice field.Fp) := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points
  let i := alloc.vec.Vec.len v
  let i1 ← Array.index_usize self.dealt 0#usize
  let «end» ←
    if i < i1
    then ok 0#usize
    else Array.index_usize self.dealt 0#usize
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
    v1 { «end» }

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::closed]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.closed (self : program.Program) : Result Std.Usize := do
  let i ← program.Program.waiting self
  massert (i = 0#usize)
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize self.taken
      self.dealt
  massert b
  ok self.products

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]: loop body 1:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.weigh_loop0_loop0.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (left : secret.Secret (alloc.vec.Vec field.Fp)) (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × Std.Usize) ((secret.Secret (alloc.vec.Vec
    field.Fp)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, place))
  | some k =>
    let v10 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) left
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v10
        place
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Claims) v7 c
    let f1 ←
      program.Program.added
        {
          points := s,
          follows := i,
          received := i1,
          signs := i2,
          dealt := a,
          taken := a1,
          wires := i3,
          nodes := v,
          terms := v1,
          inputs := v2,
          maps := v3,
          floor := i4,
          lists := v4,
          bounds := v5,
          kept := v6,
          claims := v7,
          count := i5,
          products := i6,
          values := v8,
          used := v9
        } c1 k
    let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let (v11, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) left
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v11 place
    let place1 ← place + 1#usize
    let v12 := index_mut_back f2
    let left1 := deref_mut_back v12
    ok (cont (iter1, left1, place1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]: loop 1:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.weigh_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64)
  (left : secret.Secret (alloc.vec.Vec field.Fp)) (place : Std.Usize)
  (c : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec field.Fp)) × Std.Usize)
  := do
  loop
    (fun (iter1, left1, place1) => program.Program.weigh_loop0_loop0.body s i
      i1 i2 a a1 i3 v v1 v2 v3 i4 v4 v5 v6 v7 i5 i6 v8 v9 c iter1 left1 place1)
    (iter, left, place)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]: loop body 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.weigh_loop0.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (left : secret.Secret (alloc.vec.Vec field.Fp)) (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × Std.Usize) (secret.Secret (alloc.vec.Vec
    field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some c =>
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Claims) v7 c
    let i7 ← lift (UScalar.cast .Usize c1.len)
    let (left1, place1) ←
      program.Program.weigh_loop0_loop0 { start := 0#usize, «end» := i7 } s i
        i1 i2 a a1 i3 v v1 v2 v3 i4 v4 v5 v6 v7 i5 i6 v8 v9 left place c
    ok (cont (iter1, left1, place1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]: loop 0:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.weigh_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 2#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term)
  (v2 : alloc.vec.Vec (program.Wires × program.By))
  (v3 : alloc.vec.Vec program.Mapping) (i4 : Std.Usize)
  (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec (Array Std.U32 2#usize)) (v6 : alloc.vec.Vec field.Fp)
  (v7 : alloc.vec.Vec program.Claims) (i5 : Std.Usize) (i6 : Std.Usize)
  (v8 : alloc.vec.Vec field.Fp) (v9 : alloc.vec.Vec Std.U64)
  (left : secret.Secret (alloc.vec.Vec field.Fp)) (place : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, left1, place1) => program.Program.weigh_loop0.body s i i1 i2 a
      a1 i3 v v1 v2 v3 i4 v4 v5 v6 v7 i5 i6 v8 v9 iter1 left1 place1)
    (iter, left, place)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]: loop body 4:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.weigh_loop1_loop0_loop0.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (power : field.Ext field.Fp 8#usize 7#usize) (w : program.Wires)
  (w1 : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × Std.Usize) ((secret.Secret (alloc.vec.Vec
    (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec
    field.Fp)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, place))
  | some «at» =>
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let i ← program.Wires.wire w s1 «at»
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1 i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar power f
    let (v2, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v2 place
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let s2 := alloc.vec.Vec.deref v
    let i1 ← program.Wires.wire w1 s2 «at»
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v3
        i1
    let (v4, deref_mut_back1) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) y
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v4 place
    let place1 ← place + 1#usize
    let v5 := index_mut_back1 f1
    let y1 := deref_mut_back1 v5
    let v6 := index_mut_back e
    let x1 := deref_mut_back v6
    ok (cont (iter1, x1, y1, place1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]: loop 4:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.weigh_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (power : field.Ext field.Fp 8#usize 7#usize) (place : Std.Usize)
  (w : program.Wires) (w1 : program.Wires) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)) × Std.Usize)
  := do
  loop
    (fun (iter1, x1, y1, place1) =>
      program.Program.weigh_loop1_loop0_loop0.body s v power w w1 iter1 x1 y1
      place1)
    (iter, x, y, place)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]: loop body 3:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.weigh_loop1_loop0.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (matrix : Array (Array field.Fp 8#usize) 8#usize) (w : program.Wires)
  (w1 : program.Wires) (per : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (power : field.Ext field.Fp 8#usize 7#usize) (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize 7#usize) ×
    Std.Usize) ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
    7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp
    8#usize 7#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, power, place))
  | some k =>
    let i ← per * k
    let i1 ← k + 1#usize
    let i2 ← per * i1
    let (x1, y1, place1) ←
      program.Program.weigh_loop1_loop0_loop0 { start := i, «end» := i2 } s v x
        y power place w w1
    let power1 ←
      field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar power
        matrix
    ok (cont (iter1, x1, y1, power1, place1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]: loop 3:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.weigh_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (matrix : Array (Array field.Fp 8#usize) 8#usize)
  (power : field.Ext field.Fp 8#usize 7#usize) (place : Std.Usize)
  (w : program.Wires) (w1 : program.Wires) (per : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize
    7#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, x1, y1, power1, place1) =>
      program.Program.weigh_loop1_loop0.body s v matrix w w1 per iter1 x1 y1
      power1 place1)
    (iter, x, y, power, place)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]: loop body 2:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.program.Program.weigh_loop1.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (v1 : alloc.vec.Vec program.Claims)
  (matrix : Array (Array field.Fp 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (power : field.Ext field.Fp 8#usize 7#usize) (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize 7#usize) ×
    Std.Usize) ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
    7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some c =>
    let claims ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Claims) v1 c
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Claims) v1 c
    let per ← lift (UScalar.cast .Usize c1.per)
    let i ← lift (UScalar.cast .Usize claims.len)
    let (x1, y1, power1, place1) ←
      program.Program.weigh_loop1_loop0 { start := 0#usize, «end» := i } s v x
        y matrix power place claims.x claims.y per
    ok (cont (iter1, x1, y1, power1, place1))

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]: loop 2:
    Source: 'moulin/majority-full/src/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.program.Program.weigh_loop1
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Wire)
  (v1 : alloc.vec.Vec program.Claims)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (matrix : Array (Array field.Fp 8#usize) 8#usize)
  (power : field.Ext field.Fp 8#usize 7#usize) (place : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1, power1, place1) => program.Program.weigh_loop1.body s
      v v1 matrix iter1 x1 y1 power1 place1)
    (iter, x, y, power, place)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::weigh]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.weigh
  (self : program.Program) (r : field.Ext field.Fp 8#usize 7#usize)
  (length : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec
    (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let i ← program.Program.closed self
  massert (length >= i)
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp) self.values
  let left ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := alloc.vec.Vec.len self.claims
  let left1 ←
    program.Program.weigh_loop0 { start := 0#usize, «end» := i1 } self.points
      self.follows self.received self.signs self.dealt self.taken self.wires
      self.nodes self.terms self.inputs self.maps self.floor self.lists
      self.bounds (alloc.vec.Vec.new field.Fp) self.claims self.count
      self.products v1 self.used left 0#usize
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) left1
  let s := alloc.vec.Vec.deref v2
  let s1 ← lift (Array.to_slice (Std.Array.empty field.Fp))
  let e ←
    field.weigh field.Fp.Insts.Moulin_majority_fullFieldScalar
      (field.Ext.Insts.Moulin_majority_fullFieldElement 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar) r s s1
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ e ] : Array (field.Ext
      field.Fp 8#usize 7#usize) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let z ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) ret
  core.mem.drop left1
  let e1 ←
    field.Ext.zero 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar
  let v3 ←
    alloc.vec.from_elem (field.Ext.Insts.CoreCloneClone 8#usize 7#usize
      field.Fp.Insts.CoreCloneClone) e1 length
  let x ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) v3
  let v4 ←
    alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO length
  let y1 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
  let matrix ←
    field.Ext.matrix field.Fp.Insts.Moulin_majority_fullFieldScalar r
  let i2 := alloc.vec.Vec.len self.claims
  let (x1, y2) ←
    program.Program.weigh_loop1 { start := 0#usize, «end» := i2 } self.points
      self.lists self.claims x y1 matrix r 0#usize
  ok (x1, y2, z)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::added_at]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.added_at
  (self : program.Program) (form : Std.Usize) (i : Std.Usize) :
  Result field.Fp
  := do
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Claims)
      self.claims form
  program.Program.added self c i

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::product]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.product
  (self : program.Program) (form : Std.Usize) (i : Std.Usize) (p : Std.Usize) :
  Result (Array field.Fp 2#usize)
  := do
  let claims ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Claims)
      self.claims form
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Claims)
      self.claims form
  let i1 ← lift (UScalar.cast .Usize c.per)
  let i2 ← i1 * i
  let «at» ← i2 + p
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points
  let s := alloc.vec.Vec.deref self.lists
  let i3 ← program.Wires.wire claims.x s «at»
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i3
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.points
  let s1 := alloc.vec.Vec.deref self.lists
  let i4 ← program.Wires.wire claims.y s1 «at»
  let f1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1 i4
  ok (Array.make 2#usize [ f, f1 ])

/-- [moulin_majority_full::program::{moulin_majority_full::program::Program}::per]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Program.per
  (self : program.Program) (form : Std.Usize) : Result Std.Usize := do
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Claims)
      self.claims form
  ok (UScalar.cast .Usize c.per)

/-- [moulin_majority_full::program::{moulin_majority_full::program::Wires}::at_wire]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.at_wire (self : program.Wires) : Result program.Wire := do
  massert (self.listed = 0#u32)
  massert (self.len > 0#u32)
  ok self.at

/-- [moulin_majority_full::program::{impl core::convert::From<moulin_majority_full::program::Wire> for moulin_majority_full::program::Term}::from]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Term.Insts.CoreConvertFromWire.from
  (wire1 : program.Wire) : Result program.Term := do
  ok (wire1, field.Fp.ONE)

/-- Trait implementation: [moulin_majority_full::program::{impl core::convert::From<moulin_majority_full::program::Wire> for moulin_majority_full::program::Term}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Term.Insts.CoreConvertFromWire : core.convert.From program.Term
  program.Wire := {
  «from» := program.Term.Insts.CoreConvertFromWire.from
}

/-- [moulin_majority_full::program::{impl core::ops::arith::Neg<moulin_majority_full::program::Term> for moulin_majority_full::program::Wire}::neg]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wire.Insts.CoreOpsArithNegTerm.neg
  (self : program.Wire) : Result program.Term := do
  let f ← field.Fp.Insts.CoreOpsArithNegFp.neg field.Fp.ONE
  ok (self, f)

/-- [moulin_majority_full::program::{impl core::ops::arith::Mul<moulin_majority_full::field::Fp, moulin_majority_full::program::Term> for moulin_majority_full::program::Wire}::mul]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wire.Insts.CoreOpsArithMulFpTerm.mul
  (self : program.Wire) (factor : field.Fp) : Result program.Term := do
  ok (self, factor)

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::Copy for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wire.Insts.CoreMarkerCopy : core.marker.Copy program.Wire := {
  cloneInst := program.Wire.Insts.CoreCloneClone
}

/-- [moulin_majority_full::program::{impl core::default::Default for moulin_majority_full::program::Wire}::default]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wire.Insts.CoreDefaultDefault.default : Result program.Wire := do
  ok (core.default.DefaultU32.default)

/-- Trait implementation: [moulin_majority_full::program::{impl core::default::Default for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wire.Insts.CoreDefaultDefault : core.default.Default program.Wire
  := {
  default := program.Wire.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::StructuralPartialEq for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wire.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Wire := {
}

/-- [moulin_majority_full::program::{impl core::cmp::Eq for moulin_majority_full::program::Wire}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wire.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Wire) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::program::{impl core::cmp::Eq for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wire.Insts.CoreCmpEq : core.cmp.Eq program.Wire := {
  partialEqInst := program.Wire.Insts.CoreCmpPartialEqWire
  assert_fields_are_eq := program.Wire.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::cmp::Ord for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
impl_def program.Wire.Insts.CoreCmpOrd : core.cmp.Ord program.Wire := {
  eqInst := program.Wire.Insts.CoreCmpEq
  partialOrdInst := program.Wire.Insts.CoreCmpPartialOrdWire
  cmp := program.Wire.Insts.CoreCmpOrd.cmp
  max := core.cmp.Ord.max.trait_default program.Wire.Insts.CoreCmpOrd
  min := core.cmp.Ord.min.trait_default program.Wire.Insts.CoreCmpOrd
}

/-- Trait implementation: [moulin_majority_full::program::{impl zeroize::DefaultIsZeroes for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wire.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  program.Wire := {
  coremarkerCopyInst := program.Wire.Insts.CoreMarkerCopy
  coredefaultDefaultInst := program.Wire.Insts.CoreDefaultDefault
}

/-- [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Term}::clone]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Term.Insts.CoreCloneClone.clone
  (self : program.Term) : Result program.Term := do
  ok self

/-- Trait implementation: [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Term}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Term.Insts.CoreCloneClone : core.clone.Clone program.Term := {
  clone := program.Term.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::Copy for moulin_majority_full::program::Term}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Term.Insts.CoreMarkerCopy : core.marker.Copy program.Term := {
  cloneInst := program.Term.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::ops::arith::Mul<moulin_majority_full::field::Fp, moulin_majority_full::program::Term> for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wire.Insts.CoreOpsArithMulFpTerm : core.ops.arith.Mul program.Wire
  field.Fp program.Term := {
  mul := program.Wire.Insts.CoreOpsArithMulFpTerm.mul
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::ops::arith::Neg<moulin_majority_full::program::Term> for moulin_majority_full::program::Wire}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wire.Insts.CoreOpsArithNegTerm : core.ops.arith.Neg program.Wire
  program.Term := {
  neg := program.Wire.Insts.CoreOpsArithNegTerm.neg
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::Copy for moulin_majority_full::program::Wires}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wires.Insts.CoreMarkerCopy : core.marker.Copy program.Wires := {
  cloneInst := program.Wires.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::StructuralPartialEq for moulin_majority_full::program::Wires}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wires.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Wires := {
}

/-- [moulin_majority_full::program::{impl core::cmp::PartialEq<moulin_majority_full::program::Wires> for moulin_majority_full::program::Wires}::eq]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.Insts.CoreCmpPartialEqWires.eq
  (self : program.Wires) (other : program.Wires) : Result Bool := do
  if self.at = other.at
  then
    if self.len = other.len
    then
      if self.step = other.step
      then ok (self.listed = other.listed)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [moulin_majority_full::program::{impl core::cmp::PartialEq<moulin_majority_full::program::Wires> for moulin_majority_full::program::Wires}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
impl_def program.Wires.Insts.CoreCmpPartialEqWires : core.cmp.PartialEq
  program.Wires program.Wires := {
  eq := program.Wires.Insts.CoreCmpPartialEqWires.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Wires.Insts.CoreCmpPartialEqWires
}

/-- [moulin_majority_full::program::{impl core::cmp::Eq for moulin_majority_full::program::Wires}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Wires.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Wires) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::program::{impl core::cmp::Eq for moulin_majority_full::program::Wires}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wires.Insts.CoreCmpEq : core.cmp.Eq program.Wires := {
  partialEqInst := program.Wires.Insts.CoreCmpPartialEqWires
  assert_fields_are_eq := program.Wires.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::By}::clone]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.By.Insts.CoreCloneClone.clone
  (self : program.By) : Result program.By := do
  ok self

/-- Trait implementation: [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::By}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.By.Insts.CoreCloneClone : core.clone.Clone program.By := {
  clone := program.By.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::Copy for moulin_majority_full::program::By}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.By.Insts.CoreMarkerCopy : core.marker.Copy program.By := {
  cloneInst := program.By.Insts.CoreCloneClone
}

/-- [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Kept}::clone]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Kept.Insts.CoreCloneClone.clone
  (self : program.Kept) : Result program.Kept := do
  ok self

/-- Trait implementation: [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Kept}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Kept.Insts.CoreCloneClone : core.clone.Clone program.Kept := {
  clone := program.Kept.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::Copy for moulin_majority_full::program::Kept}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Kept.Insts.CoreMarkerCopy : core.marker.Copy program.Kept := {
  cloneInst := program.Kept.Insts.CoreCloneClone
}

/-- [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Mapping}::clone]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Mapping.Insts.CoreCloneClone.clone
  (self : program.Mapping) : Result program.Mapping := do
  ok self

/-- Trait implementation: [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Mapping}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Mapping.Insts.CoreCloneClone : core.clone.Clone program.Mapping
  := {
  clone := program.Mapping.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::Copy for moulin_majority_full::program::Mapping}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Mapping.Insts.CoreMarkerCopy : core.marker.Copy program.Mapping
  := {
  cloneInst := program.Mapping.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::StructuralPartialEq for moulin_majority_full::program::Mapping}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Mapping.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Mapping := {
}

/-- [moulin_majority_full::program::{impl core::cmp::PartialEq<moulin_majority_full::program::Mapping> for moulin_majority_full::program::Mapping}::eq]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Mapping.Insts.CoreCmpPartialEqMapping.eq
  (self : program.Mapping) (other : program.Mapping) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [moulin_majority_full::program::{impl core::cmp::PartialEq<moulin_majority_full::program::Mapping> for moulin_majority_full::program::Mapping}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
impl_def program.Mapping.Insts.CoreCmpPartialEqMapping : core.cmp.PartialEq
  program.Mapping program.Mapping := {
  eq := program.Mapping.Insts.CoreCmpPartialEqMapping.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Mapping.Insts.CoreCmpPartialEqMapping
}

/-- [moulin_majority_full::program::{impl core::cmp::Eq for moulin_majority_full::program::Mapping}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Mapping.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Mapping) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::program::{impl core::cmp::Eq for moulin_majority_full::program::Mapping}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Mapping.Insts.CoreCmpEq : core.cmp.Eq program.Mapping := {
  partialEqInst := program.Mapping.Insts.CoreCmpPartialEqMapping
  assert_fields_are_eq := program.Mapping.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Node}::clone]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Node.Insts.CoreCloneClone.clone
  (self : program.Node) : Result program.Node := do
  ok self

/-- Trait implementation: [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Node}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Node.Insts.CoreCloneClone : core.clone.Clone program.Node := {
  clone := program.Node.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::Copy for moulin_majority_full::program::Node}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Node.Insts.CoreMarkerCopy : core.marker.Copy program.Node := {
  cloneInst := program.Node.Insts.CoreCloneClone
}

/-- [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Claims}::clone]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Claims.Insts.CoreCloneClone.clone
  (self : program.Claims) : Result program.Claims := do
  ok self

/-- Trait implementation: [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Claims}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Claims.Insts.CoreCloneClone : core.clone.Clone program.Claims := {
  clone := program.Claims.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::Copy for moulin_majority_full::program::Claims}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Claims.Insts.CoreMarkerCopy : core.marker.Copy program.Claims := {
  cloneInst := program.Claims.Insts.CoreCloneClone
}

/-- [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Dealt}::clone]:
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Dealt.Insts.CoreCloneClone.clone
  (self : program.Dealt) : Result program.Dealt := do
  ok self

/-- Trait implementation: [moulin_majority_full::program::{impl core::clone::Clone for moulin_majority_full::program::Dealt}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Dealt.Insts.CoreCloneClone : core.clone.Clone program.Dealt := {
  clone := program.Dealt.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::program::{impl core::marker::Copy for moulin_majority_full::program::Dealt}]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Dealt.Insts.CoreMarkerCopy : core.marker.Copy program.Dealt := {
  cloneInst := program.Dealt.Insts.CoreCloneClone
}

end moulin_majority_full
