-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.AllocSrcVecMod
import Rust.MoulinMPC.Funs.Crs
import Rust.MoulinMPC.Funs.EngineParams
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

/-- [moulin_mpc::engine::relations::{impl core::default::Default for moulin_mpc::engine::relations::Values}::default]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.Values.Insts.CoreDefaultDefault.default
  : Result engine.relations.Values := do
  let s ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  let s1 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (moulin_core.secret.Secret
      (alloc.vec.Vec Std.I64))
  let s2 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  let s3 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  let s4 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  ok
    {
      sk := s,
      uk := s1,
      rk := v,
      ck := s2,
      cn := s3,
      lk := s4,
      bits := (core.default.DefaultU32.default)
    }

/-- [moulin_mpc::engine::relations::add_signed]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.add_signed_loop.body
  (x : Slice Std.I64) (mask : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize sum i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (i2 ^^^ mask)
    let i4 ← lift (core.num.I64.wrapping_sub i3 mask)
    let i5 ← lift (core.num.I64.wrapping_add i1 i4)
    let s ← Slice.update sum i i5
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::relations::add_signed]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.add_signed_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.I64)
  (x : Slice Std.I64) (mask : Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sum1) => engine.relations.add_signed_loop.body x mask iter1
      sum1)
    (iter, sum)

/-- [moulin_mpc::engine::relations::add_signed]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.add_signed
  (sum : Slice Std.I64) (x : Slice Std.I64) (mask : Std.I64) :
  Result (Slice Std.I64)
  := do
  let i := Slice.len x
  engine.relations.add_signed_loop { start := 0#usize, «end» := i } sum x mask

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::times]: loop body 1:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.Challenge.times_loop0_loop0.body
  (degree : Std.Usize) («from» : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (self : engine.relations.Challenge)
  («to» : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.relations.Challenge × (Slice Std.I64)) (engine.relations.Challenge ×
    (Slice Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «to»))
  | some k =>
    let i ← degree / ring.BASE
    let shift ← k * i
    let i1 ← Array.index_usize self k
    if i1 != 0#i64
    then
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.I64) «to»
          { start := shift }
      let i2 ← degree - shift
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.I64) «from»
          { «end» := i2 }
      let i3 ← Array.index_usize self k
      let i4 ← i3 >>> 1#i32
      let s2 ← engine.relations.add_signed s s1 i4
      let to1 := index_mut_back s2
      let (s3, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.I64) to1
          { «end» := shift }
      let i5 ← degree - shift
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.I64) «from»
          { start := i5 }
      let i6 ← Array.index_usize self k
      let i7 ← i6 >>> 1#i32
      let i8 ← lift (~~~ i7)
      let s5 ← engine.relations.add_signed s3 s4 i8
      let to2 := index_mut_back1 s5
      ok (cont (iter1, self, to2))
    else ok (cont (iter1, self, «to»))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::times]: loop 1:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.Challenge.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.relations.Challenge)
  (degree : Std.Usize) («from» : Slice Std.I64) («to» : Slice Std.I64) :
  Result (engine.relations.Challenge × (Slice Std.I64))
  := do
  loop
    (fun (iter1, self1, to1) =>
      engine.relations.Challenge.times_loop0_loop0.body degree «from» iter1
      self1 to1)
    (iter, self, «to»)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::times]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.Challenge.times_loop0.body
  (x : Slice Std.I64) (degree : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : engine.relations.Challenge)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.relations.Challenge × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.I64))) (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let i ← degree * e
    let i1 ← e + 1#usize
    let i2 ← degree * i1
    let «from» ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) x { start := i, «end» := i2 }
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) out
    let i3 ← degree * e
    let i4 ← e + 1#usize
    let i5 ← degree * i4
    let («to», index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) v { start := i3, «end» := i5 }
    let (self1, to1) ←
      engine.relations.Challenge.times_loop0_loop0
        { start := 0#usize, «end» := ring.BASE } self degree «from» «to»
    let v1 := index_mut_back to1
    let out1 := deref_mut_back v1
    ok (cont (iter1, self1, out1))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::times]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.Challenge.times_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.relations.Challenge)
  (x : Slice Std.I64) (degree : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, self1, out1) => engine.relations.Challenge.times_loop0.body x
      degree iter1 self1 out1)
    (iter, self, out)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::times]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.Challenge.times
  (self : engine.relations.Challenge) (x : Slice Std.I64) (degree : Std.Usize)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i := Slice.len x
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len x
  let i2 ← i1 / degree
  engine.relations.Challenge.times_loop0 { start := 0#usize, «end» := i2 } self
    x degree out

/-- [moulin_mpc::engine::relations::split]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.split_loop.body
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (gap : ring.int192.I192) (bound : ring.int192.I192) (rest : ring.int192.I192)
  (shift : Std.U32) (factor : Std.U128) (offset : ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64)
  (outside : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × Std.U64) ((alloc.vec.Vec Std.I64) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, outside))
  | some i1 =>
    let value ←
      ring.residues.Residues.centred { modulus := m, len := i, rows := s } i1
    let i2 ← ring.int192.I192.add value offset
    let i3 ← ring.int192.I192.shr i2 shift
    let i4 ← ring.int192.I192.low_i128 i3
    let i5 ← lift (IScalar.hcast .U128 i4)
    let i6 ← i5 / factor
    let i7 ← lift (UScalar.hcast .I64 i6)
    let i8 ← 1#i64 <<< 62#i32
    let quotient ← i7 - i8
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        out i1
    let i9 ← ring.int192.I192.from_i64 quotient
    let i10 ← ring.int192.I192.above i9 bound
    let i11 ← ring.int192.I192.mul_i64 gap quotient
    let i12 ← ring.int192.I192.sub value i11
    let i13 ← ring.int192.I192.above i12 rest
    let i14 ← lift (i10 ||| i13)
    let outside1 ← lift (outside ||| i14)
    let out1 := index_mut_back quotient
    ok (cont (iter1, out1, outside1))

/-- [moulin_mpc::engine::relations::split]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.split_loop
  (iter : core.ops.range.Range Std.Usize) (m : ring.prime.Modulus)
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (gap : ring.int192.I192) (bound : ring.int192.I192) (rest : ring.int192.I192)
  (shift : Std.U32) (out : alloc.vec.Vec Std.I64) (outside : Std.U64)
  (factor : Std.U128) (offset : ring.int192.I192) :
  Result ((alloc.vec.Vec Std.I64) × Std.U64)
  := do
  loop
    (fun (iter1, out1, outside1) => engine.relations.split_loop.body m i s gap
      bound rest shift factor offset iter1 out1 outside1)
    (iter, out, outside)

/-- [moulin_mpc::engine::relations::split]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.split
  (x : ring.residues.Residues) (gap : ring.int192.I192)
  (bound : ring.int192.I192) (rest : ring.int192.I192) :
  Result ((alloc.vec.Vec Std.I64) × Bool)
  := do
  let i ← ring.int192.I192.bits gap
  let shift ← i - 5#u32
  let out ← alloc.vec.from_elem core.clone.CloneI64 0#i64 x.len
  let i1 ← ring.int192.I192.shr gap shift
  let i2 ← Array.index_usize i1 0#usize
  let factor ← lift (UScalar.cast .U128 i2)
  let i3 ← ring.int192.I192.shl gap 62#u32
  let i4 ← ring.int192.I192.shr gap 1#u32
  let offset ← ring.int192.I192.add i3 i4
  let (out1, outside) ←
    engine.relations.split_loop { start := 0#usize, «end» := x.len } 
      x.modulus x.len x.rows gap bound rest shift out 0#u64 factor offset
  ok (out1, decide (outside = 0#u64))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::times_residues]: loop body 1:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.Challenge.times_residues_loop0_loop0.body
  (g : Std.Usize) (product : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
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
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) product
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← ring.prime.Prime.of p i1
    let s ← Slice.update row i i2
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::times_residues]: loop 1:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.Challenge.times_residues_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize)
  (product : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (row : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, row1) =>
      engine.relations.Challenge.times_residues_loop0_loop0.body g product
      iter1 row1)
    (iter, row)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::times_residues]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.Challenge.times_residues_loop0.body
  (self : engine.relations.Challenge) (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (degree : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let s1 ←
      ring.residues.Residues.centred_row { modulus := m, len := i, rows := s }
        g 0#usize i
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v
    let product ← engine.relations.Challenge.times self s2 degree
    let (row, row_mut_back) ← ring.residues.Residues.row_mut out g
    let i1 := Slice.len row
    let row1 ←
      engine.relations.Challenge.times_residues_loop0_loop0
        { start := 0#usize, «end» := i1 } g product row
    let out1 := row_mut_back row1
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::times_residues]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.Challenge.times_residues_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.relations.Challenge)
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (degree : Std.Usize)
  (out : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1) => engine.relations.Challenge.times_residues_loop0.body
      self m i s degree iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::times_residues]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.Challenge.times_residues
  (self : engine.relations.Challenge) (x : ring.residues.Residues)
  (degree : Std.Usize) :
  Result ring.residues.Residues
  := do
  let out ← ring.residues.Residues.zero x.modulus x.len
  let i ← ring.prime.Modulus.first x.modulus
  let i1 ← ring.prime.Modulus.end x.modulus
  engine.relations.Challenge.times_residues_loop0 { start := i, «end» := i1 }
    self x.modulus x.len x.rows degree out

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::times]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.Fields.times_loop.body
  (v : alloc.vec.Vec ring.residues.Residues) (ch : engine.relations.Challenge)
  (iter : core.ops.range.Range Std.Usize)
  (ua : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.residues.Residues)) (alloc.vec.Vec ring.residues.Residues))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ua)
  | some j =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) v j
    let r1 ← engine.relations.Challenge.times_residues ch r ring.ESCROW
    let ua1 ← alloc.vec.Vec.push ua r1
    ok (cont (iter1, ua1))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::times]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.Fields.times_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues) (ch : engine.relations.Challenge)
  (ua : alloc.vec.Vec ring.residues.Residues) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  loop
    (fun (iter1, ua1) => engine.relations.Fields.times_loop.body v ch iter1
      ua1)
    (iter, ua)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::times]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.Fields.times
  (self : engine.relations.Fields) (ch : engine.relations.Challenge) :
  Result engine.relations.Fields
  := do
  let i := alloc.vec.Vec.len self.ua
  let ua ←
    engine.relations.Fields.times_loop { start := 0#usize, «end» := i } 
      self.ua ch (alloc.vec.Vec.new ring.residues.Residues)
  let r ← engine.relations.Challenge.times_residues ch self.ka ring.N
  let r1 ← engine.relations.Challenge.times_residues ch self.kb ring.N
  let r2 ← engine.relations.Challenge.times_residues ch self.ub ring.ESCROW
  let r3 ← engine.relations.Challenge.times_residues ch self.ca ring.N
  let r4 ← engine.relations.Challenge.times_residues ch self.cb ring.BASE
  let r5 ← engine.relations.Challenge.times_residues ch self.cm ring.BASE
  ok { ua, ka := r, kb := r1, ub := r2, ca := r3, cb := r4, cm := r5 }

/-- [moulin_mpc::engine::relations::gapped]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.gapped
  (modulus : ring.prime.Modulus) (gap : ring.int192.I192)
  (values : Slice Std.I64) :
  Result ring.residues.Residues
  := do
  let out ← ring.residues.Residues.of modulus values
  ring.residues.Residues.scale out gap

/-- [moulin_mpc::engine::relations::packed]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.packed (i : Std.Usize) : Result Std.Usize := do
  let i1 ← i / ring.N
  let i2 ← i1 * ring.N
  let i3 ← i % ring.ESCROW
  let i4 ← ring.N / ring.ESCROW
  let i5 ← i3 * i4
  let i6 ← i2 + i5
  let i7 ← i % ring.N
  let i8 ← i7 / ring.ESCROW
  i6 + i8

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::sub_gap_terms]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.Fields.sub_gap_terms_loop.body
  (x : engine.relations.Values) (iter : core.ops.range.Range Std.Usize)
  (pack : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (engine.relations.Values × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.I64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, pack))
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) x.sk
    let i1 ← engine.relations.packed i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) pack
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v1 i
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) x.uk
    let i3 ← engine.relations.packed i
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v2 i3
    let v3 := index_mut_back i2
    let pack1 := deref_mut_back v3
    let (v4, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) pack1
    let i5 ← ring.N + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v4 i5
    let v5 := index_mut_back1 i4
    let pack2 := deref_mut_back1 v5
    ok (cont (iter1, pack2))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::sub_gap_terms]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.Fields.sub_gap_terms_loop
  (iter : core.ops.range.Range Std.Usize) (x : engine.relations.Values)
  (pack : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (engine.relations.Values × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.I64)))
  := do
  loop
    (fun (iter1, pack1) => engine.relations.Fields.sub_gap_terms_loop.body x
      iter1 pack1)
    (iter, pack)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::sub_gap_terms]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.Fields.sub_gap_terms
  (self : engine.relations.Fields) (crs1 : crs.Crs)
  (x : engine.relations.Values) :
  Result engine.relations.Fields
  := do
  let i ← 2#usize * ring.N
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let pack ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  let (x1, pack1) ←
    engine.relations.Fields.sub_gap_terms_loop
      { start := 0#usize, «end» := ring.N } x pack
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x1.sk
  let s := alloc.vec.Vec.deref v1
  let f ← ring.residues.Factor.new ring.N s x1.bits
  let r ← ring.residues.Residues.times crs1.ka f
  let r1 ← ring.residues.Residues.sub self.ka r
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x1.sk
  let s1 := alloc.vec.Vec.deref v2
  let i1 ← engine.params.UPSILON
  let r2 ← engine.relations.gapped ring.prime.Modulus.Q2 i1 s1
  let r3 ← ring.residues.Residues.sub self.kb r2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x1.uk
  let s2 := alloc.vec.Vec.deref v3
  let f1 ← ring.residues.Factor.new ring.N s2 x1.bits
  let r4 ← ring.residues.Residues.times crs1.ka f1
  let r5 ← ring.residues.Residues.add r3 r4
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) pack1
  let s3 := alloc.vec.Vec.deref v4
  let i2 ← engine.params.THETA
  let r6 ← engine.relations.gapped ring.prime.Modulus.Q3 i2 s3
  let r7 ← ring.residues.Residues.sub self.ub r6
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x1.cn
  let s4 := alloc.vec.Vec.deref v5
  let i3 ← engine.params.THETA
  let r8 ← engine.relations.gapped ring.prime.Modulus.Q3 i3 s4
  let r9 ← ring.residues.Residues.sub self.cb r8
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x1.cn
  let s5 := alloc.vec.Vec.deref v6
  let r10 ← ring.residues.Residues.of ring.prime.Modulus.Q1 s5
  let r11 ← ring.residues.Residues.sub self.cm r10
  ok { self with ka := r1, kb := r5, ub := r7, cb := r9, cm := r11 }

/-- [moulin_mpc::engine::relations::low]: loop body 1:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.low_loop0_loop0.body
  («from» : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← i % ring.BASE
    let i2 ← ring.N / ring.BASE
    let i3 ← i1 * i2
    let i4 ← i / ring.BASE
    let i5 ← i3 + i4
    let i6 ← Slice.index_usize «from» i5
    let s ← Slice.update «to» i i6
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::relations::low]: loop 1:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.low_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («from» : Slice Std.U64)
  («to» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => engine.relations.low_loop0_loop0.body «from» iter1
      to1)
    (iter, «to»)

/-- [moulin_mpc::engine::relations::low]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.low_loop0.body
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let «from» ←
      ring.residues.Residues.row { modulus := m, len := i, rows := s } g
    let («to», row_mut_back) ← ring.residues.Residues.row_mut out g
    let i1 ← engine.params.LOW
    let i2 ← i1 * ring.BASE
    let to1 ←
      engine.relations.low_loop0_loop0 { start := 0#usize, «end» := i2 } «from»
        «to»
    let out1 := row_mut_back to1
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::relations::low]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.low_loop0
  (iter : core.ops.range.Range Std.Usize) (m : ring.prime.Modulus)
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (out : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1) => engine.relations.low_loop0.body m i s iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::relations::low]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.low
  (x : ring.residues.Residues) : Result ring.residues.Residues := do
  let i ← engine.params.LOW
  let i1 ← i * ring.BASE
  let out ← ring.residues.Residues.zero x.modulus i1
  let i2 ← ring.prime.Modulus.first x.modulus
  let i3 ← ring.prime.Modulus.end x.modulus
  engine.relations.low_loop0 { start := i2, «end» := i3 } x.modulus x.len
    x.rows out

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::sub_open_terms]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.Fields.sub_open_terms_loop.body
  (setting : engine.Setting) (crs1 : crs.Crs)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  (i : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : engine.relations.Fields) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.relations.Fields) (engine.relations.Fields × crs.Crs))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, crs1))
  | some j =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))) v j
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let b ← alloc.vec.Vec.is_empty Global v1
    if b
    then ok (cont (iter1, self))
    else
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))) v j
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) s1
      let s2 := alloc.vec.Vec.deref v2
      let rk ← ring.residues.Factor.new ring.ESCROW s2 i
      let (r, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          ring.residues.Residues) self.ua j
      let r1 ← ring.residues.Residues.times crs1.ae rk
      let r2 ← ring.residues.Residues.sub r r1
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          setting.parties j
      let r3 ← crs.Crs.escrow crs1 setting.seed i1
      let r4 ← ring.residues.Residues.times r3 rk
      let r5 ← ring.residues.Residues.sub self.ub r4
      let v3 := index_mut_back r2
      ok (cont (iter1, { self with ua := v3, ub := r5 }))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::sub_open_terms]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.Fields.sub_open_terms_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.relations.Fields)
  (setting : engine.Setting) (crs1 : crs.Crs)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  (i : Std.U32) :
  Result (engine.relations.Fields × crs.Crs)
  := do
  loop
    (fun (iter1, self1) => engine.relations.Fields.sub_open_terms_loop.body
      setting crs1 v i iter1 self1)
    (iter, self)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::sub_open_terms]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.Fields.sub_open_terms
  (self : engine.relations.Fields) (setting : engine.Setting) (crs1 : crs.Crs)
  (x : engine.relations.Values) :
  Result engine.relations.Fields
  := do
  let i := alloc.vec.Vec.len x.rk
  let (self1, crs2) ←
    engine.relations.Fields.sub_open_terms_loop
      { start := 0#usize, «end» := i } self setting crs1 x.rk x.bits
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x.ck
  let s := alloc.vec.Vec.deref v
  let ck ← ring.residues.Factor.new ring.N s x.bits
  let r ← ring.residues.Residues.times crs2.ca ck
  let r1 ← ring.residues.Residues.sub self1.ca r
  let r2 ← ring.residues.Residues.times crs2.cb ck
  let r3 ← engine.relations.low r2
  let r4 ← ring.residues.Residues.sub self1.cb r3
  let r5 ← ring.residues.Residues.times crs2.cm ck
  let r6 ← engine.relations.low r5
  let r7 ← ring.residues.Residues.sub self1.cm r6
  ok { self1 with ca := r1, cb := r4, cm := r7 }

/-- [moulin_mpc::engine::relations::key_terms]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.key_terms
  (ka : ring.residues.Residues) (kb : ring.residues.Residues)
  (x : engine.relations.Values) :
  Result ring.residues.Residues
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x.sk
  let s := alloc.vec.Vec.deref v
  let f ← ring.residues.Factor.new ring.N s x.bits
  let terms ← ring.residues.Residues.times kb f
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x.uk
  let s1 := alloc.vec.Vec.deref v1
  let f1 ← ring.residues.Factor.new ring.N s1 x.bits
  let r ← ring.residues.Residues.times ka f1
  ring.residues.Residues.add terms r

/-- [moulin_mpc::engine::relations::unpack]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.unpack_loop.body
  (pack : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (sk : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (uk : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sk, uk))
  | some i =>
    let i1 ← Slice.index_usize pack i
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) sk
    let i2 ← engine.relations.packed i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        i2
    let i3 ← ring.N + i
    let i4 ← Slice.index_usize pack i3
    let (v1, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) uk
    let i5 ← engine.relations.packed i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v1 i5
    let v2 := index_mut_back1 i4
    let uk1 := deref_mut_back1 v2
    let v3 := index_mut_back i1
    let sk1 := deref_mut_back v3
    ok (cont (iter1, sk1, uk1))

/-- [moulin_mpc::engine::relations::unpack]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.unpack_loop
  (iter : core.ops.range.Range Std.Usize) (pack : Slice Std.I64)
  (sk : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (uk : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  loop
    (fun (iter1, sk1, uk1) => engine.relations.unpack_loop.body pack iter1 sk1
      uk1)
    (iter, sk, uk)

/-- [moulin_mpc::engine::relations::unpack]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.unpack
  (pack : Slice Std.I64) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 ring.N
  let sk ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 ring.N
  let uk ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v1
  engine.relations.unpack_loop { start := 0#usize, «end» := ring.N } pack sk uk

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::new]: loop body 1:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.Challenge.new_loop0_loop0.body
  (i : Std.Usize) (stream : moulin_core.hash.Stream) (k : Std.Usize)
  (room : Std.Usize) :
  Result (ControlFlow (moulin_core.hash.Stream × Std.Usize × Std.Usize)
    (moulin_core.hash.Stream × Std.Usize))
  := do
  if k > i
  then
    if room > 0#usize
    then
      let (a, stream1) ← moulin_core.hash.Stream.bytes 1#usize stream
      let i1 ← Array.index_usize a 0#usize
      let i2 ← lift (UScalar.cast .Usize i1)
      let k1 ← i2 % ring.BASE
      let room1 ← room - 1#usize
      ok (cont (stream1, k1, room1))
    else ok (done (stream, k))
  else ok (done (stream, k))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::new]: loop 1:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.Challenge.new_loop0_loop0
  (stream : moulin_core.hash.Stream) (i : Std.Usize) (k : Std.Usize)
  (room : Std.Usize) :
  Result (moulin_core.hash.Stream × Std.Usize)
  := do
  loop
    (fun (stream1, k1, room1) =>
      engine.relations.Challenge.new_loop0_loop0.body i stream1 k1 room1)
    (stream, k, room)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::new]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.Challenge.new_loop0.body
  (signs : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (stream : moulin_core.hash.Stream) (ch : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × (Array Std.I64 128#usize)) (Array Std.I64
    128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ch)
  | some i =>
    let (stream1, k) ←
      engine.relations.Challenge.new_loop0_loop0 stream i ring.BASE
        ring.prime.TRIES
    let k1 ← if k > i
             then ok i
             else ok k
    let i1 ← Array.index_usize ch k1
    let ch1 ← Array.update ch i i1
    let i2 ← i - 96#usize
    let i3 ← signs >>> i2
    let i4 ← lift (i3 &&& 1#u32)
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← 2#i64 * i5
    let i7 ← 1#i64 - i6
    let a ← Array.update ch1 k1 i7
    ok (cont (iter1, stream1, a))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::new]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.Challenge.new_loop0
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (ch : Array Std.I64 128#usize) (signs : Std.U32) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, stream1, ch1) => engine.relations.Challenge.new_loop0.body
      signs iter1 stream1 ch1)
    (iter, stream, ch)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Challenge}::new]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.Challenge.new
  (toss1 : toss.Coin) : Result engine.relations.Challenge := do
  let stream ← toss.Coin.stream toss1 0#usize 0#usize
  let ch := Array.repeat 128#usize 0#i64
  let (a, stream1) ← moulin_core.hash.Stream.bytes 4#usize stream
  let signs ← lift (core.num.U32.from_le_bytes a)
  let ch1 ←
    engine.relations.Challenge.new_loop0
      { start := 96#usize, «end» := ring.BASE } stream1 ch signs
  ok ch1

/-- [moulin_mpc::engine::relations::uncut]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.uncut_loop.body
  (sums : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) sums
        i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        values i
    let i2 ← lift (UScalar.hcast .I128 i1)
    let values1 := index_mut_back i2
    ok (cont (iter1, values1))

/-- [moulin_mpc::engine::relations::uncut]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.uncut_loop
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U128)
  (values : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, values1) => engine.relations.uncut_loop.body sums iter1
      values1)
    (iter, values)

/-- [moulin_mpc::engine::relations::uncut]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.uncut
  (k : Std.U32) (summed : moulin_core.pack.Vector) (bytes : Slice Std.U8) :
  Result ring.residues.Residues
  := do
  let sums ← wire.read_long summed bytes
  let values ← alloc.vec.from_elem core.clone.CloneI128 0#i128 ring.N
  let values1 ←
    engine.relations.uncut_loop { start := 0#usize, «end» := ring.N } sums
      values
  let s := alloc.vec.Vec.deref values1
  let x ← ring.residues.Residues.of_wide ring.prime.Modulus.Q2 s
  let i ← ring.int192.I192.pow2 k
  ring.residues.Residues.scale x i

/-- [moulin_mpc::engine::relations::cut_form]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.cut_form
  (k : Std.U32) : Result moulin_core.pack.Vector := do
  let i ← 118#u32 - k
  moulin_core.pack.Vector.integers ring.N i

/-- [moulin_mpc::engine::relations::cut]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.cut_loop.body
  (x : ring.residues.Residues) (k : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← ring.residues.Residues.lift x i
    let i2 ← ring.int192.I192.rounded i1 k
    let i3 ← ring.int192.I192.low_i128 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        values i
    let i4 ← lift (IScalar.hcast .U128 i3)
    let values1 := index_mut_back i4
    ok (cont (iter1, values1))

/-- [moulin_mpc::engine::relations::cut]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.cut_loop
  (iter : core.ops.range.Range Std.Usize) (x : ring.residues.Residues)
  (k : Std.U32) (values : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, values1) => engine.relations.cut_loop.body x k iter1 values1)
    (iter, values)

/-- [moulin_mpc::engine::relations::cut]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.cut
  (x : ring.residues.Residues) (k : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let values ← alloc.vec.from_elem core.clone.CloneU128 0#u128 ring.N
  let values1 ←
    engine.relations.cut_loop { start := 0#usize, «end» := ring.N } x k values
  let s := alloc.vec.Vec.deref values1
  ct.open_slice core.marker.CopyU128 s
  let v ← engine.relations.cut_form k
  let s1 := alloc.vec.Vec.deref values1
  wire.write_long v (alloc.vec.Vec.new Std.U8) s1

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::zero]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.Fields.zero_loop.body
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  (iter : core.ops.range.Range Std.Usize)
  (ua : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.residues.Residues)) (alloc.vec.Vec ring.residues.Residues))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ua)
  | some j =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))) v j
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let i := alloc.vec.Vec.len v1
    let r ← ring.residues.Residues.zero ring.prime.Modulus.Q3 i
    let ua1 ← alloc.vec.Vec.push ua r
    ok (cont (iter1, ua1))

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::zero]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.Fields.zero_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  (ua : alloc.vec.Vec ring.residues.Residues) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  loop
    (fun (iter1, ua1) => engine.relations.Fields.zero_loop.body v iter1 ua1)
    (iter, ua)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::zero]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.Fields.zero
  (x : engine.relations.Values) : Result engine.relations.Fields := do
  let i := alloc.vec.Vec.len x.rk
  let ua ←
    engine.relations.Fields.zero_loop { start := 0#usize, «end» := i } 
      x.rk (alloc.vec.Vec.new ring.residues.Residues)
  let r ← ring.residues.Residues.zero ring.prime.Modulus.Q2 ring.N
  let r1 ← ring.residues.Residues.zero ring.prime.Modulus.Q2 ring.N
  let i1 ← 2#usize * ring.N
  let r2 ← ring.residues.Residues.zero ring.prime.Modulus.Q3 i1
  let r3 ← ring.residues.Residues.zero ring.prime.Modulus.Q3 ring.N
  let i2 ← engine.params.LOW
  let i3 ← i2 * ring.BASE
  let r4 ← ring.residues.Residues.zero ring.prime.Modulus.Q3 i3
  let i4 ← engine.params.LOW
  let i5 ← i4 * ring.BASE
  let r5 ← ring.residues.Residues.zero ring.prime.Modulus.Q1 i5
  ok { ua, ka := r, kb := r1, ub := r2, ca := r3, cb := r4, cm := r5 }

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::negated_maps]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.Fields.negated_maps
  (setting : engine.Setting) (crs1 : crs.Crs) (x : engine.relations.Values) :
  Result engine.relations.Fields
  := do
  let out ← engine.relations.Fields.zero x
  let out1 ← engine.relations.Fields.sub_open_terms out setting crs1 x
  engine.relations.Fields.sub_gap_terms out1 crs1 x

/-- [moulin_mpc::engine::relations::key_step]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.key_step
  (sums : engine.relations.Fields) (x : engine.relations.Values)
  (fk : Slice Std.I64) :
  Result ring.residues.Residues
  := do
  let step ← engine.relations.key_terms sums.ka sums.kb x
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x.lk
  let s := alloc.vec.Vec.deref v
  let i ← engine.params.UPSILON
  let r ← engine.relations.gapped ring.prime.Modulus.Q2 i s
  let step1 ← ring.residues.Residues.add step r
  ring.residues.Residues.add_integers step1 fk

/-- [moulin_mpc::engine::relations::integers]: loop body 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.relations.integers_loop.body
  (m : ring.prime.Modulus) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ←
      ring.residues.Residues.centred { modulus := m, len := i, rows := s } i1
    let i3 ← ring.int192.I192.low_i64 i2
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        i1
    let v1 := index_mut_back i3
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::relations::integers]: loop 0:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.relations.integers_loop
  (iter : core.ops.range.Range Std.Usize) (m : ring.prime.Modulus)
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, out1) => engine.relations.integers_loop.body m i s iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::relations::integers]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.integers
  (x : ring.residues.Residues) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 x.len
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  engine.relations.integers_loop { start := 0#usize, «end» := x.len } 
    x.modulus x.len x.rows out

/-- [moulin_mpc::engine::relations::own_terms]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.own_terms
  (x : engine.relations.Values) (e0 : Slice Std.I64) (e1 : Slice Std.I64) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x.sk
  let s := alloc.vec.Vec.deref v
  let sk ← ring.residues.Factor.new ring.N s x.bits
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x.uk
  let s1 := alloc.vec.Vec.deref v1
  let uk ← ring.residues.Factor.new ring.N s1 x.bits
  let r ← ring.residues.Residues.of ring.prime.Modulus.Q3 e1
  let on ← ring.residues.Residues.times r sk
  let r1 ← ring.residues.Residues.of ring.prime.Modulus.Q3 e0
  let r2 ← ring.residues.Residues.times r1 uk
  let on1 ← ring.residues.Residues.add on r2
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x.sk
  let s2 := alloc.vec.Vec.deref v2
  let r3 ← ring.residues.Residues.of ring.prime.Modulus.Q3 s2
  let r4 ← ring.residues.Residues.times r3 sk
  let s3 ← engine.relations.integers r4
  let s4 ← engine.relations.integers on1
  ok (s3, s4)

/-- [moulin_mpc::engine::relations::{moulin_mpc::engine::relations::Fields}::empty]:
    Source: 'moulin/mpc/src/engine/relations.rs' -/
def _root_.moulin_mpc.engine.relations.Fields.empty : Result engine.relations.Fields := do
  let none1 ← ring.residues.Residues.empty
  let ka ← ring.residues.Residues.Insts.CoreCloneClone.clone none1
  let kb ← ring.residues.Residues.Insts.CoreCloneClone.clone none1
  let ub ← ring.residues.Residues.Insts.CoreCloneClone.clone none1
  let ca ← ring.residues.Residues.Insts.CoreCloneClone.clone none1
  let cb ← ring.residues.Residues.Insts.CoreCloneClone.clone none1
  ok
    {
      ua := (alloc.vec.Vec.new ring.residues.Residues),
      ka,
      kb,
      ub,
      ca,
      cb,
      cm := none1
    }

/-- Trait implementation: [moulin_mpc::engine::relations::{impl core::default::Default for moulin_mpc::engine::relations::Values}]
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.relations.Values.Insts.CoreDefaultDefault : core.default.Default
  engine.relations.Values := {
  default := engine.relations.Values.Insts.CoreDefaultDefault.default
}

end moulin_mpc
