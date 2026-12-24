-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Crs
import Rust.MoulinMPC.Funs.EngineParams
import Rust.MoulinMPC.Funs.EngineRecent
import Rust.MoulinMPC.Funs.EngineSample
import Rust.MoulinMPC.Funs.Layout
import Rust.MoulinMPC.Funs.LongParams
import Rust.MoulinMPC.Funs.RingEvals
import Rust.MoulinMPC.Funs.RingInt192
import Rust.MoulinMPC.Funs.RingMod
import Rust.MoulinMPC.Funs.RingNtt
import Rust.MoulinMPC.Funs.RingPrime
import Rust.MoulinMPC.Funs.RingResidues
import Rust.MoulinMPC.Funs.RingSlot
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::engine::long::multiply::PHASE_BITS]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.multiply.PHASE_BITS : Std.U32 := 52#u32

/-- [moulin_mpc::engine::long::multiply::OWN_BITS]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.multiply.OWN_BITS : Result Std.U32 := do
  let i ← 2#u32 * engine.long.multiply.PHASE_BITS
  i + 14#u32

/-- [moulin_mpc::engine::long::multiply::own_product]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.own_product
  (phase : ring.evals.Evals) (other : ring.evals.Evals) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  := do
  let i ← engine.long.multiply.OWN_BITS
  let own ← ring.evals.Sums.zero ring.N i ring.N
  let own1 ← ring.evals.Sums.add_product own phase other
  ring.evals.Sums.integers own1

/-- [moulin_mpc::engine::long::multiply::MINUS_Q]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.multiply.MINUS_Q : Std.U64 := 13444305554346#u64

/-- [moulin_mpc::engine::long::multiply::decode]: loop body 1:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.decode_loop0_loop0.body
  (sums : Slice Std.U64) (b : Std.U32) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (element : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done element)
  | some i =>
    let i1 ← ring.N * p
    let i2 ← i1 + i
    let i3 ← Slice.index_usize sums i2
    let i4 ← moulin_core.field.P
    let i5 ← ring.evals.wide i4 i3
    let i6 ← b - 1#u32
    let i7 ← 1#u128 <<< i6
    let i8 ← i5 + i7
    let i9 ← i8 >>> b
    let rounded ← lift (UScalar.cast .U64 i9)
    let p1 ← ring.prime.FIELD
    let i10 ← ring.prime.Prime.mul p1 rounded engine.long.multiply.MINUS_Q
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        element i
    let i11 ← lift (UScalar.hcast .I64 i10)
    let element1 := index_mut_back i11
    ok (cont (iter1, element1))

/-- [moulin_mpc::engine::long::multiply::decode]: loop 1:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.decode_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) (b : Std.U32)
  (element : alloc.vec.Vec Std.I64) (p : Std.Usize) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, element1) => engine.long.multiply.decode_loop0_loop0.body sums
      b p iter1 element1)
    (iter, element)

/-- [moulin_mpc::engine::long::multiply::decode]: loop body 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.decode_loop0.body
  (sums : Slice Std.U64) (b : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (element : alloc.vec.Vec Std.I64) (out : alloc.vec.Vec moulin_core.field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × (alloc.vec.Vec moulin_core.field.Fp)) (alloc.vec.Vec
    moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let element1 ←
      engine.long.multiply.decode_loop0_loop0
        { start := 0#usize, «end» := ring.N } sums b element p
    let s := alloc.vec.Vec.deref element1
    let s1 ← ring.slot.slots s
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v
    let out1 ←
      alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
        out s2
    ok (cont (iter1, element1, out1))

/-- [moulin_mpc::engine::long::multiply::decode]: loop 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64) (b : Std.U32)
  (element : alloc.vec.Vec Std.I64) (out : alloc.vec.Vec moulin_core.field.Fp)
  :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, element1, out1) => engine.long.multiply.decode_loop0.body sums
      b iter1 element1 out1)
    (iter, element, out)

/-- [moulin_mpc::engine::long::multiply::decode]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.decode
  (parties1 : Std.Usize) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let b ← engine.params.product_bits parties1
  let element ← alloc.vec.from_elem core.clone.CloneI64 0#i64 ring.N
  let i := Slice.len sums
  let out := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let i1 := Slice.len sums
  let i2 ← i1 / ring.N
  engine.long.multiply.decode_loop0 { start := 0#usize, «end» := i2 } sums b
    element out

/-- [moulin_mpc::engine::long::multiply::mask]: loop body 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.mask_loop.body
  (own : Slice Std.I128) (hm : Slice Std.I64)
  (pm_mod_p : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (rest : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some i =>
    let i1 ← Slice.index_usize own i
    let p ← ring.prime.FIELD
    let i2 ← ring.prime.Prime.of_wide p i1
    let i3 ← Slice.index_usize hm i
    let p1 ← ring.prime.FIELD
    let i4 ← ring.prime.Prime.raise p1 i3
    let p2 ← ring.prime.FIELD
    let target ← ring.prime.Prime.add p2 i2 i4
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) pm_mod_p
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let p3 ← ring.prime.FIELD
    let i6 ← ring.prime.Prime.sub p3 target i5
    let p4 ← ring.prime.FIELD
    let i7 ← ring.prime.Prime.centre p4 i6
    let i8 ← lift (IScalar.cast .I128 i7)
    let i9 ← Slice.index_usize own i
    let i10 ← lift (core.num.I128.wrapping_sub i8 i9)
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) rest
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        v1 i
    let v2 := index_mut_back i10
    let rest1 := deref_mut_back v2
    ok (cont (iter1, rest1))

/-- [moulin_mpc::engine::long::multiply::mask]: loop 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.mask_loop
  (iter : core.ops.range.Range Std.Usize) (own : Slice Std.I128)
  (hm : Slice Std.I64)
  (pm_mod_p : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (rest : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, rest1) => engine.long.multiply.mask_loop.body own hm pm_mod_p
      iter1 rest1)
    (iter, rest)

/-- [moulin_mpc::engine::long::multiply::mask]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.mask
  (x : ring.residues.Residues) (own : Slice Std.I128) (hm : Slice Std.I64)
  (draws : engine.sample.Draws) (p : Std.Usize) :
  Result ring.residues.Residues
  := do
  let c ← engine.long.params.PRODUCT_MASK
  let (pm, pm_mod_p) ← engine.sample.residues_of draws (Rust.toStr "pm") p c ring.N
  let v ← alloc.vec.from_elem core.clone.CloneI128 0#i128 ring.N
  let rest ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) v
  let rest1 ←
    engine.long.multiply.mask_loop { start := 0#usize, «end» := ring.N } own hm
      pm_mod_p rest
  let x1 ← ring.residues.Residues.add x pm
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) rest1
  let s := alloc.vec.Vec.deref v1
  let r ← ring.residues.Residues.of_wide ring.prime.Modulus.Q1 s
  ring.residues.Residues.add x1 r

/-- [moulin_mpc::engine::long::multiply::hiding]: loop body 1:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.hiding_loop0_loop0.body
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (hw : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hw)
  | some place =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) hw
    let i ← place - start
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let v1 := index_mut_back moulin_core.field.Fp.ZERO
    let hw1 := deref_mut_back v1
    ok (cont (iter1, hw1))

/-- [moulin_mpc::engine::long::multiply::hiding]: loop 1:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.hiding_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (hw : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (start : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, hw1) => engine.long.multiply.hiding_loop0_loop0.body start
      iter1 hw1)
    (iter, hw)

/-- [moulin_mpc::engine::long::multiply::hiding]: loop body 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.hiding_loop0.body
  (start : Std.Usize) (opened : Slice (core.ops.range.Range Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (hw : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hw)
  | some r =>
    let r1 ← Slice.index_usize opened r
    let r2 ← Slice.index_usize opened r
    let hw1 ←
      engine.long.multiply.hiding_loop0_loop0 { r1 with «end» := r2.end } hw
        start
    ok (cont (iter1, hw1))

/-- [moulin_mpc::engine::long::multiply::hiding]: loop 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.hiding_loop0
  (iter : core.ops.range.Range Std.Usize)
  (hw : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (start : Std.Usize) (opened : Slice (core.ops.range.Range Std.Usize)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, hw1) => engine.long.multiply.hiding_loop0.body start opened
      iter1 hw1)
    (iter, hw)

/-- [moulin_mpc::engine::long::multiply::hiding]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.hiding
  (setting : engine.Setting) (draws : engine.sample.Draws) (p : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let hw ← engine.sample.uniform draws (Rust.toStr "hm") p ring.N
  let r ← layout.Layout.products setting.layout
  let i ← ring.N * p
  let start ← r.start + i
  let opened ← layout.Layout.opened_in setting.layout p
  let i1 := Slice.len opened
  engine.long.multiply.hiding_loop0 { start := 0#usize, «end» := i1 } hw start
    opened

/-- [moulin_mpc::engine::long::multiply::top_bits::MODULUS]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.multiply.top_bits.MODULUS : Result ring.int192.I192 :=
  ring.prime.Modulus.value ring.prime.Modulus.Q1

/-- [moulin_mpc::engine::long::multiply::top_bits::LOW]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.multiply.top_bits.LOW : Result Std.U32 := do
  let i ← engine.long.multiply.top_bits.MODULUS
  let i1 ← ring.int192.I192.bits i
  i1 - 62#u32

/-- [moulin_mpc::engine::long::multiply::top_bits::FACTOR]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.multiply.top_bits.FACTOR : Result Std.U64 := do
  let i ← 1#i128 <<< 125#i32
  let i1 ← engine.long.multiply.top_bits.MODULUS
  let i2 ← engine.long.multiply.top_bits.LOW
  let i3 ← ring.int192.I192.shr i1 i2
  let i4 ← ring.int192.I192.low_i128 i3
  let i5 ← i4 + 1#i128
  let i6 ← i / i5
  ok (IScalar.hcast .U64 i6)

/-- [moulin_mpc::engine::long::multiply::top_bits]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.top_bits
  (x : ring.int192.I192) (b : Std.U32) : Result Std.U64 := do
  let i ← engine.long.multiply.top_bits.LOW
  let i1 ← ring.int192.I192.shr x i
  let i2 ← Array.index_usize i1 0#usize
  let i3 ← engine.long.multiply.top_bits.FACTOR
  let i4 ← ring.evals.wide i2 i3
  let i5 ← 124#u32 - b
  let i6 ← 1#u128 <<< i5
  let i7 ← lift (core.num.U128.wrapping_add i4 i6)
  let i8 ← 125#u32 - b
  let i9 ← i7 >>> i8
  let estimate ← lift (UScalar.cast .U64 i9)
  let i10 ← b + 1#u32
  let i11 ← ring.int192.I192.shl x i10
  let i12 ← estimate <<< 1#i32
  let i13 ← lift (i12 ||| 1#u64)
  let i14 ← engine.long.multiply.top_bits.MODULUS
  let i15 ← ring.int192.I192.mul_u64 i14 i13
  let rest ← ring.int192.I192.sub i11 i15
  let i16 ← lift (core.num.U64.wrapping_add estimate 1#u64)
  let i17 ← ring.int192.I192.sign rest
  let i18 ← core.hint.black_box i17
  let i19 ← lift (core.num.U64.wrapping_add i16 i18)
  let i20 ← 1#u64 <<< b
  let i21 ← i20 - 1#u64
  ok (i19 &&& i21)

/-- [moulin_mpc::engine::long::multiply::PAIR_BITS]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.multiply.PAIR_BITS : Result Std.U32 := do
  let i ← 3#u32 * 49#u32
  let i1 ← 2#u32 * 14#u32
  let i2 ← i + i1
  i2 + 1#u32

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::terms]: loop body 1:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.Pairs.terms_loop0_loop0.body
  (i : Std.U64) (a : Slice Std.U64) (ct1 : Slice Std.U64)
  (keyed : Slice Std.U64) (a2 : Slice Std.U64) (ct2 : Slice Std.U64)
  (keyed2 : Slice Std.U64) (aux : ring.ntt.Ntt) (w : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ← Slice.index_usize a i1
    let i3 ← Slice.index_usize a2 i1
    let i4 ← ring.evals.wide i2 i3
    let i5 ← ring.ntt.Ntt.reduce aux i4
    let i6 ← Slice.index_usize w i1
    let «open» ← ring.evals.wide i5 i6
    let i7 ← Slice.index_usize ct1 i1
    let i8 ← lift (core.num.U64.wrapping_sub aux.prime i7)
    let i9 ← Slice.index_usize keyed2 i1
    let i10 ← ring.evals.wide i8 i9
    let open1 ← lift (core.num.U128.wrapping_add «open» i10)
    let i11 ← Slice.index_usize ct2 i1
    let i12 ← lift (core.num.U64.wrapping_sub aux.prime i11)
    let i13 ← Slice.index_usize keyed i1
    let i14 ← ring.evals.wide i12 i13
    let open2 ← lift (core.num.U128.wrapping_add open1 i14)
    let i15 ← Slice.index_usize ct1 i1
    let i16 ← lift (i15 &&& i)
    let i17 ← Slice.index_usize ct2 i1
    let i18 ← ring.evals.wide i16 i17
    let i19 ← lift (core.num.U128.wrapping_add open2 i18)
    let i20 ← ring.ntt.Ntt.reduce aux i19
    let s ← Slice.update out i1 i20
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::terms]: loop 1:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.Pairs.terms_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64) (a : Slice Std.U64)
  (ct1 : Slice Std.U64) (keyed : Slice Std.U64) (a2 : Slice Std.U64)
  (ct2 : Slice Std.U64) (keyed2 : Slice Std.U64) (aux : ring.ntt.Ntt)
  (w : Slice Std.U64) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => engine.long.multiply.Pairs.terms_loop0_loop0.body i a
      ct1 keyed a2 ct2 keyed2 aux w iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::terms]: loop body 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.Pairs.terms_loop0.body
  (i : Std.U64) (v : alloc.vec.Vec ring.evals.Evals) (g : Std.Usize)
  (x : engine.long.multiply.Side) (y : engine.long.multiply.Side)
  (iter : core.ops.range.Range Std.Usize) (sum : ring.evals.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ring.evals.Sums)
    ring.evals.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) x.a g
    let s ← ring.evals.Evals.row e c
    let a ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := ring.N }
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) x.ct g
    let s1 ← ring.evals.Evals.row e1 c
    let ct1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := ring.N }
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) x.keyed g
    let s2 ← ring.evals.Evals.row e2 c
    let keyed ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s2
        { «end» := ring.N }
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) y.a g
    let s3 ← ring.evals.Evals.row e3 c
    let a2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s3
        { «end» := ring.N }
    let e4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) y.ct g
    let s4 ← ring.evals.Evals.row e4 c
    let ct2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s4
        { «end» := ring.N }
    let e5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) y.keyed g
    let s5 ← ring.evals.Evals.row e5 c
    let keyed2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s5
        { «end» := ring.N }
    let a1 ← ring.evals.AUX
    let aux ← Array.index_usize a1 c
    let e6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) v g
    let s6 ← ring.evals.Evals.row e6 c
    let w ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s6
        { «end» := ring.N }
    let (s7, row_mut_back) ← ring.evals.Sums.row_mut sum c
    let (out, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s7
        { «end» := ring.N }
    let out1 ←
      engine.long.multiply.Pairs.terms_loop0_loop0
        { start := 0#usize, «end» := ring.N } i a ct1 keyed a2 ct2 keyed2 aux w
        out
    let s8 := index_mut_back out1
    let sum1 := row_mut_back s8
    ok (cont (iter1, sum1))

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::terms]: loop 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.Pairs.terms_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64)
  (v : alloc.vec.Vec ring.evals.Evals) (g : Std.Usize)
  (x : engine.long.multiply.Side) (y : engine.long.multiply.Side)
  (sum : ring.evals.Sums) :
  Result ring.evals.Sums
  := do
  loop
    (fun (iter1, sum1) => engine.long.multiply.Pairs.terms_loop0.body i v g x y
      iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::terms]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.Pairs.terms
  (self : engine.long.multiply.Pairs) (g : Std.Usize) (x : Std.Usize)
  (y : Std.Usize) :
  Result ring.evals.Sums
  := do
  let x1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.multiply.Side) self.sides x
  let y1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.multiply.Side) self.sides y
  let i ← engine.long.multiply.PAIR_BITS
  let sum ← ring.evals.Sums.zero ring.N i ring.N
  engine.long.multiply.Pairs.terms_loop0
    { start := 0#usize, «end» := sum.primes } self.first self.w g x1 y1 sum

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::side]: loop body 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.Pairs.side_loop.body
  (e : ring.evals.Evals) (crs1 : crs.Crs) (ct1 : Slice ring.residues.Residues)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.evals.Evals) (v1 : alloc.vec.Vec ring.evals.Evals)
  (v2 : alloc.vec.Vec ring.evals.Evals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.evals.Evals) × (alloc.vec.Vec ring.evals.Evals) × (alloc.vec.Vec
    ring.evals.Evals)) ((alloc.vec.Vec ring.evals.Evals) × (alloc.vec.Vec
    ring.evals.Evals) × (alloc.vec.Vec ring.evals.Evals)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2))
  | some g =>
    let r ← crs.Crs.impl.a crs1 k
    let s ← ring.residues.Residues.centred_row r g 0#usize ring.N
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v3
    let i ← engine.long.multiply.PAIR_BITS
    let e1 ← ring.evals.Evals.of ring.N i s1
    let v4 ← alloc.vec.Vec.push v e1
    let r1 ← Slice.index_usize ct1 k
    let s2 ← ring.residues.Residues.centred_row r1 g 0#usize ring.N
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v5
    let i1 ← engine.long.multiply.PAIR_BITS
    let e2 ← ring.evals.Evals.of ring.N i1 s3
    let v6 ← alloc.vec.Vec.push v1 e2
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) v4 g
    let e4 ← ring.evals.Evals.times e3 e
    let v7 ← alloc.vec.Vec.push v2 e4
    ok (cont (iter1, v4, v6, v7))

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::side]: loop 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.Pairs.side_loop
  (iter : core.ops.range.Range Std.Usize) (e : ring.evals.Evals)
  (crs1 : crs.Crs) (ct1 : Slice ring.residues.Residues) (k : Std.Usize)
  (v : alloc.vec.Vec ring.evals.Evals) (v1 : alloc.vec.Vec ring.evals.Evals)
  (v2 : alloc.vec.Vec ring.evals.Evals) :
  Result ((alloc.vec.Vec ring.evals.Evals) × (alloc.vec.Vec ring.evals.Evals) ×
    (alloc.vec.Vec ring.evals.Evals))
  := do
  loop
    (fun (iter1, v3, v4, v5) => engine.long.multiply.Pairs.side_loop.body e
      crs1 ct1 k iter1 v3 v4 v5)
    (iter, v, v1, v2)

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::side]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.Pairs.side
  (self : engine.long.multiply.Pairs) (crs1 : crs.Crs)
  (ct1 : Slice ring.residues.Residues) (phases : Slice Std.I64) (k : Std.Usize)
  :
  Result (Std.Usize × engine.long.multiply.Pairs)
  := do
  let ((«at», fresh), r) ← engine.recent.Recent.position self.recent k
  if fresh
  then
    let i ← ring.N * k
    let i1 ← k + 1#usize
    let i2 ← ring.N * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) phases { start := i, «end» := i2 }
    let i3 ← engine.long.multiply.OWN_BITS
    let phase ← ring.evals.Evals.of ring.N i3 s
    let (v, v1, v2) ←
      engine.long.multiply.Pairs.side_loop
        { start := 0#usize, «end» := 4#usize } self.sk crs1 ct1 k
        (alloc.vec.Vec.new ring.evals.Evals) (alloc.vec.Vec.new
        ring.evals.Evals) (alloc.vec.Vec.new ring.evals.Evals)
    let i4 := alloc.vec.Vec.len self.sides
    if «at» = i4
    then
      let v3 ←
        alloc.vec.Vec.push self.sides ({ a := v, ct := v1, keyed := v2, phase }
          : engine.long.multiply.Side)
      ok («at», { self with recent := r, sides := v3 })
    else
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          engine.long.multiply.Side) self.sides «at»
      let v3 := index_mut_back { a := v, ct := v1, keyed := v2, phase }
      ok («at», { self with recent := r, sides := v3 })
  else ok («at», { self with recent := r })

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::product]: loop body 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.Pairs.product_loop.body
  (self : engine.long.multiply.Pairs) (x : Std.Usize) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let s ← engine.long.multiply.Pairs.terms self g x y
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let (s1, row_mut_back) ← ring.residues.Residues.row_mut out g
    let s2 ← ring.evals.Sums.residues s p s1
    let out1 := row_mut_back s2
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::product]: loop 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.Pairs.product_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.multiply.Pairs)
  (x : Std.Usize) (y : Std.Usize) (out : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1) => engine.long.multiply.Pairs.product_loop.body self x y
      iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::product]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.Pairs.product
  (self : engine.long.multiply.Pairs) (crs1 : crs.Crs)
  (ct1 : Slice ring.residues.Residues) (phases : Slice Std.I64)
  (pair : Array Std.Usize 2#usize) :
  Result ((ring.residues.Residues × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.I128))) × engine.long.multiply.Pairs)
  := do
  let i ← Array.index_usize pair 0#usize
  let (x, self1) ← engine.long.multiply.Pairs.side self crs1 ct1 phases i
  let i1 ← Array.index_usize pair 1#usize
  let (y, self2) ← engine.long.multiply.Pairs.side self1 crs1 ct1 phases i1
  let out ← ring.residues.Residues.zero ring.prime.Modulus.Q1 ring.N
  let out1 ←
    engine.long.multiply.Pairs.product_loop
      { start := 0#usize, «end» := 4#usize } self2 x y out
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.multiply.Side) self2.sides x
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.multiply.Side) self2.sides y
  let s2 ← engine.long.multiply.own_product s.phase s1.phase
  ok ((out1, s2), self2)

/-- [moulin_mpc::engine::long::multiply::form]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.form
  (parties1 : Std.Usize) : Result moulin_core.pack.Vector := do
  let bits ← engine.params.product_bits parties1
  let i ← 1#u64 <<< bits
  ok { count := ring.N, bits, modulus := i }

/-- [moulin_mpc::engine::long::multiply::OVER_P]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.multiply.OVER_P : ring.int192.I192 :=
  Array.make 3#usize [
    1771882960556491699#u64, 17960086219578611720#u64, 67757817945#u64
    ]

/-- [moulin_mpc::engine::long::multiply::send]: loop body 1:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.send_loop0_loop0.body
  (minus_n : moulin_core.field.Fp)
  (hw : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) hw
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f minus_n
    let shares1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares f1
    ok (cont (iter1, shares1))

/-- [moulin_mpc::engine::long::multiply::send]: loop 1:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.send_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (minus_n : moulin_core.field.Fp)
  (hw : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => engine.long.multiply.send_loop0_loop0.body minus_n
      hw iter1 shares1)
    (iter, shares)

/-- [moulin_mpc::engine::long::multiply::send]: loop body 2:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.send_loop0_loop1.body
  (form : moulin_core.pack.Vector) (x : ring.residues.Residues)
  (iter : core.ops.range.Range Std.Usize) (sent : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (moulin_core.pack.Vector × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (form, sent))
  | some i =>
    let i1 ← ring.residues.Residues.lift x i
    let i2 ← engine.long.multiply.top_bits i1 form.bits
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        sent i
    let sent1 := index_mut_back i2
    ok (cont (iter1, sent1))

/-- [moulin_mpc::engine::long::multiply::send]: loop 2:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.send_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (form : moulin_core.pack.Vector)
  (sent : alloc.vec.Vec Std.U64) (x : ring.residues.Residues) :
  Result (moulin_core.pack.Vector × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sent1) => engine.long.multiply.send_loop0_loop1.body form x
      iter1 sent1)
    (iter, sent)

/-- [moulin_mpc::engine::long::multiply::send]: loop body 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.send_loop0.body
  (o : Option (Array Std.U8 64#usize)) (l : layout.Layout)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (crs1 : crs.Crs)
  (draws : engine.sample.Draws) (ct1 : Slice ring.residues.Residues)
  (phases : Slice Std.I64) (minus_n : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (pairs : engine.long.multiply.Pairs)
  (form : moulin_core.pack.Vector) (field : alloc.vec.Vec Std.U8)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (sent : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.multiply.Pairs × moulin_core.pack.Vector × (alloc.vec.Vec
    Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
    × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U8) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (field, shares))
  | some p =>
    let hw ←
      engine.long.multiply.hiding
        { seed := o, layout := l, parties := v, place := i } draws p
    let shares1 ←
      engine.long.multiply.send_loop0_loop0
        { start := 0#usize, «end» := ring.N } shares minus_n hw
    let a ← layout.Layout.pair l p
    let ((x, own), pairs1) ←
      engine.long.multiply.Pairs.product pairs crs1 ct1 phases a
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) own
    let s := alloc.vec.Vec.deref v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) hw
    let s1 := alloc.vec.Vec.deref v2
    let s2 ← ring.slot.from_slots s1
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v3
    let x1 ← engine.long.multiply.mask x s s3 draws p
    let x2 ← ring.residues.Residues.scale x1 engine.long.multiply.OVER_P
    let (form1, sent1) ←
      engine.long.multiply.send_loop0_loop1
        { start := 0#usize, «end» := ring.N } form sent x2
    let s4 := alloc.vec.Vec.deref sent1
    ct.open_slice core.marker.CopyU64 s4
    let s5 := alloc.vec.Vec.deref sent1
    let field1 ← moulin_core.pack.Vector.write_words form1 field s5
    ok (cont (iter1, pairs1, form1, field1, shares1, sent1))

/-- [moulin_mpc::engine::long::multiply::send]: loop 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.send_loop0
  (iter : core.ops.range.Range Std.Usize) (o : Option (Array Std.U8 64#usize))
  (l : layout.Layout) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (crs1 : crs.Crs) (draws : engine.sample.Draws)
  (ct1 : Slice ring.residues.Residues) (phases : Slice Std.I64)
  (pairs : engine.long.multiply.Pairs) (form : moulin_core.pack.Vector)
  (field : alloc.vec.Vec Std.U8)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (minus_n : moulin_core.field.Fp) (sent : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, pairs1, form1, field1, shares1, sent1) =>
      engine.long.multiply.send_loop0.body o l v i crs1 draws ct1 phases
      minus_n iter1 pairs1 form1 field1 shares1 sent1)
    (iter, pairs, form, field, shares, sent)

/-- [moulin_mpc::engine::long::multiply::send]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.send
  (setting : engine.Setting) (crs1 : crs.Crs) (draws : engine.sample.Draws)
  (ct1 : Slice ring.residues.Residues) (phases : Slice Std.I64)
  (pairs : engine.long.multiply.Pairs) :
  Result ((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let count ← layout.Layout.impl.pairs setting.layout
  let i := alloc.vec.Vec.len setting.parties
  let form ← engine.long.multiply.form i
  let i1 ← moulin_core.pack.Vector.len form
  let i2 ← i1 * count
  let field := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 ← ring.N * count
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i3
  let shares ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i4 ← lift (UScalar.cast .U64 ring.N)
  let i5 ← moulin_core.field.P
  let i6 ← i5 - i4
  let minus_n ← moulin_core.field.Fp.reduce i6
  let sent ← alloc.vec.from_elem core.clone.CloneU64 0#u64 ring.N
  engine.long.multiply.send_loop0 { start := 0#usize, «end» := count }
    setting.seed setting.layout setting.parties setting.place crs1 draws ct1
    phases pairs form field shares minus_n sent

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::new]: loop body 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.multiply.Pairs.new_loop.body
  (residues : ring.residues.Residues) (iter : core.ops.range.Range Std.Usize)
  (raised : alloc.vec.Vec ring.evals.Evals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.evals.Evals)) (alloc.vec.Vec ring.evals.Evals))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done raised)
  | some g =>
    let s ← ring.residues.Residues.centred_row residues g 0#usize ring.N
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let i ← engine.long.multiply.PAIR_BITS
    let e ← ring.evals.Evals.of ring.N i s1
    let e1 ← ring.evals.Evals.raised e
    let raised1 ← alloc.vec.Vec.push raised e1
    ok (cont (iter1, raised1))

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::new]: loop 0:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.multiply.Pairs.new_loop
  (iter : core.ops.range.Range Std.Usize) (residues : ring.residues.Residues)
  (raised : alloc.vec.Vec ring.evals.Evals) :
  Result (alloc.vec.Vec ring.evals.Evals)
  := do
  loop
    (fun (iter1, raised1) => engine.long.multiply.Pairs.new_loop.body residues
      iter1 raised1)
    (iter, raised)

/-- [moulin_mpc::engine::long::multiply::{moulin_mpc::engine::long::multiply::Pairs}::new]:
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
def _root_.moulin_mpc.engine.long.multiply.Pairs.new
  (place : Std.Usize) (sk : Slice Std.I64) (w : Slice Std.I64) :
  Result engine.long.multiply.Pairs
  := do
  let residues ← ring.residues.Residues.of ring.prime.Modulus.Q1 w
  let raised ←
    engine.long.multiply.Pairs.new_loop { start := 0#usize, «end» := 4#usize }
      residues (alloc.vec.Vec.new ring.evals.Evals)
  let first ← if place = 0#usize
              then ok core.num.U64.MAX
              else ok 0#u64
  let i ← engine.long.multiply.PAIR_BITS
  let e ← ring.evals.Evals.of ring.N i sk
  let sk1 ← ring.evals.Evals.raised e
  let r ← engine.recent.Recent.new
  ok
    {
      first,
      sk := sk1,
      w := raised,
      recent := r,
      sides := (alloc.vec.Vec.new engine.long.multiply.Side)
    }

/-- [moulin_mpc::engine::long::multiply::_]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.multiply._ : Result Unit := do
  let c ← engine.params.NOISE
  let i ← engine.sample.Chain.top c
  let i1 ← ring.int192.I192.pow2 49#u32
  let i2 ← ring.int192.I192.add i i1
  let i3 ← ring.int192.I192.pow2 engine.long.multiply.PHASE_BITS
  let i4 ← ring.int192.I192.less i2 i3
  massert (i4 != 0#u64)

end moulin_mpc
