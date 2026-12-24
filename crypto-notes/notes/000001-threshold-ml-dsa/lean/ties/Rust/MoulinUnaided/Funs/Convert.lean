-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinCore.Models.Hash
import Rust.MoulinUnaided.Funs.Labels
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::convert::BASE]
    Source: 'moulin/unaided/src/convert.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.convert.BASE : Std.Usize := 1280#usize

/-- [moulin_unaided::convert::CHECKS]
    Source: 'moulin/unaided/src/convert.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.convert.CHECKS : Std.Usize := 21#usize

/-- [moulin_unaided::convert::WIDE]
    Source: 'moulin/unaided/src/convert.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.convert.WIDE : Result Std.Usize := convert.BASE + convert.CHECKS

/-- [moulin_unaided::convert::SEED]
    Source: 'moulin/unaided/src/convert.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.convert.SEED : Std.Usize := 12#usize

/-- [moulin_unaided::convert::of_wide]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.of_wide
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (w : Std.I128) :
  Result F
  := do
  let i ← 1#u64 <<< 62#i32
  let i1 ← moulin_corefieldScalarInst.MODULUS
  let i2 ← i / i1
  let i3 ← moulin_corefieldScalarInst.MODULUS
  let offset ← i2 * i3
  let i4 ← lift (IScalar.hcast .U64 w)
  let i5 ← lift (core.num.U64.wrapping_add offset i4)
  moulin_corefieldScalarInst.reduce i5

/-- [moulin_unaided::convert::carry]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.carry_loop.body
  (program : moulin_mpc.program.Program) (rows : moulin_mpc.mac.Placed)
  (values : moulin_mpc.program.Wires) (iter : core.ops.range.Range Std.Usize)
  (each : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wires)) (alloc.vec.Vec moulin_mpc.program.Wires))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done each)
  | some k =>
    let w ← moulin_mpc.program.Program.at program values k
    let i ← moulin_mpc.mac.Placed.impl.rows rows
    let w1 ← moulin_mpc.program.Wires.repeat w i
    let each1 ← alloc.vec.Vec.push each w1
    ok (cont (iter1, each1))

/-- [moulin_unaided::convert::carry]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.carry_loop
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (rows : moulin_mpc.mac.Placed)
  (values : moulin_mpc.program.Wires)
  (each : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (alloc.vec.Vec moulin_mpc.program.Wires)
  := do
  loop
    (fun (iter1, each1) => convert.carry_loop.body program rows values iter1
      each1)
    (iter, each)

/-- [moulin_unaided::convert::carry]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.carry
  (program : moulin_mpc.program.Program) (rows : moulin_mpc.mac.Placed)
  (values : moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × moulin_mpc.mac.Placed)
  := do
  let each := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires convert.BASE
  let each1 ←
    convert.carry_loop { start := 0#usize, «end» := convert.BASE } program rows
      values each
  let s := alloc.vec.Vec.deref each1
  let (rows1, program1) ←
    moulin_mpc.mac.Placed.carry_in_rows rows program 0#usize s
  ok (program1, rows1)

/-- [moulin_unaided::convert::masked]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.masked_loop0.body
  (rows : moulin_mpc.mac.Rows) (wide : Slice Std.I128)
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some k =>
    let f ← moulin_mpc.mac.Rows.value rows 0#usize k
    let i ← Slice.index_usize wide k
    let f1 ←
      convert.of_wide moulin_core.field.Fp.Insts.Moulin_coreFieldScalar i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let values1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes values f2
    ok (cont (iter1, values1))

/-- [moulin_unaided::convert::masked]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.masked_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : moulin_mpc.mac.Rows)
  (wide : Slice Std.I128)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, values1) => convert.masked_loop0.body rows wide iter1 values1)
    (iter, values)

/-- [moulin_unaided::convert::masked]: loop body 1:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.masked_loop1.body
  (rows : moulin_mpc.mac.Rows) (wide : Slice Std.I128)
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some l =>
    let i ← l / moulin_mpc.mac.KEYS
    let i1 ← l % moulin_mpc.mac.KEYS
    let i2 ← convert.BASE + i1
    let f ← moulin_mpc.mac.Rows.value rows i i2
    let i3 ← convert.BASE + l
    let i4 ← Slice.index_usize wide i3
    let f1 ←
      convert.of_wide moulin_core.field.Fp.Insts.Moulin_coreFieldScalar i4
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let values1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes values f2
    ok (cont (iter1, values1))

/-- [moulin_unaided::convert::masked]: loop 1:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.masked_loop1
  (iter : core.ops.range.Range Std.Usize) (rows : moulin_mpc.mac.Rows)
  (wide : Slice Std.I128)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, values1) => convert.masked_loop1.body rows wide iter1 values1)
    (iter, values)

/-- [moulin_unaided::convert::masked]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.masked
  (rows : moulin_mpc.mac.Rows) (wide : Slice Std.I128) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len wide
  let i1 ← convert.WIDE
  massert (i = i1)
  let i2 ← convert.WIDE
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i2
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let values1 ←
    convert.masked_loop0 { start := 0#usize, «end» := convert.BASE } rows wide
      values
  convert.masked_loop1 { start := 0#usize, «end» := convert.CHECKS } rows wide
    values1

/-- [moulin_unaided::convert::centred_bytes]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.centred_bytes_loop.body
  (bytes : Array Std.U8 1280#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I16 1280#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    1280#usize)) (Array Std.I16 1280#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Array.index_usize bytes k
    let i1 ← lift (UScalar.hcast .I16 i)
    let i2 ← i1 - 128#i16
    let a ← Array.update out k i2
    ok (cont (iter1, a))

/-- [moulin_unaided::convert::centred_bytes]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.centred_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 1280#usize)
  (out : Array Std.I16 1280#usize) :
  Result (Array Std.I16 1280#usize)
  := do
  loop
    (fun (iter1, out1) => convert.centred_bytes_loop.body bytes iter1 out1)
    (iter, out)

/-- [moulin_unaided::convert::centred_bytes]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.centred_bytes
  (bytes : Array Std.U8 1280#usize) : Result (Array Std.I16 1280#usize) := do
  let out := Array.repeat 1280#usize 0#i16
  convert.centred_bytes_loop { start := 0#usize, «end» := convert.BASE } bytes
    out

/-- [moulin_unaided::convert::weight_vector]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.weight_vector
  (sid : Array Std.U8 64#usize) (seed : Slice Std.U8) (j : Std.U16) :
  Result (Array Std.I16 1280#usize)
  := do
  let s ← lift (Array.to_slice sid)
  let a ← lift (core.num.U16.to_le_bytes j)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, seed, s1 ]))
  let s3 ← moulin_core.hash.g labels.CONVERT s2
  let (a1, _) ← moulin_core.hash.Stream.bytes 1280#usize s3
  convert.centred_bytes a1

/-- [moulin_unaided::convert::weights]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.weights_loop.body
  (sid : Array Std.U8 64#usize) (bytes : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I16 1280#usize))) (alloc.vec.Vec (Array Std.I16 1280#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some j =>
    let s := alloc.vec.Vec.deref bytes
    let i ← lift (UScalar.cast .U16 j)
    let a ← convert.weight_vector sid s i
    let weights1 ← alloc.vec.Vec.push weights a
    ok (cont (iter1, weights1))

/-- [moulin_unaided::convert::weights]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.weights_loop
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (bytes : alloc.vec.Vec Std.U8)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) :
  Result (alloc.vec.Vec (Array Std.I16 1280#usize))
  := do
  loop
    (fun (iter1, weights1) => convert.weights_loop.body sid bytes iter1
      weights1)
    (iter, weights)

/-- [moulin_unaided::convert::weights]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.weights
  (sid : Array Std.U8 64#usize) (seed : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec (Array Std.I16 1280#usize))
  := do
  let bytes ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar seed
  let weights :=
    alloc.vec.Vec.with_capacity (Array Std.I16 1280#usize) convert.CHECKS
  convert.weights_loop { start := 0#usize, «end» := convert.CHECKS } sid bytes
    weights

/-- [moulin_unaided::convert::rho]: loop body 1:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.rho_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 32#usize)
  (carry : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × Std.U128) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← Array.index_usize bytes i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← moulin_core.field.P
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i2 * i4
    let carry1 ← carry + i5
    let i6 ← lift (UScalar.cast .U8 carry1)
    let a ← Array.update bytes i i6
    let carry2 ← carry1 >>> 8#i32
    ok (cont (iter1, a, carry2))

/-- [moulin_unaided::convert::rho]: loop 1:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.rho_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 32#usize)
  (carry : Std.U128) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, bytes1, carry1) => convert.rho_loop0_loop0.body iter1 bytes1
      carry1)
    (iter, bytes, carry)

/-- [moulin_unaided::convert::rho]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.rho_loop0.body
  (seed : Slice moulin_core.field.Fp) (bytes : Array Std.U8 32#usize)
  (d : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 32#usize) × Std.Usize) (Array Std.U8
    32#usize))
  := do
  if d > 0#usize
  then
    let d1 ← d - 1#usize
    let f ← Slice.index_usize seed d1
    let i ← moulin_core.field.Fp.value f
    let carry ← lift (UScalar.cast .U128 i)
    let bytes1 ←
      convert.rho_loop0_loop0 { start := 0#usize, «end» := 32#usize } bytes
        carry
    ok (cont (bytes1, d1))
  else ok (done bytes)

/-- [moulin_unaided::convert::rho]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.rho_loop0
  (seed : Slice moulin_core.field.Fp) (bytes : Array Std.U8 32#usize)
  (d : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (bytes1, d1) => convert.rho_loop0.body seed bytes1 d1)
    (bytes, d)

/-- [moulin_unaided::convert::rho]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.rho
  (seed : Slice moulin_core.field.Fp) : Result (Array Std.U8 32#usize) := do
  let bytes := Array.repeat 32#usize 0#u8
  convert.rho_loop0 seed bytes 10#usize

/-- [moulin_unaided::convert::dot]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.dot_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (weights : Array Std.I16 1280#usize) (x : Slice F)
  (iter : core.ops.range.Range Std.Usize) (sum : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Array.index_usize weights k
    let i1 ← lift (IScalar.cast .I64 i)
    let t ← moulin_corefieldScalarInst.small i1
    let t1 ← Slice.index_usize x k
    let t2 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t t1
    let sum1 ← moulin_corefieldScalarInst.coreopsarithAddInst.add sum t2
    ok (cont (iter1, sum1))

/-- [moulin_unaided::convert::dot]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.dot_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (weights : Array Std.I16 1280#usize)
  (x : Slice F) (sum : F) :
  Result F
  := do
  loop
    (fun (iter1, sum1) => convert.dot_loop.body moulin_corefieldScalarInst
      weights x iter1 sum1)
    (iter, sum)

/-- [moulin_unaided::convert::dot]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.dot
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (weights : Array Std.I16 1280#usize) (x : Slice F) :
  Result F
  := do
  let sum ← moulin_corefieldScalarInst.ZERO
  convert.dot_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := convert.BASE } weights x sum

/-- [moulin_unaided::convert::dq]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.dq_loop.body
  (sums : Slice moulin_core.field.Fp) (shift : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let f ← Slice.index_usize sums k
    let f1 ← Slice.index_usize shift k
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let i ← moulin_core.field.Fp.centred f2
    let f3 ← moulin_core.field.Fq.from_i64 i
    let out1 ← alloc.vec.Vec.push out f3
    ok (cont (iter1, out1))

/-- [moulin_unaided::convert::dq]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.dq_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice moulin_core.field.Fp)
  (shift : Slice moulin_core.field.Fp)
  (out : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, out1) => convert.dq_loop.body sums shift iter1 out1)
    (iter, out)

/-- [moulin_unaided::convert::dq]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.dq
  (sums : Slice moulin_core.field.Fp) (shift : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  let i := Slice.len sums
  let i1 ← convert.WIDE
  massert (i = i1)
  let i2 := Slice.len shift
  massert (i2 = convert.BASE)
  let out := alloc.vec.Vec.with_capacity moulin_core.field.Fq convert.BASE
  convert.dq_loop { start := 0#usize, «end» := convert.BASE } sums shift out

/-- [moulin_unaided::convert::claims]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.claims_loop0.body
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) (masks : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some i =>
    let i1 ← i / masks
    let j ← moulin_mpc.mac.KEYS * i1
    let k ← i % masks
    if k < convert.BASE
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I16 1280#usize)) weights j
      let i2 ← Array.index_usize a k
      let i3 ← lift (IScalar.cast .I64 i2)
      let i4 ← j + 1#usize
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I16 1280#usize)) weights i4
      let i5 ← Array.index_usize a1 k
      let i6 ← lift (IScalar.cast .I64 i5)
      let i7 ← j + 2#usize
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I16 1280#usize)) weights i7
      let i8 ← Array.index_usize a2 k
      let i9 ← lift (IScalar.cast .I64 i8)
      let i10 ← Array.index_usize (Array.make 3#usize [ i3, i6, i9 ]) 0#usize
      let f ← moulin_core.field.Fp.from_i64 i10
      let i11 ← Array.index_usize (Array.make 3#usize [ i3, i6, i9 ]) 1#usize
      let f1 ← moulin_core.field.Fp.from_i64 i11
      let i12 ← Array.index_usize (Array.make 3#usize [ i3, i6, i9 ]) 2#usize
      let f2 ← moulin_core.field.Fp.from_i64 i12
      let factors1 ←
        alloc.vec.Vec.push factors (Array.make 3#usize [ f, f1, f2 ] : Array
          moulin_core.field.Fp 3#usize)
      ok (cont (iter1, factors1))
    else
      let i2 ← k - convert.BASE
      let f ← moulin_mpc.mac.power i2
      let factors1 ← alloc.vec.Vec.push factors f
      ok (cont (iter1, factors1))

/-- [moulin_unaided::convert::claims]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.claims_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) (masks : Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, factors1) => convert.claims_loop0.body weights masks iter1
      factors1)
    (iter, factors)

/-- [moulin_unaided::convert::claims]: loop body 1:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.claims_loop1.body
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (sums : Slice moulin_core.field.Fp) (shift : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (constants : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constants)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        1280#usize)) weights j
    let f ←
      convert.dot moulin_core.field.Fp.Insts.Moulin_coreFieldScalar a shift
    let i ← convert.BASE + j
    let f1 ← Slice.index_usize sums i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let i1 ← j / moulin_mpc.mac.KEYS
    let (f3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) constants i1
    let i2 ← j % moulin_mpc.mac.KEYS
    let a1 ← Array.update f3 i2 f2
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [moulin_unaided::convert::claims]: loop 1:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.claims_loop1
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (sums : Slice moulin_core.field.Fp) (shift : Slice moulin_core.field.Fp)
  (constants : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, constants1) => convert.claims_loop1.body weights sums shift
      iter1 constants1)
    (iter, constants)

/-- [moulin_unaided::convert::claims]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.claims
  (rows : moulin_mpc.mac.Rows)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (sums : Slice moulin_core.field.Fp) (shift : Slice moulin_core.field.Fp) :
  Result moulin_mpc.mac.Opening
  := do
  let count ← moulin_mpc.mac.Rows.rows rows
  let masks ← convert.BASE + moulin_mpc.mac.KEYS
  let i ← count * masks
  let factors := alloc.vec.Vec.with_capacity moulin_core.field.F3 i
  let constants ←
    alloc.vec.from_elem moulin_core.field.F3.Insts.CoreCloneClone
      moulin_core.field.F3.ZERO count
  let i1 ← count * masks
  let factors1 ←
    convert.claims_loop0 { start := 0#usize, «end» := i1 } weights masks
      factors
  let constants1 ←
    convert.claims_loop1 { start := 0#usize, «end» := convert.CHECKS } weights
      sums shift constants
  let s := alloc.vec.Vec.deref constants1
  moulin_mpc.mac.Rows.combine rows factors1 s

/-- [moulin_unaided::convert::listed]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.listed_loop.body
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (dealt : Slice moulin_core.field.Fq) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        1280#usize)) weights l
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice moulin_core.field.Fq)
        dealt { «end» := convert.BASE }
    let f ← convert.dot moulin_core.field.Fq.Insts.Moulin_coreFieldScalar a s
    let i ← convert.BASE + l
    let f1 ← Slice.index_usize dealt i
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1))

/-- [moulin_unaided::convert::listed]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.listed_loop
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (dealt : Slice moulin_core.field.Fq)
  (out : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, out1) => convert.listed_loop.body weights dealt iter1 out1)
    (iter, out)

/-- [moulin_unaided::convert::listed]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.listed
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (dealt : Slice moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  let out := alloc.vec.Vec.with_capacity moulin_core.field.Fq convert.CHECKS
  convert.listed_loop { start := 0#usize, «end» := convert.CHECKS } weights
    dealt out

/-- [moulin_unaided::convert::low_degree]: loop body 1:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.low_degree_loop0_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (points : alloc.vec.Vec F) (lists : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (next : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some i =>
    let i1 ← i + lists
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) points i1
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) points i
    let t2 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub t t1
    let next1 ← alloc.vec.Vec.push next t2
    ok (cont (iter1, next1))

/-- [moulin_unaided::convert::low_degree]: loop 1:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.low_degree_loop0_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec F)
  (lists : Std.Usize) (next : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, next1) => convert.low_degree_loop0_loop0.body
      moulin_corefieldScalarInst points lists iter1 next1)
    (iter, next)

/-- [moulin_unaided::convert::low_degree]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.low_degree_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (lists : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some _ =>
    let i := alloc.vec.Vec.len points
    let i1 ← i - lists
    let next := alloc.vec.Vec.with_capacity F i1
    let i2 := alloc.vec.Vec.len points
    let i3 ← i2 - lists
    let next1 ←
      convert.low_degree_loop0_loop0 moulin_corefieldScalarInst
        { start := 0#usize, «end» := i3 } points lists next
    ok (cont (iter1, next1))

/-- [moulin_unaided::convert::low_degree]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.low_degree_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec F)
  (lists : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, points1) => convert.low_degree_loop0.body
      moulin_corefieldScalarInst lists iter1 points1)
    (iter, points)

/-- [moulin_unaided::convert::low_degree]: loop body 2:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.low_degree_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (points : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (zero : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done zero)
  | some i =>
    if zero
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) points i
      let t1 ← moulin_corefieldScalarInst.ZERO
      let zero1 ← moulin_corefieldScalarInst.corecmpPartialEqInst.eq t t1
      ok (cont (iter1, zero1))
    else ok (cont (iter1, false))

/-- [moulin_unaided::convert::low_degree]: loop 2:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.low_degree_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec F)
  (zero : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, zero1) => convert.low_degree_loop1.body
      moulin_corefieldScalarInst points iter1 zero1)
    (iter, zero)

/-- [moulin_unaided::convert::low_degree]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.low_degree
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (points : alloc.vec.Vec F) (lists : Std.Usize) (t : Std.Usize) :
  Result Bool
  := do
  let points1 ←
    convert.low_degree_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := t } points lists
  let i := alloc.vec.Vec.len points1
  convert.low_degree_loop1 moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } points1 true

/-- [moulin_unaided::convert::test]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.test_loop.body
  (opened : Slice moulin_core.field.Fp)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (dq : Slice moulin_core.field.Fq) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some l =>
    let f ← Slice.index_usize opened l
    let i ← moulin_core.field.Fp.centred f
    let f1 ← moulin_core.field.Fq.from_i64 i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        1280#usize)) weights l
    let f2 ← convert.dot moulin_core.field.Fq.Insts.Moulin_coreFieldScalar a dq
    let f3 ← moulin_core.field.Fq.Insts.CoreOpsArithSubFqFq.sub f1 f2
    let points1 ← alloc.vec.Vec.push points f3
    ok (cont (iter1, points1))

/-- [moulin_unaided::convert::test]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.test_loop
  (iter : core.ops.range.Range Std.Usize) (opened : Slice moulin_core.field.Fp)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (dq : Slice moulin_core.field.Fq)
  (points : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, points1) => convert.test_loop.body opened weights dq iter1
      points1)
    (iter, points)

/-- [moulin_unaided::convert::test]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.test
  (opened : Slice moulin_core.field.Fp)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (dq : Slice moulin_core.field.Fq) (listed : Slice moulin_core.field.Fq)
  (t : Std.Usize) :
  Result (core.result.Result Unit moulin_mpc.error.Abort)
  := do
  let i := Slice.len listed
  let i1 ← convert.CHECKS + i
  let points := alloc.vec.Vec.with_capacity moulin_core.field.Fq i1
  let points1 ←
    convert.test_loop { start := 0#usize, «end» := convert.CHECKS } opened
      weights dq points
  let points2 ←
    alloc.vec.Vec.extend_from_slice moulin_core.field.Fq.Insts.CoreCloneClone
      points1 listed
  let b ←
    convert.low_degree moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
      points2 convert.CHECKS t
  moulin_mpc.error.check moulin_mpc.error.Abort.DegreeModQ b

/-- [moulin_unaided::convert::shifted]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.shifted_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (dealt : Slice F) (shift : Slice F) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize dealt i
    let t1 ← Slice.index_usize shift i
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out t2
    ok (cont (iter1, out1))

/-- [moulin_unaided::convert::shifted]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.shifted_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (dealt : Slice F) (shift : Slice F)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => convert.shifted_loop.body moulin_corefieldScalarInst
      dealt shift iter1 out1)
    (iter, out)

/-- [moulin_unaided::convert::shifted]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.shifted
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (dealt : Slice F) (shift : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len shift
  let v := alloc.vec.Vec.with_capacity F i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i1 := Slice.len shift
  convert.shifted_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } dealt shift out

/-- [moulin_unaided::convert::horner]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.horner_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (coefficients : Slice F) (x : F) (iter : core.ops.range.Range Std.Usize)
  (point : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some i =>
    let t ← Slice.index_usize point i
    let t1 ← Slice.index_usize coefficients i
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let t3 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t2 x
    let s ← Slice.update point i t3
    ok (cont (iter1, s))

/-- [moulin_unaided::convert::horner]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.horner_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (point : Slice F)
  (coefficients : Slice F) (x : F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, point1) => convert.horner_loop.body moulin_corefieldScalarInst
      coefficients x iter1 point1)
    (iter, point)

/-- [moulin_unaided::convert::horner]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.horner
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (point : Slice F) (coefficients : Slice F) (x : F) :
  Result (Slice F)
  := do
  let i := Slice.len point
  convert.horner_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } point coefficients x

/-- [moulin_unaided::convert::next_degree]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.next_degree_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (coefficients : moulin_core.secret.Secret (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize)
  (points : Slice (moulin_core.secret.Secret (alloc.vec.Vec F))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (moulin_core.secret.Secret (alloc.vec.Vec F)))) (Slice
    (moulin_core.secret.Secret (alloc.vec.Vec F))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some j =>
    let (s, index_mut_back) ← Slice.index_mut_usize points j
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) s
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) coefficients
    let s2 := alloc.vec.Vec.deref v1
    let i ← lift (UScalar.hcast .I64 j)
    let i1 ← i + 1#i64
    let t ← moulin_corefieldScalarInst.small i1
    let s3 ← convert.horner moulin_corefieldScalarInst s1 s2 t
    let v2 := deref_mut_back1 s3
    let s4 := deref_mut_back v2
    let s5 := index_mut_back s4
    ok (cont (iter1, s5))

/-- [moulin_unaided::convert::next_degree]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.next_degree_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (points : Slice (moulin_core.secret.Secret (alloc.vec.Vec F)))
  (coefficients : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (Slice (moulin_core.secret.Secret (alloc.vec.Vec F)))
  := do
  loop
    (fun (iter1, points1) => convert.next_degree_loop.body
      moulin_corefieldScalarInst coefficients iter1 points1)
    (iter, points)

/-- [moulin_unaided::convert::next_degree]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.next_degree
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (points : Slice (moulin_core.secret.Secret (alloc.vec.Vec F)))
  (count : Std.Usize) (stream : moulin_core.hash.Stream) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (Slice
    (moulin_core.secret.Secret (alloc.vec.Vec F))) × moulin_core.hash.Stream)
  := do
  let (r, stream1) ←
    moulin_mpc.hash.uniform moulin_corefieldScalarInst stream count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len points
    let points1 ←
      convert.next_degree_loop moulin_corefieldScalarInst
        { start := 0#usize, «end» := i } points val
    ok (core.result.Result.Ok (), points1, stream1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, points, stream1)

/-- [moulin_unaided::convert::share_out]: loop body 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.share_out_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : Slice F) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec F))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec F)))) (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec F))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some _ =>
    let i := Slice.len values
    let t ← moulin_corefieldScalarInst.ZERO
    let v ←
      alloc.vec.from_elem
        moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst t i
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
    let points1 ← alloc.vec.Vec.push points s
    ok (cont (iter1, points1))

/-- [moulin_unaided::convert::share_out]: loop 0:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.share_out_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (points : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec F))) :
  Result (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec F)))
  := do
  loop
    (fun (iter1, points1) => convert.share_out_loop0.body
      moulin_corefieldScalarInst values iter1 points1)
    (iter, points)

/-- [moulin_unaided::convert::share_out]: loop body 1:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.share_out_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : Slice F) (iter : core.ops.range.Range Std.Usize)
  (stream : moulin_core.hash.Stream)
  (points : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec F)))
  (drawn : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec F))) × Bool) (moulin_core.hash.Stream × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec F))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, points, drawn))
  | some _ =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut points)
    let i := Slice.len values
    let (r, s1, stream1) ←
      convert.next_degree moulin_corefieldScalarInst s i stream
    let b ← core.result.Result.is_ok r
    let points1 := deref_mut_back s1
    ok (cont (iter1, stream1, points1, drawn && b))

/-- [moulin_unaided::convert::share_out]: loop 1:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.share_out_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (stream : moulin_core.hash.Stream)
  (points : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec F)))
  (drawn : Bool) :
  Result (moulin_core.hash.Stream × (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec F))) × Bool)
  := do
  loop
    (fun (iter1, stream1, points1, drawn1) => convert.share_out_loop1.body
      moulin_corefieldScalarInst values iter1 stream1 points1 drawn1)
    (iter, stream, points, drawn)

/-- [moulin_unaided::convert::share_out]: loop body 2:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.convert.share_out_loop2.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : Slice F) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec F))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec F)))) (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec F))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some j =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec F))) points j
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) s
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let t ← moulin_corefieldScalarInst.small 1#i64
    let s2 ← convert.horner moulin_corefieldScalarInst s1 values t
    let v1 := deref_mut_back1 s2
    let s3 := deref_mut_back v1
    let points1 := index_mut_back s3
    ok (cont (iter1, points1))

/-- [moulin_unaided::convert::share_out]: loop 2:
    Source: 'moulin/unaided/src/convert.rs' -/
@[rust_loop]
def _root_.moulin_unaided.convert.share_out_loop2
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (points : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec F))) :
  Result (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec F)))
  := do
  loop
    (fun (iter1, points1) => convert.share_out_loop2.body
      moulin_corefieldScalarInst values iter1 points1)
    (iter, points)

/-- [moulin_unaided::convert::share_out]:
    Source: 'moulin/unaided/src/convert.rs' -/
def _root_.moulin_unaided.convert.share_out
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : Slice F) (t : Std.Usize) (n : Std.Usize)
  (stream : moulin_core.hash.Stream) :
  Result ((core.result.Result (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec F))) moulin_mpc.error.Abort) × moulin_core.hash.Stream)
  := do
  let points :=
    alloc.vec.Vec.with_capacity (moulin_core.secret.Secret (alloc.vec.Vec F)) n
  let points1 ←
    convert.share_out_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := n } values points
  let (stream1, points2, drawn) ←
    convert.share_out_loop1 moulin_corefieldScalarInst
      { start := 1#usize, «end» := t } values stream points1 true
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Draw drawn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let points3 ←
      convert.share_out_loop2 moulin_corefieldScalarInst
        { start := 0#usize, «end» := n } values points2
    ok (core.result.Result.Ok points3, stream1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec F)))
        (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, stream1)

end moulin_unaided
