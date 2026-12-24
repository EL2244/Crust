-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::hash::{impl moulin_mpc::hash::Words for moulin_core::hash::Four}::four]:
    Source: 'moulin/mpc/src/hash.rs' -/
def _root_.moulin_mpc.moulin_core.hash.Four.Insts.Moulin_mpcHashWords.four
  (self : moulin_core.hash.Four) :
  Result ((Array Std.U64 4#usize) × moulin_core.hash.Four)
  := do
  let out := Array.repeat 4#usize 0#u64
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (self1, s1) ← moulin_core.hash.Four.words self s
  let out1 := to_slice_mut_back s1
  ok (out1, self1)

/-- [moulin_mpc::hash::candidate]: loop body 0:
    Source: 'moulin/mpc/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.hash.candidate_loop.body
  (bytes : moulin_core.secret.Secret (Array Std.U8 8#usize))
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 8#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 8#usize * i
    let i4 ← i2 <<< i3
    let x1 ← lift (x ||| i4)
    ok (cont (iter1, x1))

/-- [moulin_mpc::hash::candidate]: loop 0:
    Source: 'moulin/mpc/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_mpc.hash.candidate_loop
  (iter : core.ops.range.Range Std.Usize)
  (bytes : moulin_core.secret.Secret (Array Std.U8 8#usize)) (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => hash.candidate_loop.body bytes iter1 x1)
    (iter, x)

/-- [moulin_mpc::hash::candidate]:
    Source: 'moulin/mpc/src/hash.rs' -/
def _root_.moulin_mpc.hash.candidate
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (stream : moulin_core.hash.Stream) :
  Result (Std.U64 × moulin_core.hash.Stream)
  := do
  let a := Array.repeat 8#usize 0#u8
  let bytes ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 8#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 8#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let i ← moulin_corefieldScalarInst.BITS
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 + 7#usize
  let i3 ← i2 / 8#usize
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1 { «end» := i3 }
  let (stream1, s1) ← moulin_core.hash.Stream.fill stream s
  let a2 := index_mut_back s1
  let bytes1 := deref_mut_back a2
  let x ←
    hash.candidate_loop { start := 0#usize, «end» := 8#usize } bytes1 0#u64
  let i4 ← moulin_corefieldScalarInst.BITS
  let i5 ← 64#u32 - i4
  let i6 ← core.num.U64.MAX >>> i5
  let i7 ← lift (x &&& i6)
  ok (i7, stream1)

/-- [moulin_mpc::hash::uniform]: loop body 0:
    Source: 'moulin/mpc/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.hash.uniform_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (count : Std.Usize) (stream : moulin_core.hash.Stream)
  (values : moulin_core.secret.Secret (alloc.vec.Vec F)) (room : Std.Usize) :
  Result (ControlFlow (moulin_core.hash.Stream × (moulin_core.secret.Secret
    (alloc.vec.Vec F)) × Std.Usize) (moulin_core.hash.Stream ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) values
  let i := alloc.vec.Vec.len v
  if i < count
  then
    if room > 0#usize
    then
      let (x, stream1) ← hash.candidate moulin_corefieldScalarInst stream
      let i1 ← moulin_corefieldScalarInst.MODULUS
      let b ← ct.open core.core.marker.CopyBool (x < i1)
      let values1 ←
        if b
        then
          do
          let t ← moulin_corefieldScalarInst.reduce x
          moulin_core.secret.SecretVec.push
            moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst values t
        else ok values
      let room1 ← room - 1#usize
      ok (cont (stream1, values1, room1))
    else ok (done (stream, values))
  else ok (done (stream, values))

/-- [moulin_mpc::hash::uniform]: loop 0:
    Source: 'moulin/mpc/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_mpc.hash.uniform_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (stream : moulin_core.hash.Stream) (count : Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec F)) (room : Std.Usize) :
  Result (moulin_core.hash.Stream × (moulin_core.secret.Secret (alloc.vec.Vec
    F)))
  := do
  loop
    (fun (stream1, values1, room1) => hash.uniform_loop.body
      moulin_corefieldScalarInst count stream1 values1 room1)
    (stream, values, room)

/-- [moulin_mpc::hash::uniform]:
    Source: 'moulin/mpc/src/hash.rs' -/
def _root_.moulin_mpc.hash.uniform
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (stream : moulin_core.hash.Stream) (count : Std.Usize) :
  Result ((core.result.Result (moulin_core.secret.Secret (alloc.vec.Vec F))
    error.Abort) × moulin_core.hash.Stream)
  := do
  let v := alloc.vec.Vec.with_capacity F count
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i ← 2#usize * count
  let room ← i + 1024#usize
  let (stream1, values1) ←
    hash.uniform_loop moulin_corefieldScalarInst stream count values room
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) values1
  let i1 := alloc.vec.Vec.len v1
  let r ← error.check error.Abort.Draw (i1 = count)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok values1, stream1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_core.secret.Secret (alloc.vec.Vec F)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, stream1)

/-- Trait implementation: [moulin_mpc::hash::{impl moulin_mpc::hash::Words for moulin_core::hash::Four}]
    Source: 'moulin/mpc/src/hash.rs' -/
@[reducible]
def _root_.moulin_mpc.moulin_core.hash.Four.Insts.Moulin_mpcHashWords : hash.Words
  moulin_core.hash.Four := {
  four := moulin_core.hash.Four.Insts.Moulin_mpcHashWords.four
}

end moulin_mpc
