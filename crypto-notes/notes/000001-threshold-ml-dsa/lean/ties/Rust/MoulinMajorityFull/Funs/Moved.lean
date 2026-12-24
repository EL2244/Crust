-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.Moved
import Rust.MoulinMajorityFull.Types.Prep
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::moved::summed]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.summed
  (counts : Array Std.Usize 2#usize) : Result (alloc.vec.Vec wire.Field) := do
  let i ← Array.index_usize counts 0#usize
  let v ← wire.Vector.values i
  let i1 ← Array.index_usize counts 1#usize
  let v1 ← wire.Vector.values_q i1
  let f ← wire.Field.new wire.Route.Summed (Array.make 2#usize [ v, v1 ])
  let f1 ← wire.Field.between f quorum.Side.Old quorum.Side.All
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::moved::sums]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.sums
  {R : Type} (prepRunningInst : prep.Running R) (role : R)
  (counts : Array Std.Usize 2#usize) (entry : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec
    field.Fq)) End) × R)
  := do
  let v ← moved.summed counts
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ entry ] : Array
      (alloc.vec.Vec Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (r, role1) ← prepRunningInst.carry role v ret
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let common ← link.received.Received.common val 0#usize
    let i ← Array.index_usize counts 0#usize
    let v1 ← wire.Vector.values i
    let n ← wire.Vector.len v1
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) common
        { «end» := n }
    let v2 ← wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) common
        { start := n }
    let v3 ← wire.read_values field.Fq.Insts.Moulin_majority_fullFieldScalar s1
    ok (core.result.Result.Ok (v2, v3), role1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fq))
        (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::moved::rho]: loop body 1:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.rho_loop0_loop0.body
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
    let i3 ← field.P
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i2 * i4
    let carry1 ← carry + i5
    let i6 ← lift (UScalar.cast .U8 carry1)
    let a ← Array.update bytes i i6
    let carry2 ← carry1 >>> 8#i32
    ok (cont (iter1, a, carry2))

/-- [moulin_majority_full::moved::rho]: loop 1:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.rho_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 32#usize)
  (carry : Std.U128) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, bytes1, carry1) => moved.rho_loop0_loop0.body iter1 bytes1
      carry1)
    (iter, bytes, carry)

/-- [moulin_majority_full::moved::rho]: loop body 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.rho_loop0.body
  (omega : Slice field.Fp) (bytes : Array Std.U8 32#usize) (d : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 32#usize) × Std.Usize) (Array Std.U8
    32#usize))
  := do
  if d > 0#usize
  then
    let d1 ← d - 1#usize
    let f ← Slice.index_usize omega d1
    let i ← field.Fp.value f
    let carry ← lift (UScalar.cast .U128 i)
    let bytes1 ←
      moved.rho_loop0_loop0 { start := 0#usize, «end» := 32#usize } bytes carry
    ok (cont (bytes1, d1))
  else ok (done bytes)

/-- [moulin_majority_full::moved::rho]: loop 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.rho_loop0
  (omega : Slice field.Fp) (bytes : Array Std.U8 32#usize) (d : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (bytes1, d1) => moved.rho_loop0.body omega bytes1 d1)
    (bytes, d)

/-- [moulin_majority_full::moved::rho]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.rho (omega : Slice field.Fp) : Result (Array Std.U8 32#usize) := do
  let bytes := Array.repeat 32#usize 0#u8
  moved.rho_loop0 omega bytes 10#usize

/-- [moulin_majority_full::moved::OMEGA]
    Source: 'moulin/majority-full/src/moved.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.moved.OMEGA : Std.Usize := 12#usize

/-- [moulin_majority_full::moved::CHECKS]
    Source: 'moulin/majority-full/src/moved.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.moved.CHECKS : Std.Usize := 21#usize

/-- [moulin_majority_full::moved::BASE]
    Source: 'moulin/majority-full/src/moved.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.moved.BASE : Std.Usize := 1280#usize

/-- [moulin_majority_full::moved::weights]: loop body 1:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.weights_loop0_loop0.body
  (bytes : Array Std.U8 1280#usize) (iter : core.ops.range.Range Std.Usize)
  (vector : Array Std.I16 1280#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    1280#usize)) (Array Std.I16 1280#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vector)
  | some i =>
    let i1 ← Array.index_usize bytes i
    let i2 ← lift (UScalar.hcast .I16 i1)
    let i3 ← i2 - 128#i16
    let a ← Array.update vector i i3
    ok (cont (iter1, a))

/-- [moulin_majority_full::moved::weights]: loop 1:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.weights_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 1280#usize)
  (vector : Array Std.I16 1280#usize) :
  Result (Array Std.I16 1280#usize)
  := do
  loop
    (fun (iter1, vector1) => moved.weights_loop0_loop0.body bytes iter1
      vector1)
    (iter, vector)

/-- [moulin_majority_full::moved::weights]: loop body 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.weights_loop0.body
  (rid : Array Std.U8 64#usize) (omega : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.U16)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec (Array
    Std.I16 1280#usize))) (alloc.vec.Vec (Array Std.I16 1280#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done weights)
  | some l =>
    let s ← lift (Array.to_slice rid)
    let s1 := alloc.vec.Vec.deref omega
    let a ← lift (core.num.U16.to_le_bytes l)
    let s2 ← lift (Array.to_slice a)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let s4 ← hash.g (Rust.toStr "tie") s3
    let (bytes, _) ← hash.Stream.bytes 1280#usize s4
    let vector := Array.repeat 1280#usize 0#i16
    let vector1 ←
      moved.weights_loop0_loop0 { start := 0#usize, «end» := moved.BASE } bytes
        vector
    let weights1 ← alloc.vec.Vec.push weights vector1
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::moved::weights]: loop 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.weights_loop0
  (iter : core.ops.range.Range Std.U16) (rid : Array Std.U8 64#usize)
  (omega : alloc.vec.Vec Std.U8)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) :
  Result (alloc.vec.Vec (Array Std.I16 1280#usize))
  := do
  loop
    (fun (iter1, weights1) => moved.weights_loop0.body rid omega iter1
      weights1)
    (iter, weights)

/-- [moulin_majority_full::moved::weights]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.weights
  (rid : Array Std.U8 64#usize) (omega : Slice field.Fp) :
  Result (alloc.vec.Vec (Array Std.I16 1280#usize))
  := do
  let left_val := Slice.len omega
  if left_val = moved.OMEGA
  then
    let omega1 ←
      wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar omega
    let weights :=
      alloc.vec.Vec.with_capacity (Array Std.I16 1280#usize) moved.CHECKS
    let i ← lift (UScalar.cast .U16 moved.CHECKS)
    moved.weights_loop0 { start := 0#u16, «end» := i } rid omega1 weights
  else
    let _ ←
      core.fmt.Arguments.from_str (Rust.toStr "the late seed has twelve values")
    fail panic

/-- [moulin_majority_full::moved::narrow]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.narrow (x : field.Fp) : Result field.Fq := do
  let i ← field.Fp.centred x
  field.Fq.from_i64 i

/-- [moulin_majority_full::moved::{moulin_majority_full::moved::Moved}::new]: loop body 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.Moved.new_loop.body
  (sums : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (dq : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dq)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) sums
        i
    let f1 ← moved.narrow f
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fq)
        dq i
    let dq1 := index_mut_back f1
    ok (cont (iter1, dq1))

/-- [moulin_majority_full::moved::{moulin_majority_full::moved::Moved}::new]: loop 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.Moved.new_loop
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec field.Fp)
  (dq : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, dq1) => moved.Moved.new_loop.body sums iter1 dq1)
    (iter, dq)

/-- [moulin_majority_full::moved::{moulin_majority_full::moved::Moved}::new]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.Moved.new
  (p : ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fq))) :
  Result moved.Moved
  := do
  let (sums, dw) := p
  let dq ←
    alloc.vec.from_elem field.Fq.Insts.CoreCloneClone field.Fq.ZERO moved.BASE
  let dq1 ←
    moved.Moved.new_loop { start := 0#usize, «end» := moved.BASE } sums dq
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.Fp) sums { start := moved.BASE }
  let v ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s
  ok { dq := dq1, db := v, dw }

/-- [moulin_majority_full::moved::WIDE]
    Source: 'moulin/majority-full/src/moved.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.moved.WIDE : Result Std.Usize := moved.BASE + moved.CHECKS

/-- [moulin_majority_full::moved::rows]: loop body 1:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.rows_loop0_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (small : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        1280#usize)) weights l
    let i1 ← Array.index_usize a i
    let i2 ← core.convert.IntoFrom.into core.convert.FromI64I16 i1
    let t ← fieldScalarInst.small i2
    let small1 ← alloc.vec.Vec.push small t
    ok (cont (iter1, small1))

/-- [moulin_majority_full::moved::rows]: loop 1:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.rows_loop0_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (small : alloc.vec.Vec F) (l : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, small1) => moved.rows_loop0_loop0.body fieldScalarInst weights
      l iter1 small1)
    (iter, small)

/-- [moulin_majority_full::moved::rows]: loop body 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.rows_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) (masks : Slice F)
  (x : Slice F) (iter : core.ops.range.Range Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec F)) (small : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F)) × (alloc.vec.Vec F)) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some l =>
    let small1 ← alloc.vec.Vec.truncate Global small 0#usize
    let small2 ←
      moved.rows_loop0_loop0 fieldScalarInst
        { start := 0#usize, «end» := moved.BASE } weights small1 l
    let s := alloc.vec.Vec.deref small2
    let t ← fieldScalarInst.dot s x
    let t1 ← Slice.index_usize masks l
    let t2 ← fieldScalarInst.coreopsarithAddInst.add t t1
    let rows1 ←
      secret.SecretVec.push fieldScalarInst.zeroizeDefaultIsZeroesInst rows t2
    ok (cont (iter1, rows1, small2))

/-- [moulin_majority_full::moved::rows]: loop 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.rows_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) (masks : Slice F)
  (x : Slice F) (rows : secret.Secret (alloc.vec.Vec F))
  (small : alloc.vec.Vec F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1, small1) => moved.rows_loop0.body fieldScalarInst
      weights masks x iter1 rows1 small1)
    (iter, rows, small)

/-- [moulin_majority_full::moved::rows]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.rows
  {F : Type} (fieldScalarInst : field.Scalar F)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) (x : Slice F)
  (masks : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let i := alloc.vec.Vec.len weights
  let i1 := Slice.len masks
  let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let x1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      F) x { «end» := moved.BASE }
  let v := alloc.vec.Vec.with_capacity F count
  let rows ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let small := alloc.vec.Vec.with_capacity F moved.BASE
  moved.rows_loop0 fieldScalarInst { start := 0#usize, «end» := count } weights
    masks x1 rows small

/-- [moulin_majority_full::moved::{moulin_majority_full::moved::Moved}::test]: loop body 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.Moved.test_loop.body
  (v : alloc.vec.Vec field.Fp) (y : Slice field.Fp) (yq : Slice field.Fq)
  (moved1 : secret.Secret (alloc.vec.Vec field.Fq))
  (hidden : secret.Secret (alloc.vec.Vec field.Fq))
  (iter : core.ops.range.Range Std.Usize) (holds1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds1)
  | some l =>
    if holds1
    then
      let f ← Slice.index_usize y l
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v
          l
      let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
      let f3 ← moved.narrow f2
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) moved1
      let f4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fq) v1
          l
      let f5 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f3 f4
      let f6 ← Slice.index_usize yq l
      let v2 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) hidden
      let f7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fq) v2
          l
      let f8 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f6 f7
      let holds2 ← field.Fq.Insts.CoreCmpPartialEqFq.eq f5 f8
      ok (cont (iter1, holds2))
    else ok (cont (iter1, false))

/-- [moulin_majority_full::moved::{moulin_majority_full::moved::Moved}::test]: loop 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.Moved.test_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fp)
  (y : Slice field.Fp) (yq : Slice field.Fq)
  (moved1 : secret.Secret (alloc.vec.Vec field.Fq))
  (hidden : secret.Secret (alloc.vec.Vec field.Fq)) (holds1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds2) => moved.Moved.test_loop.body v y yq moved1 hidden
      iter1 holds2)
    (iter, holds1)

/-- [moulin_majority_full::moved::{moulin_majority_full::moved::Moved}::test]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.Moved.test
  (self : moved.Moved) (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (y : Slice field.Fp) (yq : Slice field.Fq) :
  Result (core.result.Result Unit End)
  := do
  let s := alloc.vec.Vec.deref self.dq
  let a := Array.repeat 21#usize field.Fq.ZERO
  let s1 ← lift (Array.to_slice a)
  let moved1 ←
    moved.rows field.Fq.Insts.Moulin_majority_fullFieldScalar weights s s1
  let s2 := alloc.vec.Vec.deref self.dw
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.Fq) self.dw { start := moved.BASE }
  let hidden ←
    moved.rows field.Fq.Insts.Moulin_majority_fullFieldScalar weights s2 s3
  let holds1 ←
    moved.Moved.test_loop { start := 0#usize, «end» := moved.CHECKS } 
      self.db y yq moved1 hidden true
  check Test.SharesModQ holds1

/-- [moulin_majority_full::moved::padded]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.padded
  {F : Type} (fieldScalarInst : field.Scalar F) (link1 : link.Link)
  (values : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let (v, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) values
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← link.Link.pad fieldScalarInst link1 s
  let v1 := deref_mut_back1 s1
  let values1 := deref_mut_back v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) values1
  let s2 := alloc.vec.Vec.deref v2
  let v3 ← wire.write_values fieldScalarInst s2
  secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
    U8.Insts.ZeroizeDefaultIsZeroes) v3

/-- [moulin_majority_full::moved::entry]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.entry
  (link1 : link.Link) (x : secret.Secret (alloc.vec.Vec field.Fp))
  (y : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let entry ←
    moved.padded field.Fp.Insts.Moulin_majority_fullFieldScalar link1 x
  let s ← moved.padded field.Fq.Insts.Moulin_majority_fullFieldScalar link1 y
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v
  secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes entry s1

/-- [moulin_majority_full::moved::of_wide]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.of_wide
  {F : Type} (fieldScalarInst : field.Scalar F) (w : Std.I128) : Result F := do
  let i ← 1#u64 <<< 62#i32
  let i1 ← fieldScalarInst.MODULUS
  let i2 ← i / i1
  let i3 ← fieldScalarInst.MODULUS
  let offset ← i2 * i3
  let i4 ← lift (IScalar.hcast .U64 w)
  let i5 ← lift (core.num.U64.wrapping_add offset i4)
  fieldScalarInst.reduce i5

/-- [moulin_majority_full::moved::hidden_entry]: loop body 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.hidden_entry_loop0.body
  (s1 : Slice field.Fp) (wide : Slice Std.I128) (p : field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let f ← Slice.index_usize s1 i
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul p f
    let i1 ← Slice.index_usize wide i
    let f2 ← moved.of_wide field.Fp.Insts.Moulin_majority_fullFieldScalar i1
    let f3 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f2
    let x1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes x f3
    ok (cont (iter1, x1))

/-- [moulin_majority_full::moved::hidden_entry]: loop 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.hidden_entry_loop0
  (iter : core.ops.range.Range Std.Usize) (s1 : Slice field.Fp)
  (wide : Slice Std.I128) (p : field.Fp)
  (x : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, x1) => moved.hidden_entry_loop0.body s1 wide p iter1 x1)
    (iter, x)

/-- [moulin_majority_full::moved::hidden_entry]: loop body 1:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.hidden_entry_loop1.body
  (s1 : Slice field.Fp) (mb : Slice field.Fp) (wide : Slice Std.I128)
  (p : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 := Slice.len s1
    let i2 ← i - i1
    let f ← Slice.index_usize mb i2
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul p f
    let i3 ← Slice.index_usize wide i
    let f2 ← moved.of_wide field.Fp.Insts.Moulin_majority_fullFieldScalar i3
    let f3 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f2
    let x1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes x f3
    ok (cont (iter1, x1))

/-- [moulin_majority_full::moved::hidden_entry]: loop 1:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.hidden_entry_loop1
  (iter : core.ops.range.Range Std.Usize) (s1 : Slice field.Fp)
  (mb : Slice field.Fp) (wide : Slice Std.I128) (p : field.Fp)
  (x : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, x1) => moved.hidden_entry_loop1.body s1 mb wide p iter1 x1)
    (iter, x)

/-- [moulin_majority_full::moved::hidden_entry]: loop body 2:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.hidden_entry_loop2.body
  (mq : Slice field.Fq) (wide : Slice Std.I128) (q : field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (y : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fq))) (secret.Secret (alloc.vec.Vec field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let i1 ← Slice.index_usize wide i
    let f ← moved.of_wide field.Fq.Insts.Moulin_majority_fullFieldScalar i1
    let f1 ← Slice.index_usize mq i
    let f2 ← field.Fq.Insts.CoreOpsArithMulFqFq.mul q f1
    let f3 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f f2
    let y1 ← secret.SecretVec.push field.Fq.Insts.ZeroizeDefaultIsZeroes y f3
    ok (cont (iter1, y1))

/-- [moulin_majority_full::moved::hidden_entry]: loop 2:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.hidden_entry_loop2
  (iter : core.ops.range.Range Std.Usize) (mq : Slice field.Fq)
  (wide : Slice Std.I128) (q : field.Fq)
  (y : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  loop
    (fun (iter1, y1) => moved.hidden_entry_loop2.body mq wide q iter1 y1)
    (iter, y)

/-- [moulin_majority_full::moved::hidden_entry]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.hidden_entry
  (link1 : link.Link) (s1 : Slice field.Fp) (mb : Slice field.Fp)
  (mq : Slice field.Fq) (wide : Slice Std.I128) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let p ←
    quorum.Quorum.weight field.Fp.Insts.Moulin_majority_fullFieldScalar q
      quorum.Side.Dealers link1.place
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let q2 ←
    quorum.Quorum.weight field.Fq.Insts.Moulin_majority_fullFieldScalar q1
      quorum.Side.Dealers link1.place
  let i ← moved.WIDE
  let v := alloc.vec.Vec.with_capacity field.Fp i
  let x ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← moved.WIDE
  let v1 := alloc.vec.Vec.with_capacity field.Fq i1
  let y ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v1
  let i2 := Slice.len s1
  let x1 ←
    moved.hidden_entry_loop0 { start := 0#usize, «end» := i2 } s1 wide p x
  let i3 := Slice.len s1
  let i4 ← moved.WIDE
  let x2 ←
    moved.hidden_entry_loop1 { start := i3, «end» := i4 } s1 mb wide p x1
  let i5 ← moved.WIDE
  let y1 ←
    moved.hidden_entry_loop2 { start := 0#usize, «end» := i5 } mq wide q2 y
  moved.entry link1 x2 y1

/-- [moulin_majority_full::moved::hidden]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.hidden
  (link1 : link.Link) (s1 : Slice field.Fp) (mb : Slice field.Fp)
  (mq : Slice field.Fq) (wide : secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len s1
  let i1 := Slice.len mb
  let i2 ← i + i1
  let i3 ← moved.WIDE
  massert (i2 = i3)
  let i4 := Slice.len mq
  let i5 ← moved.WIDE
  massert (i4 = i5)
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) wide
  let i6 := alloc.vec.Vec.len v
  let i7 ← moved.WIDE
  massert (i6 = i7)
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) wide
  let s := alloc.vec.Vec.deref v1
  let formed ← moved.hidden_entry link1 s1 mb mq s
  let (v2, _) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) formed
  let (v3, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v2
  ok v3

/-- [moulin_majority_full::moved::{moulin_majority_full::moved::Moved}::shared]: loop body 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.moved.Moved.shared_loop.body
  (v : alloc.vec.Vec field.Fq) (v1 : alloc.vec.Vec field.Fq)
  (mq : Slice field.Fq) (iter : core.ops.range.Range Std.Usize)
  (share : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fq))) (secret.Secret (alloc.vec.Vec field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done share)
  | some i =>
    let f ← Slice.index_usize mq i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fq) v i
    let f2 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fq) v1 i
    let f4 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f2 f3
    let share1 ←
      secret.SecretVec.push field.Fq.Insts.ZeroizeDefaultIsZeroes share f4
    ok (cont (iter1, share1))

/-- [moulin_majority_full::moved::{moulin_majority_full::moved::Moved}::shared]: loop 0:
    Source: 'moulin/majority-full/src/moved.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.moved.Moved.shared_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fq)
  (v1 : alloc.vec.Vec field.Fq) (mq : Slice field.Fq)
  (share : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  loop
    (fun (iter1, share1) => moved.Moved.shared_loop.body v v1 mq iter1 share1)
    (iter, share)

/-- [moulin_majority_full::moved::{moulin_majority_full::moved::Moved}::shared]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.Moved.shared
  (self : moved.Moved) (mq : Slice field.Fq) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  let i := Slice.len mq
  let i1 := alloc.vec.Vec.len self.dq
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let i3 := alloc.vec.Vec.len self.dw
  let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 i3
  let v := alloc.vec.Vec.with_capacity field.Fq count
  let share ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v
  moved.Moved.shared_loop { start := 0#usize, «end» := count } self.dq 
    self.dw mq share

/-- [moulin_majority_full::moved::{moulin_majority_full::moved::Moved}::share]:
    Source: 'moulin/majority-full/src/moved.rs' -/
def _root_.moulin_majority_full.moved.Moved.share
  (self : moved.Moved) (mq : Slice field.Fq) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  moved.Moved.shared self mq

end moulin_majority_full
