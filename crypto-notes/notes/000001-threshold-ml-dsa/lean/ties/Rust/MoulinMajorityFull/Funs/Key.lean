-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Circuit
import Rust.MoulinMajorityFull.Funs.CoreSrcConvertNum
import Rust.MoulinMajorityFull.Funs.Dealt
import Rust.MoulinMajorityFull.Funs.Dist
import Rust.MoulinMajorityFull.Funs.EngineCheck
import Rust.MoulinMajorityFull.Funs.EngineGauss
import Rust.MoulinMajorityFull.Funs.EngineMod
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Fips
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.KeyKemExchange
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.Moved
import Rust.MoulinMajorityFull.Funs.Ntt
import Rust.MoulinMajorityFull.Funs.Open
import Rust.MoulinMajorityFull.Funs.Params
import Rust.MoulinMajorityFull.Funs.Prep
import Rust.MoulinMajorityFull.Funs.Program
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Rounds
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Guard
import Rust.MoulinMajorityFull.Models.Line
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Circuit
import Rust.MoulinMajorityFull.Types.Dealt
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.Key
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Moved
import Rust.MoulinMajorityFull.Types.Open
import Rust.MoulinMajorityFull.Types.Params
import Rust.MoulinMajorityFull.Types.Prep
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::key::afresh]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.afresh : Result Unit := do
  ok ()

/-- [moulin_majority_full::key::at_zero]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.at_zero
  {F : Type} (fieldScalarInst : field.Scalar F)
  (received : link.received.Received) (i : Std.Usize) (side : quorum.Side)
  (vector : Std.Usize) :
  Result ((alloc.vec.Vec F) × Bool)
  := do
  let quorum1 ← link.received.Received.impl.quorum received
  let r ← quorum.Quorum.places quorum1 side
  let rows ← open.rows_at fieldScalarInst received quorum1 i vector r
  let v ← quorum.Quorum.points quorum1 side
  let s := alloc.vec.Vec.deref v
  let i1 ← quorum.Quorum.degree quorum1 side
  let f ← shamir.Fit.at_zero fieldScalarInst s i1
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) rows
  let s1 := alloc.vec.Vec.deref v1
  let (values, misfit) ← shamir.Fit.read fieldScalarInst f s1
  let b := core.option.Option.is_none misfit
  ok (values, b)

/-- [moulin_majority_full::key::TIES]
    Source: 'moulin/majority-full/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key.TIES : Std.U32 := 4#u32

/-- [moulin_majority_full::key::LISTS]
    Source: 'moulin/majority-full/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key.LISTS : Std.U32 := 2#u32

/-- [moulin_majority_full::key::coin]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.coin
  {F : Type} (fieldScalarInst : field.Scalar F)
  (received : link.received.Received) (i : Std.Usize) (vector : Std.Usize) :
  Result (core.result.Result ((alloc.vec.Vec F) × Bool) End)
  := do
  let (value, fits) ←
    key.at_zero fieldScalarInst received i quorum.Side.Old vector
  let r ← core.hint.black_box received
  let (v, _) ← key.at_zero fieldScalarInst r i quorum.Side.Old vector
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq fieldScalarInst.corecmpPartialEqInst
      value v
  if b
  then ok (core.result.Result.Ok (value, fits))
  else ok (core.result.Result.Err End.Source)

/-- [moulin_majority_full::key::COINS]
    Source: 'moulin/majority-full/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key.COINS : Std.U32 := 1#u32

/-- [moulin_majority_full::key::omega_fields]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.omega_fields : Result (alloc.vec.Vec wire.Field) := do
  let v ← wire.Vector.values moved.OMEGA
  let f ←
    wire.Field.new (wire.Route.Echo wire.Name.Omega) (Array.make 1#usize [ v ])
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::key::TERMS]
    Source: 'moulin/majority-full/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.key.TERMS : Result Std.Usize := do
  let i ← fips.LEN_L
  let i1 ← i / 256#usize
  if params.PART_1 < i1
  then ok params.PART_1
  else let i2 ← fips.LEN_L
       i2 / 256#usize

/-- [moulin_majority_full::key::centred]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.centred (x : field.Fq) : Result Std.I64 := do
  let i ← field.Fq.value x
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← field.Fq.value x
  let i3 ← field.Q / 2#u32
  let i4 ← if i2 > i3
           then ok (UScalar.hcast .I64 field.Q)
           else ok 0#i64
  i1 - i4

/-- [moulin_majority_full::key::coefficients]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.coefficients_loop0.body
  (matrix : fips.Matrix) (j : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (entry : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some i =>
    let i1 ← 256#usize * j
    let i2 ← i1 + i
    let f ← fips.Matrix.entry matrix i2 c
    let entry1 ← alloc.vec.Vec.push entry f
    ok (cont (iter1, entry1))

/-- [moulin_majority_full::key::coefficients]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.coefficients_loop0
  (iter : core.ops.range.Range Std.Usize) (matrix : fips.Matrix)
  (j : Std.Usize) (c : Std.Usize) (entry : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, entry1) => key.coefficients_loop0.body matrix j c iter1
      entry1)
    (iter, entry)

/-- [moulin_majority_full::key::coefficients]: loop body 1:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.coefficients_loop1.body
  (entry : alloc.vec.Vec field.Fq) (iter : core.ops.range.Range Std.Usize)
  (centred_entry : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done centred_entry)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fq)
        entry i
    let i1 ← key.centred f
    let centred_entry1 ← alloc.vec.Vec.push centred_entry i1
    ok (cont (iter1, centred_entry1))

/-- [moulin_majority_full::key::coefficients]: loop 1:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.coefficients_loop1
  (iter : core.ops.range.Range Std.Usize) (entry : alloc.vec.Vec field.Fq)
  (centred_entry : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, centred_entry1) => key.coefficients_loop1.body entry iter1
      centred_entry1)
    (iter, centred_entry)

/-- [moulin_majority_full::key::coefficients]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.coefficients
  (matrix : fips.Matrix) (j : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec Std.I64)
  := do
  let entry := alloc.vec.Vec.with_capacity field.Fq 256#usize
  let entry1 ←
    key.coefficients_loop0 { start := 0#usize, «end» := 256#usize } matrix j c
      entry
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut entry1)
  let s1 ← fips.inverse_ntt s
  let centred_entry := alloc.vec.Vec.with_capacity Std.I64 256#usize
  let entry2 := deref_mut_back s1
  key.coefficients_loop1 { start := 0#usize, «end» := 256#usize } entry2
    centred_entry

/-- [moulin_majority_full::key::column]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.column_loop.body
  (entry : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) entry
        i
    let f ← field.Fp.from_i64 i1
    let slots1 ← alloc.vec.Vec.push slots f
    ok (cont (iter1, slots1))

/-- [moulin_majority_full::key::column]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.column_loop
  (iter : core.ops.range.Range Std.Usize) (entry : alloc.vec.Vec Std.I64)
  (slots : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, slots1) => key.column_loop.body entry iter1 slots1)
    (iter, slots)

/-- [moulin_majority_full::key::column]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.column
  (matrix : fips.Matrix) (j : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let entry ← key.coefficients matrix j c
  let slots := alloc.vec.Vec.with_capacity field.Fp 256#usize
  let slots1 ←
    key.column_loop { start := 0#usize, «end» := 256#usize } entry slots
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut slots1)
  let s1 ← ntt.forward s
  ok (deref_mut_back s1)

/-- [moulin_majority_full::key::S]
    Source: 'moulin/majority-full/src/key.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.key.S : Result Std.Usize := do
  let i ← fips.LEN_L
  let i1 ← fips.LEN_K
  i + i1

/-- [moulin_majority_full::key::tz_points]: loop body 2:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.tz_points_loop0_loop0_loop0.body
  (s1 : secret.Secret (alloc.vec.Vec field.Fp)) (j : Std.Usize) (c : Std.Usize)
  (entry : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (tz : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tz)
  | some i =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) tz
    let i1 ← 256#usize * j
    let i2 ← i1 + i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i2
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        entry i
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let i3 ← 256#usize * c
    let i4 ← i3 + i
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1
        i4
    let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let (v2, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) tz
    let i5 ← 256#usize * j
    let i6 ← i5 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v2 i6
    let v3 := index_mut_back f4
    let tz1 := deref_mut_back v3
    ok (cont (iter1, tz1))

/-- [moulin_majority_full::key::tz_points]: loop 2:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.tz_points_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s1 : secret.Secret (alloc.vec.Vec field.Fp))
  (tz : secret.Secret (alloc.vec.Vec field.Fp)) (j : Std.Usize) (c : Std.Usize)
  (entry : alloc.vec.Vec field.Fp) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, tz1) => key.tz_points_loop0_loop0_loop0.body s1 j c entry
      iter1 tz1)
    (iter, tz)

/-- [moulin_majority_full::key::tz_points]: loop body 1:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.tz_points_loop0_loop0.body
  (matrix : fips.Matrix) (s1 : secret.Secret (alloc.vec.Vec field.Fp))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tz : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tz)
  | some c =>
    let entry ← key.column matrix j c
    let tz1 ←
      key.tz_points_loop0_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        s1 tz j c entry
    ok (cont (iter1, tz1))

/-- [moulin_majority_full::key::tz_points]: loop 1:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.tz_points_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (matrix : fips.Matrix)
  (s1 : secret.Secret (alloc.vec.Vec field.Fp))
  (tz : secret.Secret (alloc.vec.Vec field.Fp)) (j : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, tz1) => key.tz_points_loop0_loop0.body matrix s1 j iter1 tz1)
    (iter, tz)

/-- [moulin_majority_full::key::tz_points]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.tz_points_loop0.body
  (matrix : fips.Matrix) (s1 : secret.Secret (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (tz : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tz)
  | some j =>
    let i ← key.TERMS
    let tz1 ←
      key.tz_points_loop0_loop0 { start := 0#usize, «end» := i } matrix s1 tz j
    ok (cont (iter1, tz1))

/-- [moulin_majority_full::key::tz_points]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.tz_points_loop0
  (iter : core.ops.range.Range Std.Usize) (matrix : fips.Matrix)
  (s1 : secret.Secret (alloc.vec.Vec field.Fp))
  (tz : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, tz1) => key.tz_points_loop0.body matrix s1 iter1 tz1)
    (iter, tz)

/-- [moulin_majority_full::key::tz_points]: loop body 3:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.tz_points_loop1.body
  (s2 : Slice field.Fp) (qm : Slice field.Fp) (q : field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (tz : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tz)
  | some i =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) tz
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i
    let f1 ← Slice.index_usize s2 i
    let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let f3 ← Slice.index_usize qm i
    let f4 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul q f3
    let f5 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f4
    let (v1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) tz
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v1 i
    let v2 := index_mut_back f5
    let tz1 := deref_mut_back v2
    ok (cont (iter1, tz1))

/-- [moulin_majority_full::key::tz_points]: loop 3:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.tz_points_loop1
  (iter : core.ops.range.Range Std.Usize)
  (tz : secret.Secret (alloc.vec.Vec field.Fp)) (s2 : Slice field.Fp)
  (qm : Slice field.Fp) (q : field.Fp) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, tz1) => key.tz_points_loop1.body s2 qm q iter1 tz1)
    (iter, tz)

/-- [moulin_majority_full::key::tz_points]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.tz_points
  (matrix : fips.Matrix) (tied : Slice field.Fp) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i ← fips.LEN_L
  let v := alloc.vec.Vec.with_capacity field.Fp i
  let s1 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← fips.LEN_L
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) tied { «end» := i1 }
  let s11 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes s1
      s
  let (v1, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) s11
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ← ntt.forward_each s2
  let i2 ← fips.LEN_K
  let v2 ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i2
  let tz ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let i3 ← fips.LEN_K
  let i4 ← i3 / 256#usize
  let v3 := deref_mut_back1 s3
  let s12 := deref_mut_back v3
  let tz1 ← key.tz_points_loop0 { start := 0#usize, «end» := i4 } matrix s12 tz
  let (v4, deref_mut_back2) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) tz1
  let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
  let s5 ← ntt.inverse_each s4
  let i5 ← fips.LEN_L
  let i6 ← key.S
  let s21 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.Fp) tied { start := i5, «end» := i6 }
  let i7 ← key.S
  let qm ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) tied
      { start := i7 }
  let i8 ← core.convert.IntoFrom.into I64.Insts.CoreConvertFromU32 field.Q
  let q ← field.Fp.from_i64 i8
  let i9 := Slice.len s21
  let i10 ← fips.LEN_K
  let i11 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i10 i9
  let i12 := Slice.len qm
  let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i11 i12
  let v5 := deref_mut_back3 s5
  let tz2 := deref_mut_back2 v5
  key.tz_points_loop1 { start := 0#usize, «end» := count } tz2 s21 qm q

/-- [moulin_majority_full::key::QM_BITS]
    Source: 'moulin/majority-full/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key.QM_BITS : Std.Usize := 20#usize

/-- [moulin_majority_full::key::check_key_size]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.check_key_size_loop.body
  (tz : Slice field.Fp) (iter : core.ops.range.Range Std.Usize) (holds1 : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds1)
  | some i =>
    if holds1
    then
      let f ← Slice.index_usize tz i
      let i1 ← field.Fp.value f
      let i2 ← lift (UScalar.cast .U64 field.Q)
      let i3 ← i2 <<< key.QM_BITS
      ok (cont (iter1, i1 < i3))
    else ok (cont (iter1, false))

/-- [moulin_majority_full::key::check_key_size]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.check_key_size_loop
  (iter : core.ops.range.Range Std.Usize) (tz : Slice field.Fp) (holds1 : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, holds2) => key.check_key_size_loop.body tz iter1 holds2)
    (iter, holds1)

/-- [moulin_majority_full::key::check_key_size]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.check_key_size
  (bits : Slice field.Fp) (tz : Slice field.Fp) :
  Result (core.result.Result Unit End)
  := do
  let i := Slice.len bits
  let holds1 : Bool ←
    if i = 2#usize
    then
      do
      let f ← Slice.index_usize bits 0#usize
      let b ← field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ONE
      if b
      then
        let f1 ← Slice.index_usize bits 1#usize
        field.Fp.Insts.CoreCmpPartialEqFp.eq f1 field.Fp.ONE
      else ok false
    else ok false
  let i1 := Slice.len tz
  let holds2 ←
    key.check_key_size_loop { start := 0#usize, «end» := i1 } tz holds1
  check Test.KeySize holds2

/-- [moulin_majority_full::key::reduced]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.reduced_loop.body
  (tz : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let f ← Slice.index_usize tz i
    let i1 ← field.Fp.value f
    let f1 ← field.Fq.reduce i1
    let t1 ← alloc.vec.Vec.push t f1
    ok (cont (iter1, t1))

/-- [moulin_majority_full::key::reduced]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (tz : Slice field.Fp)
  (t : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, t1) => key.reduced_loop.body tz iter1 t1)
    (iter, t)

/-- [moulin_majority_full::key::reduced]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.reduced (tz : Slice field.Fp) : Result (alloc.vec.Vec field.Fq) := do
  let i := Slice.len tz
  let t := alloc.vec.Vec.with_capacity field.Fq i
  let i1 := Slice.len tz
  key.reduced_loop { start := 0#usize, «end» := i1 } tz t

/-- [moulin_majority_full::key::said]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.said
  (symbols : open.Symbols field.Fp) (made : key.Made)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) made.tied
  let s := alloc.vec.Vec.deref v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) made.mb
  let s1 := alloc.vec.Vec.deref v1
  let formed ←
    moved.rows field.Fp.Insts.Moulin_majority_fullFieldScalar weights s s1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) made.mq
  let s2 := alloc.vec.Vec.deref v2
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) made.mq
  let i ← fips.LEN_L
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.Fq) v3 { start := i }
  let formed1 ←
    moved.rows field.Fq.Insts.Moulin_majority_fullFieldScalar weights s2 s3
  let v4 ←
    open.Symbols.entry field.Fp.Insts.Moulin_majority_fullOpenOpens symbols
  let entry ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v4
  let v5 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) made.bits
  let s4 := alloc.vec.Vec.deref v5
  let v6 ← wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s4
  let s5 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v6
  let v7 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s5
  let s6 := alloc.vec.Vec.deref v7
  let entry1 ←
    secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes entry s6
  let v8 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) formed
  let s7 := alloc.vec.Vec.deref v8
  let v9 ← wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s7
  let s8 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v9
  let v10 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s8
  let s9 := alloc.vec.Vec.deref v10
  let entry2 ←
    secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes entry1
      s9
  let v11 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) formed1
  let s10 := alloc.vec.Vec.deref v11
  let v12 ←
    wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s10
  let s11 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v12
  let v13 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s11
  let s12 := alloc.vec.Vec.deref v13
  let entry3 ←
    secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes entry2
      s12
  let (v14, _) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) entry3
  let (v15, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v14
  ok v15

/-- [moulin_majority_full::key::t_fields]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.t_fields
  (quorum1 : quorum.Quorum) : Result (alloc.vec.Vec wire.Field) := do
  let form := alloc.vec.Vec.with_capacity wire.Vector 4#usize
  let i ← fips.LEN_K
  let v ←
    open.symbol_form field.Fp.Insts.Moulin_majority_fullFieldScalar quorum1 i
  let form1 ← alloc.vec.Vec.push form v
  let v1 ← wire.Vector.values 2#usize
  let form2 ← alloc.vec.Vec.push form1 v1
  let v2 ← wire.Vector.values moved.CHECKS
  let form3 ← alloc.vec.Vec.push form2 v2
  let v3 ← wire.Vector.values_q moved.CHECKS
  let form4 ← alloc.vec.Vec.push form3 v3
  let f ← wire.Field.of (wire.Route.Echo wire.Name.T) form4
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::key::listed]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.listed
  (tz : core.result.Result (alloc.vec.Vec field.Fp) End) (fits : Bool) :
  Result (core.result.Result Unit End)
  := do
  match tz with
  | core.result.Result.Ok _ => check Test.OpenedDegree fits
  | core.result.Result.Err «end» => ok (core.result.Result.Err «end»)

/-- [moulin_majority_full::key::RANGE]
    Source: 'moulin/majority-full/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key.RANGE : Std.U32 := 3#u32

/-- [moulin_majority_full::key::open_tz]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.open_tz
  {R : Type} (openOpenerInst : open.Opener R) (role : R)
  (made : Option key.Made) (moved1 : moved.Moved)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) (matrix : fips.Matrix) :
  Result ((core.result.Result (fips.PublicKey × moved.Moved) End) × R)
  := do
  let (made1, points) ←
    match made with
    | none =>
      do
      let points1 ←
        secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes)
      ok (none, points1)
    | some made2 =>
      do
      let v ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) made2.tied
      let s := alloc.vec.Vec.deref v
      let formed ← key.tz_points matrix s
      ok (made, formed)
  let i ← fips.LEN_K
  let (r, role1) ←
    open.spread field.Fp.Insts.Moulin_majority_fullOpenOpens openOpenerInst
      role wire.Name.Tz points i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let entry ←
      match made1 with
      | none => ok (alloc.vec.Vec.new Std.U8)
      | some made2 => key.said val made2 weights
    let a ← openOpenerInst.prepRunningInst.quorum role1
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let fields ← key.t_fields q
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ entry ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (r1, role2) ← openOpenerInst.prepRunningInst.carry role1 fields ret
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (tz, role3) ←
        open.Symbols.open_at field.Fp.Insts.Moulin_majority_fullOpenOpens
          openOpenerInst val role2 val1 0#usize 0#usize
      let (bits, bits_fit) ←
        key.at_zero field.Fp.Insts.Moulin_majority_fullFieldScalar val1 0#usize
          quorum.Side.Old 1#usize
      let (y1, y_fits) ←
        key.at_zero field.Fp.Insts.Moulin_majority_fullFieldScalar val1 0#usize
          quorum.Side.Old 2#usize
      let (yq, yq_fits) ←
        key.at_zero field.Fq.Insts.Moulin_majority_fullFieldScalar val1 0#usize
          quorum.Side.Old 3#usize
      let r2 ← key.listed tz ((bits_fit && y_fits) && yq_fits)
      let (r3, role4) ← openOpenerInst.prepRunningInst.noted role3 key.LISTS r2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch tz
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s := alloc.vec.Vec.deref bits
          let s1 := alloc.vec.Vec.deref val2
          let r4 ← key.check_key_size s s1
          let (r5, role5) ←
            openOpenerInst.prepRunningInst.noted role4 key.RANGE r4
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s2 := alloc.vec.Vec.deref y1
            let s3 := alloc.vec.Vec.deref yq
            let r6 ← moved.Moved.test moved1 weights s2 s3
            let (r7, role6) ←
              openOpenerInst.prepRunningInst.noted role5 key.TIES r6
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s4 := alloc.vec.Vec.deref val2
              let v ← key.reduced s4
              let pk ← fips.PublicKey.new matrix v
              ok (core.result.Result.Ok (pk, moved1), role6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (fips.PublicKey × moved.Moved) (core.convert.FromSame End)
                  residual
              ok (r8, role6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (fips.PublicKey × moved.Moved) (core.convert.FromSame End)
                residual
            ok (r6, role5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (fips.PublicKey × moved.Moved) (core.convert.FromSame End)
              residual
          ok (r4, role4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (fips.PublicKey × moved.Moved) (core.convert.FromSame End) residual
        ok (r4, role4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (fips.PublicKey × moved.Moved) (core.convert.FromSame End) residual
      ok (r2, role2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (fips.PublicKey × moved.Moved) (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::key::open_key]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.open_key
  {R : Type} (openOpenerInst : open.Opener R) (role : R)
  (entry : alloc.vec.Vec Std.U8) (made : Option key.Made) :
  Result ((core.result.Result (fips.PublicKey × moved.Moved) End) × R)
  := do
  let i ← moved.WIDE
  let a := Array.repeat 2#usize i
  let (r, role1) ← moved.sums openOpenerInst.prepRunningInst role a entry
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let moved1 ← moved.Moved.new val
    let (made1, entry1) ←
      match made with
      | none => ok (none, alloc.vec.Vec.new Std.U8)
      | some made2 =>
        do
        let v ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) made2.omega
        let s := alloc.vec.Vec.deref v
        let entry2 ←
          wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
        ok (made, entry2)
    let v ← key.omega_fields
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ entry1 ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (r1, role2) ← openOpenerInst.prepRunningInst.carry role1 v ret
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ←
        key.coin field.Fp.Insts.Moulin_majority_fullFieldScalar val1 0#usize
          0#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (omega, fits) := val2
        let r3 ← check Test.OpenedDegree fits
        let (r4, role3) ←
          openOpenerInst.prepRunningInst.noted role2 key.COINS r3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let a1 ← openOpenerInst.prepRunningInst.rid role3
          let s := alloc.vec.Vec.deref omega
          let weights ← moved.weights a1 s
          let s1 := alloc.vec.Vec.deref omega
          let a2 ← moved.rho s1
          let matrix ← fips.Matrix.expand a2
          key.open_tz openOpenerInst role3 made1 moved1 weights matrix
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (fips.PublicKey × moved.Moved) (core.convert.FromSame End)
              residual
          ok (r5, role3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (fips.PublicKey × moved.Moved) (core.convert.FromSame End) residual
        ok (r3, role2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (fips.PublicKey × moved.Moved) (core.convert.FromSame End) residual
      ok (r2, role2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (fips.PublicKey × moved.Moved) (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::key::levels]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.levels_loop.body
  {R : Type} (prepRunningInst : prep.Running R) (left : Std.Usize) (role : R)
  (program1 : program.Program) (comparisons : circuit.Comparisons)
  (fresh : Bool) :
  Result (ControlFlow (R × program.Program × circuit.Comparisons × Bool)
    ((core.result.Result Unit End) × R × program.Program ×
    circuit.Comparisons))
  := do
  let i ← circuit.Comparisons.levels comparisons
  if i > left
  then
    let (comparisons1, program2) ←
      circuit.Comparisons.level comparisons program1
    let fresh1 ← if fresh
                 then do
                      key.afresh
                      ok true
                 else ok false
    let (r, role1, program3) ← prep.reveal prepRunningInst role program2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (role1, program3, comparisons1, fresh1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame End) residual
      ok (done (r1, role1, program3, comparisons1))
  else ok (done (core.result.Result.Ok (), role, program1, comparisons))

/-- [moulin_majority_full::key::levels]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.levels_loop
  {R : Type} (prepRunningInst : prep.Running R) (role : R)
  (program1 : program.Program) (comparisons : circuit.Comparisons)
  (left : Std.Usize) (fresh : Bool) :
  Result ((core.result.Result Unit End) × R × program.Program ×
    circuit.Comparisons)
  := do
  loop
    (fun (role1, program2, comparisons1, fresh1) => key.levels_loop.body
      prepRunningInst left role1 program2 comparisons1 fresh1)
    (role, program1, comparisons, fresh)

/-- [moulin_majority_full::key::levels]:
    Source: 'moulin/majority-full/src/key.rs' -/
@[reducible]
def _root_.moulin_majority_full.key.levels
  {R : Type} (prepRunningInst : prep.Running R) (role : R)
  (program1 : program.Program) (comparisons : circuit.Comparisons)
  (left : Std.Usize) (fresh : Bool) :
  Result ((core.result.Result Unit End) × R × program.Program ×
    circuit.Comparisons)
  := do
  key.levels_loop prepRunningInst role program1 comparisons left fresh

/-- [moulin_majority_full::key::pushes]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.pushes_loop.body
  (fourth : key.Fourth) (good : Array Std.Usize 2#usize) (o : Slice field.Fp)
  (params1 : params.Params) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (tests1 : circuit.Comparisons) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    circuit.Comparisons) (circuit.Comparisons × program.Program))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (tests1, program1))
  | some i =>
    let c ← Array.index_usize good i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        fourth.candidates c
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        fourth.paired c
    let f ← Slice.index_usize o i
    let i1 ← field.Fp.value f
    let i2 ← i1 + 1#u64
    let (_, tests2, program2) ←
      circuit.Comparisons.push tests1 program1 w w1 i2
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        fourth.candidates c
    let w3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        fourth.paired c
    let f1 ← Slice.index_usize o i
    let i3 ← Array.index_usize params1.caps i
    let i4 ← lift (UScalar.hcast .I64 i3)
    let f2 ← field.Fp.from_i64 i4
    let f3 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f2
    let i5 ← field.Fp.value f3
    let (_, tests3, program3) ←
      circuit.Comparisons.push tests2 program2 w2 w3 i5
    ok (cont (iter1, program3, tests3))

/-- [moulin_majority_full::key::pushes]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.pushes_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (fourth : key.Fourth) (good : Array Std.Usize 2#usize) (o : Slice field.Fp)
  (params1 : params.Params) (tests1 : circuit.Comparisons) :
  Result (circuit.Comparisons × program.Program)
  := do
  loop
    (fun (iter1, program2, tests2) => key.pushes_loop.body fourth good o
      params1 iter1 program2 tests2)
    (iter, program1, tests1)

/-- [moulin_majority_full::key::pushes]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.pushes
  (program1 : program.Program) (fourth : key.Fourth)
  (good : Array Std.Usize 2#usize) (o : Slice field.Fp)
  (params1 : params.Params) :
  Result (circuit.Comparisons × program.Program)
  := do
  let tests1 ← circuit.Comparisons.Insts.CoreDefaultDefault.default
  key.pushes_loop { start := 0#usize, «end» := 2#usize } program1 fourth good o
    params1 tests1

/-- [moulin_majority_full::key::numbers]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.numbers_loop.body
  (bits : program.Wires) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec (program.Wires × program.By)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wires × program.By))) (alloc.vec.Vec (program.Wires ×
    program.By)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some j =>
    let i ← program.Wires.impl.len bits
    let w ← program.Wires.slice bits { start := j, «end» := i }
    let w1 ← program.Wires.every w width
    let i1 ← 1#i64 <<< j
    let f ← field.Fp.from_i64 i1
    let b ← program.By.number f
    let columns1 ← alloc.vec.Vec.push columns (w1, b)
    ok (cont (iter1, columns1))

/-- [moulin_majority_full::key::numbers]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (bits : program.Wires)
  (width : Std.Usize) (columns : alloc.vec.Vec (program.Wires × program.By)) :
  Result (alloc.vec.Vec (program.Wires × program.By))
  := do
  loop
    (fun (iter1, columns1) => key.numbers_loop.body bits width iter1 columns1)
    (iter, columns)

/-- [moulin_majority_full::key::numbers]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.numbers
  (program1 : program.Program) (bits : program.Wires) (width : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let columns := alloc.vec.Vec.with_capacity (program.Wires × program.By) width
  let columns1 ←
    key.numbers_loop { start := 0#usize, «end» := width } bits width columns
  let s := alloc.vec.Vec.deref columns1
  program.Program.lanes program1 s

/-- [moulin_majority_full::key::round11]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.round11
  (program1 : program.Program) (primed : program.Wires)
  (sum_of_squares : program.Wires) (candidates : Slice program.Wires)
  (good : Array Std.Usize 2#usize) :
  Result ((core.ops.range.Range Std.Usize) × program.Program)
  := do
  let w ← program.Wires.at_wire primed
  let w1 ← program.Wires.at_wire sum_of_squares
  let s ← lift (Array.to_slice (Array.make 2#usize [ w, w1 ]))
  let (x, program2) ← program.Program.list program1 s
  let i ← Array.index_usize good 0#usize
  let w2 ← Slice.index_usize candidates i
  let (first, program3) ← key.numbers program2 w2 dist.CANDIDATE_BITS
  let i1 ← Array.index_usize good 1#usize
  let w3 ← Slice.index_usize candidates i1
  let (second, program4) ← key.numbers program3 w3 dist.CANDIDATE_BITS
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ first, second ]))
  let (grs, program5) ← program.Program.concat program4 s1
  let (o, program6) ←
    program.Program.combine program5 x field.Fp.ONE grs field.Fp.ONE
  program.Program.reveal program6 o

/-- [moulin_majority_full::key::CANDIDATES]
    Source: 'moulin/majority-full/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key.CANDIDATES : Std.Usize := 6#usize

/-- [moulin_majority_full::key::results]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.results_loop.body
  (bounds : circuit.Comparisons) (iter : core.ops.range.Range Std.Usize)
  (below : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some c =>
    let w ← circuit.Comparisons.result bounds c
    let below1 ← alloc.vec.Vec.push below w
    ok (cont (iter1, below1))

/-- [moulin_majority_full::key::results]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.results_loop
  (iter : core.ops.range.Range Std.Usize) (bounds : circuit.Comparisons)
  (below : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, below1) => key.results_loop.body bounds iter1 below1)
    (iter, below)

/-- [moulin_majority_full::key::results]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.results
  (program1 : program.Program) (bounds : circuit.Comparisons) :
  Result ((core.ops.range.Range Std.Usize) × program.Program)
  := do
  let below := alloc.vec.Vec.with_capacity program.Wire key.CANDIDATES
  let below1 ←
    key.results_loop { start := 0#usize, «end» := key.CANDIDATES } bounds below
  let s := alloc.vec.Vec.deref below1
  let (below2, program2) ← program.Program.list program1 s
  program.Program.reveal program2 below2

/-- [moulin_majority_full::key::GRAM]
    Source: 'moulin/majority-full/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key.GRAM : Std.Usize := 128#usize

/-- [moulin_majority_full::key::round7]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.round7_loop.body
  (program1 : program.Program) (half : program.Masked)
  (iter : core.ops.range.Range Std.Usize) (both : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done both)
  | some k =>
    let i ← 255#usize - k
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize k i
    let w ← program.Program.at program1 half.values i1
    let both1 ← alloc.vec.Vec.push both w
    ok (cont (iter1, both1))

/-- [moulin_majority_full::key::round7]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.round7_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (half : program.Masked) (both : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, both1) => key.round7_loop.body program1 half iter1 both1)
    (iter, both)

/-- [moulin_majority_full::key::round7]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.round7
  (program1 : program.Program) (half : program.Masked)
  (params1 : params.Params) :
  Result ((program.Wires × program.Wires) × program.Program)
  := do
  let both := alloc.vec.Vec.with_capacity program.Wire 256#usize
  let both1 ←
    key.round7_loop { start := 0#usize, «end» := 256#usize } program1 half both
  let s := alloc.vec.Vec.deref both1
  let (both2, program2) ← program.Program.list program1 s
  let (w, program3) ←
    program.Program.map program2 both2 program.Mapping.Coefficients
  let gm ← program.Wires.slice w { start := 0#usize, «end» := key.GRAM }
  let i ← Array.index_usize params1.scales 0#usize
  let i1 ← core.num.I64.pow i 2#u32
  let f ← field.Fp.from_i64 i1
  let f1 ← field.Fp.inv f
  let b ← program.By.number f1
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ (gm, b) ]))
  let (primed, program4) ← program.Program.lanes program3 s1
  let tail ← program.Wires.slice primed { start := 1#usize, «end» := key.GRAM }
  let (m, program5) ←
    program.Program.masked program4 program.Dealt.Plain 1#usize
      (Array.make 2#usize [ tail, tail ]) none
  ok ((primed, m.values), program5)

/-- [moulin_majority_full::key::by_slot]: loop body 1:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.by_slot_loop0_loop0.body
  (program1 : program.Program) (wires : program.Wires) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some b =>
    let i ← 256#usize * b
    let i1 ← i + slot
    let w ← program.Program.at program1 wires i1
    let all1 ← alloc.vec.Vec.push all w
    ok (cont (iter1, all1))

/-- [moulin_majority_full::key::by_slot]: loop 1:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.by_slot_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (wires : program.Wires) (all : alloc.vec.Vec program.Wire) (slot : Std.Usize)
  :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, all1) => key.by_slot_loop0_loop0.body program1 wires slot
      iter1 all1)
    (iter, all)

/-- [moulin_majority_full::key::by_slot]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.by_slot_loop0.body
  (program1 : program.Program) (wires : program.Wires) (mirrored : Bool)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let slot ← if mirrored
               then 255#usize - k
               else ok k
    let i ← key.S
    let i1 ← i / 256#usize
    let all1 ←
      key.by_slot_loop0_loop0 { start := 0#usize, «end» := i1 } program1 wires
        all slot
    ok (cont (iter1, all1))

/-- [moulin_majority_full::key::by_slot]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.by_slot_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (wires : program.Wires) (mirrored : Bool) (all : alloc.vec.Vec program.Wire)
  :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, all1) => key.by_slot_loop0.body program1 wires mirrored iter1
      all1)
    (iter, all)

/-- [moulin_majority_full::key::by_slot]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.by_slot
  (program1 : program.Program) (wires : program.Wires) (mirrored : Bool) :
  Result (program.Wires × program.Program)
  := do
  let i ← key.S
  let i1 ← i / 256#usize
  let i2 ← key.GRAM * i1
  let all := alloc.vec.Vec.with_capacity program.Wire i2
  let all1 ←
    key.by_slot_loop0 { start := 0#usize, «end» := key.GRAM } program1 wires
      mirrored all
  let s := alloc.vec.Vec.deref all1
  program.Program.list program1 s

/-- [moulin_majority_full::key::squares]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.squares_loop.body
  (params1 : params.Params) (iter : core.ops.range.Range Std.Usize)
  (squares : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← params.Params.scale params1 i1
    let i3 ← core.num.I64.pow i2 2#u32
    let f ← field.Fp.from_i64 i3
    let squares1 ← alloc.vec.Vec.push squares f
    ok (cont (iter1, squares1))

/-- [moulin_majority_full::key::squares]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.squares_loop
  (iter : core.ops.range.Range Std.Usize) (params1 : params.Params)
  (squares : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, squares1) => key.squares_loop.body params1 iter1 squares1)
    (iter, squares)

/-- [moulin_majority_full::key::squares]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.squares
  (params1 : params.Params) : Result (alloc.vec.Vec field.Fp) := do
  let i ← key.S
  let squares := alloc.vec.Vec.with_capacity field.Fp i
  let i1 ← key.S
  key.squares_loop { start := 0#usize, «end» := i1 } params1 squares

/-- [moulin_majority_full::key::gram]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.gram
  (program1 : program.Program) (s : program.Wires) (params1 : params.Params) :
  Result (program.Masked × program.Program)
  := do
  let (slots, program2) ← program.Program.map program1 s program.Mapping.Slots
  let v ← key.squares params1
  let s1 := alloc.vec.Vec.deref v
  let (squares, program3) ← program.Program.keep program2 s1
  let b ← program.By.kept field.Fp.ONE squares
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ (slots, b) ]))
  let (scaled, program4) ← program.Program.lanes program3 s2
  let (xs, program5) ← key.by_slot program4 scaled false
  let (ys, program6) ← key.by_slot program5 slots true
  program.Program.masked program6 program.Dealt.Kept key.GRAM
    (Array.make 2#usize [ xs, ys ]) none

/-- [moulin_majority_full::key::round6]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.round6
  (program1 : program.Program) (fourth : key.Fourth) (cubes : Slice field.Fp)
  (params1 : params.Params) (bounds : circuit.Comparisons) :
  Result ((program.Masked × program.Masked) × program.Program ×
    circuit.Comparisons)
  := do
  let (s, program2) ←
    circuit.key_of program1 fourth.sources fourth.squares cubes
  let (qm, program3) ← key.numbers program2 fourth.qm_bits key.QM_BITS
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, qm ]))
  let (tied, program4) ← program.Program.concat program3 s1
  let (tied1, program5) ← program.Program.tie program4 tied
  let (half, program6) ← key.gram program5 s params1
  let (bounds1, program7) ← circuit.Comparisons.level bounds program6
  ok ((tied1, half), program7, bounds1)

/-- [moulin_majority_full::key::none_zero]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.none_zero_loop.body
  (values : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (none1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none1)
  | some i =>
    if none1
    then
      let f ← Slice.index_usize values i
      let none2 ←
        core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp f
          field.Fp.ZERO
      ok (cont (iter1, none2))
    else ok (cont (iter1, false))

/-- [moulin_majority_full::key::none_zero]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.none_zero_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice field.Fp)
  (none1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, none2) => key.none_zero_loop.body values iter1 none2)
    (iter, none1)

/-- [moulin_majority_full::key::none_zero]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.none_zero (values : Slice field.Fp) : Result Bool := do
  let i := Slice.len values
  key.none_zero_loop { start := 0#usize, «end» := i } values true

/-- [moulin_majority_full::key::round5]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.round5_loop.body
  (v : alloc.vec.Vec program.Wires) (v1 : alloc.vec.Vec program.Wires)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (bounds : circuit.Comparisons) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    circuit.Comparisons) (program.Program × circuit.Comparisons))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, bounds))
  | some c =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        v c
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        v1 c
    let i ← field.P
    let (_, bounds1, program2) ←
      circuit.Comparisons.push bounds program1 w w1 i
    ok (cont (iter1, program2, bounds1))

/-- [moulin_majority_full::key::round5]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.round5_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (v : alloc.vec.Vec program.Wires) (v1 : alloc.vec.Vec program.Wires)
  (bounds : circuit.Comparisons) :
  Result (program.Program × circuit.Comparisons)
  := do
  loop
    (fun (iter1, program2, bounds1) => key.round5_loop.body v v1 iter1 program2
      bounds1)
    (iter, program1, bounds)

/-- [moulin_majority_full::key::round5]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.round5
  (program1 : program.Program) (fourth : key.Fourth) :
  Result (((core.ops.range.Range Std.Usize) × circuit.Comparisons) ×
    program.Program)
  := do
  let (cubes, program2) ←
    program.Program.reveal_products program1
      (Array.make 2#usize [ fourth.sources, fourth.squares ]) none
      params.KEY_TRITS
  let bounds ← circuit.Comparisons.Insts.CoreDefaultDefault.default
  let (program3, bounds1) ←
    key.round5_loop { start := 0#usize, «end» := key.CANDIDATES } program2
      fourth.candidates fourth.paired bounds
  let (bounds2, program4) ← circuit.Comparisons.level bounds1 program3
  ok ((cubes, bounds2), program4)

/-- [moulin_majority_full::key::candidates]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.candidates_loop.body
  (rest : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (candidates : alloc.vec.Vec program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wires)) (alloc.vec.Vec program.Wires))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done candidates)
  | some c =>
    let i ← dist.CANDIDATE_BITS * c
    let i1 ← c + 1#usize
    let i2 ← dist.CANDIDATE_BITS * i1
    let w ← program.Wires.slice rest { start := i, «end» := i2 }
    let candidates1 ← alloc.vec.Vec.push candidates w
    ok (cont (iter1, candidates1))

/-- [moulin_majority_full::key::candidates]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.candidates_loop
  (iter : core.ops.range.Range Std.Usize) (rest : program.Wires)
  (candidates : alloc.vec.Vec program.Wires) :
  Result (alloc.vec.Vec program.Wires)
  := do
  loop
    (fun (iter1, candidates1) => key.candidates_loop.body rest iter1
      candidates1)
    (iter, candidates)

/-- [moulin_majority_full::key::candidates]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.candidates
  (rest : program.Wires) : Result (alloc.vec.Vec program.Wires) := do
  let candidates := alloc.vec.Vec.with_capacity program.Wires key.CANDIDATES
  key.candidates_loop { start := 0#usize, «end» := key.CANDIDATES } rest
    candidates

/-- [moulin_majority_full::key::round4]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.round4_loop.body
  (candidates : alloc.vec.Vec program.Wires)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (paired : alloc.vec.Vec program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Wires)) (program.Program × (alloc.vec.Vec
    program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, paired))
  | some c =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        candidates c
    let (w1, program2) ← circuit.pairs program1 w
    let paired1 ← alloc.vec.Vec.push paired w1
    ok (cont (iter1, program2, paired1))

/-- [moulin_majority_full::key::round4]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.round4_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (candidates : alloc.vec.Vec program.Wires)
  (paired : alloc.vec.Vec program.Wires) :
  Result (program.Program × (alloc.vec.Vec program.Wires))
  := do
  loop
    (fun (iter1, program2, paired1) => key.round4_loop.body candidates iter1
      program2 paired1)
    (iter, program1, paired)

/-- [moulin_majority_full::key::round4]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.round4
  (program1 : program.Program) : Result (key.Fourth × program.Program) := do
  let (sources, program2) ←
    program.Program.take program1 program.Dealt.Kept params.KEY_TRITS
  let w ←
    program.Wires.dealt { start := 0#usize, «end» := dealt.Sizes.KEY.signs }
  let s ← circuit.Signs.new program2 w
  let (bits, program3) ← circuit.Signs.bits s program2
  let i ← fips.LEN_K
  let i1 ← key.QM_BITS * i
  let qm_bits ← program.Wires.slice bits { start := 0#usize, «end» := i1 }
  let i2 ← fips.LEN_K
  let i3 ← key.QM_BITS * i2
  let i4 ← program.Wires.impl.len bits
  let rest ← program.Wires.slice bits { start := i3, «end» := i4 }
  let candidates ← key.candidates rest
  let (squares, program4) ← program.Program.times program3 sources sources
  let paired := alloc.vec.Vec.with_capacity program.Wires key.CANDIDATES
  let (program5, paired1) ←
    key.round4_loop { start := 0#usize, «end» := key.CANDIDATES } program4
      candidates paired
  ok ({ sources, squares, qm_bits, candidates, paired := paired1 }, program5)

/-- [moulin_majority_full::key::capped]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.capped_loop.body
  (tests1 : circuit.Comparisons) (o : Slice field.Fp) (params1 : params.Params)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire)
  (rest : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire) ×
    (alloc.vec.Vec program.Wire)) (program.Program × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec
    program.Wire)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (program1, xs, ys, rest))
  | some i =>
    let i1 ← 2#usize * i
    let low ← circuit.Comparisons.segments tests1 i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let high ← circuit.Comparisons.segments tests1 i3
    let p ← Slice.index_usize low 0#usize
    let p1 ← Slice.index_usize low 1#usize
    let (lt, eq) := p
    let (last, _) := p1
    let p2 ← Slice.index_usize high 0#usize
    let p3 ← Slice.index_usize high 1#usize
    let (lt2, eq2) := p2
    let (last2, _) := p3
    let f ← Slice.index_usize o i
    let i4 ← field.Fp.value f
    let i5 ← Array.index_usize params1.caps i
    let i6 ← lift (IScalar.cast_fromBool .I64 (i4 < i5))
    let under ← field.Fp.from_i64 i6
    let xs1 ← alloc.vec.Vec.push xs eq
    let t ← program.Wire.Insts.CoreOpsArithNegTerm.neg eq2
    let s ← lift (Array.to_slice (Array.make 1#usize [ t ]))
    let (w, program2) ← program.Program.sum program1 s
    let xs2 ← alloc.vec.Vec.push xs1 w
    let ys1 ← alloc.vec.Vec.push ys last
    let ys2 ← alloc.vec.Vec.push ys1 last2
    let t1 ←
      core.convert.IntoFrom.into program.Term.Insts.CoreConvertFromWire lt
    let t2 ← program.Wire.Insts.CoreOpsArithNegTerm.neg lt2
    let w1 ← program.Program.one program2
    let t3 ← program.Wire.Insts.CoreOpsArithMulFpTerm.mul w1 under
    let s1 ← lift (Array.to_slice (Array.make 3#usize [ t1, t2, t3 ]))
    let (w2, program3) ← program.Program.sum program2 s1
    let rest1 ← alloc.vec.Vec.push rest w2
    ok (cont (iter1, program3, xs2, ys2, rest1))

/-- [moulin_majority_full::key::capped]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.capped_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (tests1 : circuit.Comparisons) (o : Slice field.Fp) (params1 : params.Params)
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire)
  (rest : alloc.vec.Vec program.Wire) :
  Result (program.Program × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, program2, xs1, ys1, rest1) => key.capped_loop.body tests1 o
      params1 iter1 program2 xs1 ys1 rest1)
    (iter, program1, xs, ys, rest)

/-- [moulin_majority_full::key::capped]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.capped
  (program1 : program.Program) (tests1 : circuit.Comparisons)
  (o : Slice field.Fp) (params1 : params.Params) :
  Result (program.Masked × program.Program)
  := do
  let i := Slice.len o
  let (program2, xs, ys, rest) ←
    key.capped_loop { start := 0#usize, «end» := i } program1 tests1 o params1
      (alloc.vec.Vec.new program.Wire) (alloc.vec.Vec.new program.Wire)
      (alloc.vec.Vec.new program.Wire)
  let s := alloc.vec.Vec.deref xs
  let (xs1, program3) ← program.Program.list program2 s
  let s1 := alloc.vec.Vec.deref ys
  let (ys1, program4) ← program.Program.list program3 s1
  let s2 := alloc.vec.Vec.deref rest
  let (rest1, program5) ← program.Program.list program4 s2
  program.Program.masked program5 program.Dealt.Kept 2#usize
    (Array.make 2#usize [ xs1, ys1 ]) (some rest1)

/-- [moulin_majority_full::key::all_bits]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.all_bits_loop.body
  (values : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (bits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    if bits
    then
      let f ← Slice.index_usize values i
      let b ← field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ZERO
      if b
      then ok (cont (iter1, true))
      else
        let f1 ← Slice.index_usize values i
        let bits1 ← field.Fp.Insts.CoreCmpPartialEqFp.eq f1 field.Fp.ONE
        ok (cont (iter1, bits1))
    else ok (cont (iter1, false))

/-- [moulin_majority_full::key::all_bits]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.all_bits_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice field.Fp)
  (bits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, bits1) => key.all_bits_loop.body values iter1 bits1)
    (iter, bits)

/-- [moulin_majority_full::key::all_bits]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.all_bits (values : Slice field.Fp) : Result Bool := do
  let i := Slice.len values
  key.all_bits_loop { start := 0#usize, «end» := i } values true

/-- [moulin_majority_full::key::two_good]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.two_good_loop.body
  (good : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (found : Array Std.Usize 2#usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize) × Std.Usize) ((Array Std.Usize 2#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, count))
  | some c =>
    if count < 2#usize
    then
      let f ← Slice.index_usize good c
      let b ← field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ONE
      if b
      then
        let a ← Array.update found count c
        let count1 ← count + 1#usize
        ok (cont (iter1, a, count1))
      else ok (cont (iter1, found, count))
    else ok (cont (iter1, found, count))

/-- [moulin_majority_full::key::two_good]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.two_good_loop
  (iter : core.ops.range.Range Std.Usize) (good : Slice field.Fp)
  (found : Array Std.Usize 2#usize) (count : Std.Usize) :
  Result ((Array Std.Usize 2#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, found1, count1) => key.two_good_loop.body good iter1 found1
      count1)
    (iter, found, count)

/-- [moulin_majority_full::key::two_good]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.two_good
  (good : Slice field.Fp) :
  Result (core.result.Result (Array Std.Usize 2#usize) End)
  := do
  let found := Array.repeat 2#usize 0#usize
  let (found1, count) ←
    key.two_good_loop { start := 0#usize, «end» := key.CANDIDATES } good found
      0#usize
  if count = 2#usize
  then ok (core.result.Result.Ok found1)
  else ok (core.result.Result.Err End.FewCandidates)

/-- [moulin_majority_full::key::run_on]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.run_on
  {R : Type} (prepRunningInst : prep.Running R) (role : R)
  (program1 : program.Program) (params1 : params.Params) :
  Result ((core.result.Result key.Outputs End) × R × program.Program)
  := do
  let i ← moved.CHECKS + moved.OMEGA
  let (_, program2) ← program.Program.take program1 program.Dealt.Kept i
  let v ← rounds.empty wire.Name.Dealt
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] :
      Array (alloc.vec.Vec Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (r, role1, program3) ←
    prep.reveal_beside prepRunningInst role program2 v ret
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, program4) ← program.Program.test_squares program3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (fourth, program5) ← key.round4 program4
      key.afresh
      let (r2, role2, program6) ← prep.reveal prepRunningInst role1 program5
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let ((cubes, bounds), program7) ← key.round5 program6 fourth
        key.afresh
        let (r3, role3, program8) ← prep.reveal prepRunningInst role2 program7
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s ← program.Program.revealed program8 cubes
          let cubes1 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s
          let s1 := alloc.vec.Vec.deref cubes1
          let b ← key.none_zero s1
          let r4 ← circuit.check_bits b
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s2 := alloc.vec.Vec.deref cubes1
            let ((tied, half), program9, bounds1) ←
              key.round6 program8 fourth s2 params1 bounds
            key.afresh
            let (r5, role4, program10) ←
              prep.reveal prepRunningInst role3 program9
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let ((primed, sum_of_squares), program11) ←
                key.round7 program10 half params1
              key.afresh
              let (r6, role5, program12, bounds2) ←
                key.levels prepRunningInst role4 program11 bounds1 0#usize true
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let (revealed, program13) ← key.results program12 bounds2
                let (r7, role6, program14) ←
                  prep.reveal prepRunningInst role5 program13
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let s3 ← program.Program.revealed program14 revealed
                  let good ←
                    alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s3
                  let s4 := alloc.vec.Vec.deref good
                  let b1 ← key.all_bits s4
                  let r8 ← circuit.check_bits b1
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let s5 := alloc.vec.Vec.deref good
                    let r9 ← key.two_good s5
                    let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r9
                    match cf9 with
                    | core.ops.control_flow.ControlFlow.Continue val =>
                      let s6 := alloc.vec.Vec.deref fourth.candidates
                      let (revealed1, program15) ←
                        key.round11 program14 primed sum_of_squares s6 val
                      let (r10, role7, program16) ←
                        prep.reveal prepRunningInst role6 program15
                      let cf10 ← core.result.Result.Insts.CoreOpsTry.branch r10
                      match cf10 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let s7 ← program.Program.revealed program16 revealed1
                        let o ←
                          alloc.slice.Slice.to_vec
                            field.Fp.Insts.CoreCloneClone s7
                        let s8 := alloc.vec.Vec.deref o
                        let (tests1, program17) ←
                          key.pushes program16 fourth val s8 params1
                        let (r11, role8, program18, tests2) ←
                          key.levels prepRunningInst role7 program17 tests1
                            1#usize false
                        let cf11 ←
                          core.result.Result.Insts.CoreOpsTry.branch r11
                        match cf11 with
                        | core.ops.control_flow.ControlFlow.Continue _ =>
                          let s9 := alloc.vec.Vec.deref o
                          let (bits, program19) ←
                            key.capped program18 tests2 s9 params1
                          key.afresh
                          let (r12, role9, program20) ←
                            prep.reveal prepRunningInst role8 program19
                          let cf12 ←
                            core.result.Result.Insts.CoreOpsTry.branch r12
                          match cf12 with
                          | core.ops.control_flow.ControlFlow.Continue _ =>
                            ok (core.result.Result.Ok { tied, half, bits },
                              role9, program20)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r13 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                key.Outputs (core.convert.FromSame End)
                                residual
                            ok (r13, role9, program20)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r12 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              key.Outputs (core.convert.FromSame End) residual
                          ok (r12, role8, program18)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r11 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            key.Outputs (core.convert.FromSame End) residual
                        ok (r11, role7, program16)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r10 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          key.Outputs (core.convert.FromSame End) residual
                      ok (r10, role6, program14)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r9 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        key.Outputs (core.convert.FromSame End) residual
                    ok (r9, role6, program14)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      key.Outputs (core.convert.FromSame End) residual
                  ok (r8, role6, program14)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    key.Outputs (core.convert.FromSame End) residual
                ok (r7, role5, program12)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  key.Outputs (core.convert.FromSame End) residual
              ok (r6, role4, program10)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                key.Outputs (core.convert.FromSame End) residual
            ok (r5, role3, program8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.Outputs (core.convert.FromSame End) residual
          ok (r4, role3, program8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Outputs (core.convert.FromSame End) residual
        ok (r3, role2, program6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Outputs (core.convert.FromSame End) residual
      ok (r2, role1, program4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r1, role1, program3)

/-- [moulin_majority_full::key::first]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.first : Result (alloc.vec.Vec wire.Field) := do
  let f ← rounds.nonces
  let v ← wire.Vector.bytes rounds.CIPHERTEXT
  let f1 ← wire.Field.new wire.Route.Direct (Array.make 1#usize [ v ])
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ f, f1 ] : Array wire.Field
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::key::CHECKED]
    Source: 'moulin/majority-full/src/key.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key.CHECKED : Std.U32 := 0#u32

/-- [moulin_majority_full::key::write]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.write
  (line : link.line.Line) (committee : Array Std.U8 64#usize)
  (key_share1 : key_share.KeyShare) :
  Result ((core.result.Result Unit End) × link.line.Line)
  := do
  let bytes ← key_share.KeyShare.write key_share1
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) bytes
  let s := alloc.vec.Vec.deref v
  let ks ← core.hint.black_box key_share1
  let s1 ← key_share.KeyShare.write ks
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s1
  let s2 := alloc.vec.Vec.deref v1
  let b ← link.same s s2
  guard.hold b
  let r ← guard.clear
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← hash.unspent
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v2 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) bytes
      let s3 := alloc.vec.Vec.deref v2
      let (b1, line1) ← link.line.Line.create line committee s3
      if b1
      then ok (core.result.Result.Ok (), line1)
      else ok (core.result.Result.Err End.Disk, line1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame End) residual
      ok (r2, line)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, line)

/-- [moulin_majority_full::key::store]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.store
  (line : link.line.Line) (key_share1 : key_share.KeyShare) :
  Result ((core.result.Result Unit End) × link.line.Line)
  := do
  let committee ← key_share.Committee.hash key_share1.committee
  let (b, line1) ← link.line.Line.lacks line committee
  let r ← check Test.FreeName b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    key.write line1 committee key_share1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, line1)

/-- [moulin_majority_full::key::joined]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.joined
  {F : Type} (fieldScalarInst : field.Scalar F) (first : Slice F)
  («then» : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len first
  let i1 := Slice.len «then»
  let i2 ← i + i1
  let v := alloc.vec.Vec.with_capacity F i2
  let joined ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let joined1 ←
    secret.SecretVec.extend_from_slice
      fieldScalarInst.zeroizeDefaultIsZeroesInst joined first
  secret.SecretVec.extend_from_slice fieldScalarInst.zeroizeDefaultIsZeroesInst
    joined1 «then»

/-- [moulin_majority_full::key::keyed_store]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.keyed_store
  (link1 : link.Link) (made : key.Made) (key1 : fips.PublicKey)
  (moved1 : moved.Moved) (committee : key_share.Committee) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) End) × link.Link)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) made.tied
  let i ← key.S
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
      v { «end» := i }
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) made.gm
  let s1 := alloc.vec.Vec.deref v1
  let share ← key.joined field.Fp.Insts.Moulin_majority_fullFieldScalar s s1
  let party ← link.Link.party link1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) made.mq
  let s2 := alloc.vec.Vec.deref v2
  let share_q ← moved.Moved.share moved1 s2
  let keys ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone link1.keys
  core.mem.drop made
  let s3 ←
    lift (Array.to_slice
      (Array.make 5#usize [
        key.CHECKED, key.COINS, key.LISTS, key.RANGE, key.TIES
        ]))
  let r ← link.Link.owes link1 s3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, l) ←
      key.store link1.line
        {
          «name» := link1.digest,
          committee,
          party,
          key := key1,
          origin := (alloc.vec.Vec.new Std.U8),
          share,
          share_q,
          keys
        }
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v3 ← rounds.empty wire.Name.Stored
      let y ←
        lift (Std.Array.to_slice
          (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let (r2, link2) ← link.Link.exchange { link1 with line := l } v3 ret
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v4 ←
          key_share.KeyShare.reported
            {
              «name» := link1.digest,
              committee,
              party,
              key := key1,
              origin := (alloc.vec.Vec.new Std.U8),
              share,
              share_q,
              keys
            }
        ok (core.result.Result.Ok v4, link2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
        ok (r3, link2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
      ok (r2, { link1 with line := l })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
    ok (r1, link1)

/-- [moulin_majority_full::key::keyed_late]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.keyed_late
  (link1 : link.Link) (made : key.Made)
  (wide : secret.Secret (alloc.vec.Vec Std.I128))
  (committee : key_share.Committee) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) End) × link.Link)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) made.tied
  let i ← fips.LEN_L
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
      v { «end» := i }
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) made.mb
  let s1 := alloc.vec.Vec.deref v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) made.mq
  let s2 := alloc.vec.Vec.deref v2
  let entry ← moved.hidden link1 s s1 s2 wide
  let (r, link2) ←
    key.open_key link.Link.Insts.Moulin_majority_fullOpenOpener link1 entry
      (some made)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (key1, moved1) := val
    key.keyed_store link2 made key1 moved1 committee
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
    ok (r1, link2)

/-- [moulin_majority_full::key::copied]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.copied
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len values
  let v := alloc.vec.Vec.with_capacity F i
  let copy ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  secret.SecretVec.extend_from_slice fieldScalarInst.zeroizeDefaultIsZeroesInst
    copy values

/-- [moulin_majority_full::key::{moulin_majority_full::key::Outputs}::kept]: loop body 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.Outputs.kept_loop.body
  (half : secret.Secret (alloc.vec.Vec field.Fp)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (gm : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gm)
  | some i =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) half
    let i1 ← count - 1#usize
    let i2 ← i1 - i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i2
    let gm1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes gm f
    ok (cont (iter1, gm1))

/-- [moulin_majority_full::key::{moulin_majority_full::key::Outputs}::kept]: loop 0:
    Source: 'moulin/majority-full/src/key.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.Outputs.kept_loop
  (iter : core.ops.range.Range Std.Usize)
  (half : secret.Secret (alloc.vec.Vec field.Fp)) (count : Std.Usize)
  (gm : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, gm1) => key.Outputs.kept_loop.body half count iter1 gm1)
    (iter, gm)

/-- [moulin_majority_full::key::{moulin_majority_full::key::Outputs}::kept]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.Outputs.kept
  (self : key.Outputs) (points : dealt.Points) (program1 : program.Program) :
  Result key.Made
  := do
  let tied ← dealt.Points.unmasked points program1 self.tied
  let half ← dealt.Points.unmasked points program1 self.half
  let bits ← dealt.Points.unmasked points program1 self.bits
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) half
  let count := alloc.vec.Vec.len v
  let i ← 2#usize * count
  let v1 := alloc.vec.Vec.with_capacity field.Fp i
  let gm ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) half
  let s := alloc.vec.Vec.deref v2
  let gm1 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes gm
      s
  let gm2 ←
    key.Outputs.kept_loop { start := 0#usize, «end» := count } half count gm1
  let (v3, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) gm2
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s2 ← ntt.inverse s1
  let v4 := deref_mut_back1 s2
  let gm3 := deref_mut_back v4
  let v5 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) gm3
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
      v5 { «end» := key.GRAM }
  let s4 ← key.copied field.Fp.Insts.Moulin_majority_fullFieldScalar s3
  let v6 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) points.kept
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
      v6 { «end» := moved.CHECKS }
  let s6 ← key.copied field.Fp.Insts.Moulin_majority_fullFieldScalar s5
  let v7 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) points.kept
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.Fp) v7 { start := moved.CHECKS }
  let s8 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) s7 { «end» := moved.OMEGA }
  let s9 ← key.copied field.Fp.Insts.Moulin_majority_fullFieldScalar s8
  let v8 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) points.kept_q
  let i1 ← moved.WIDE
  let s10 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fq)
      v8 { «end» := i1 }
  let s11 ← key.copied field.Fq.Insts.Moulin_majority_fullFieldScalar s10
  ok { tied, gm := s4, bits, mb := s6, omega := s9, mq := s11 }

/-- [moulin_majority_full::key::{moulin_majority_full::key::Outputs}::keep]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.Outputs.keep
  (self : key.Outputs) (points : dealt.Points) (program1 : program.Program) :
  Result key.Made
  := do
  key.Outputs.kept self points program1

/-- [moulin_majority_full::key::degree_holds]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.degree_holds
  (p : (key_share.Committee × (Array Std.U8 64#usize))) (degree : Std.Usize) :
  Result Unit
  := do
  let (committee, named) := p
  let hash1 ← key_share.Committee.hash committee
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 hash1 named
  let b1 : Bool ←
    if b
    then do
         let i ← key_share.Committee.f committee
         ok (i = degree)
    else ok false
  guard.hold b1

/-- [moulin_majority_full::key::commit_wide]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.commit_wide
  (link1 : link.Link) :
  Result ((core.result.Result (secret.Secret (alloc.vec.Vec Std.I128)) End) ×
    link.Link)
  := do
  let (r, link2) ← link.Link.commit link1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, l) ← link.line.Line.fresh link2.line hash.FOR_WIDE
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let dk ← engine.DrawKey.fresh val
      let (r2, l1) ← link.line.Line.filled l dk
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let g ← engine.widths.WIDE_MASK
        let g1 ← core.hint.black_box g
        let i ← moved.WIDE
        let wide ← engine.gauss.wide val1 (Rust.toStr "wide") 0#usize g1 i
        core.mem.drop val1
        ok (core.result.Result.Ok wide, { link2 with line := l1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (secret.Secret (alloc.vec.Vec Std.I128)) (core.convert.FromSame
            End) residual
        ok (r3, { link2 with line := l1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (secret.Secret (alloc.vec.Vec Std.I128)) (core.convert.FromSame End)
          residual
      ok (r2, { link2 with line := l })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (secret.Secret (alloc.vec.Vec Std.I128)) (core.convert.FromSame End)
        residual
    ok (r1, link2)

/-- [moulin_majority_full::key::keyed_early]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.keyed_early
  (link1 : link.Link) (task1 : task.Task) (committee : key_share.Committee) :
  Result ((core.result.Result (key.Made × (secret.Secret (alloc.vec.Vec
    Std.I128))) End) × link.Link)
  := do
  let i ← key_share.Committee.params committee
  let o ← params.named i
  let r ← core.option.Option.ok_or o End.NoRun
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
    let i1 ← quorum.Quorum.len q
    let i2 ← link.PAIR_KEY * i1
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
    let keys ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v
    let a := Array.repeat 2#usize committee
    let a1 ← key_share.Committee.hash committee
    let v1 ← key.first
    let (r1, link2) ←
      key.kem_exchange.exchange_keys link1 task1 (a, a1) v1 keys
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link2.quorum
      key.degree_holds (committee, task1.committee) q1.f
      let (r2, link3) ←
        prep.deal link.Link.Insts.Moulin_majority_fullPrepRunning link2
          dealt.Sizes.KEY (alloc.vec.Vec.new wire.Field) (alloc.vec.Vec.new
          (alloc.vec.Vec Std.U8))
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (points, program1, _) := val1
        let (r3, link4, program2) ←
          key.run_on link.Link.Insts.Moulin_majority_fullPrepRunning link3
            program1 val
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let made ← key.Outputs.keep val2 points program2
          let (checked, link5) ← engine.check.run link4 program2 points
          let (r4, link6) ← link.Link.note link5 key.CHECKED checked
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r5, link7) ← key.commit_wide link6
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              ok (core.result.Result.Ok (made, val3), link7)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (key.Made × (secret.Secret (alloc.vec.Vec Std.I128)))
                  (core.convert.FromSame End) residual
              ok (r6, link7)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (key.Made × (secret.Secret (alloc.vec.Vec Std.I128)))
                (core.convert.FromSame End) residual
            ok (r5, link6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (key.Made × (secret.Secret (alloc.vec.Vec Std.I128)))
              (core.convert.FromSame End) residual
          ok (r4, link4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (key.Made × (secret.Secret (alloc.vec.Vec Std.I128)))
            (core.convert.FromSame End) residual
        ok (r3, link3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (key.Made × (secret.Secret (alloc.vec.Vec Std.I128)))
          (core.convert.FromSame End) residual
      ok (r2, link2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (key.Made × (secret.Secret (alloc.vec.Vec Std.I128)))
        (core.convert.FromSame End) residual
    ok (r1, link1)

/-- [moulin_majority_full::key::generate_on]:
    Source: 'moulin/majority-full/src/key.rs' -/
def _root_.moulin_majority_full.key.generate_on
  (link1 : link.Link) (task1 : task.Task) (committee : key_share.Committee) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) End) × link.Link)
  := do
  let (r, link2) ← key.keyed_early link1 task1 committee
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (made, wide) := val
    key.keyed_late link2 made wide committee
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
    ok (r1, link2)

end moulin_majority_full
