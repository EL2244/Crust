-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.EngineCheck
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hadamard
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.PackedClaims
import Rust.MoulinMajorityFull.Funs.PackedProducts
import Rust.MoulinMajorityFull.Funs.PackedProgram
import Rust.MoulinMajorityFull.Funs.PackedWeights
import Rust.MoulinMajorityFull.Funs.Program
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.PackedCheck
import Rust.MoulinMajorityFull.Types.PackedClaims
import Rust.MoulinMajorityFull.Types.PackedProgram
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

/-- [moulin_majority_full::packed::check::starts]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.starts
  (k1 : Std.Usize) : Result (Array Std.Usize 3#usize) := do
  let i ← 16#usize * k1
  let i1 ← i + 16#usize
  let i2 ← 16#usize * k1
  let i3 ← i2 + 32#usize
  ok (Array.make 3#usize [ 32#usize, i1, i3 ])

/-- [moulin_majority_full::packed::check::unmasked]: loop body 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.check.unmasked_loop.body
  (sums : Slice field.Fp) (masks : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (h : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))) (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some e =>
    let e1 ←
      field.Ext.at 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar sums e
    let e2 ←
      field.Ext.at 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar masks e
    let e3 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e1 e2
    let h1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) h e3
    ok (cont (iter1, h1))

/-- [moulin_majority_full::packed::check::unmasked]: loop 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.check.unmasked_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice field.Fp)
  (masks : Slice field.Fp)
  (h : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  loop
    (fun (iter1, h1) => packed.check.unmasked_loop.body sums masks iter1 h1)
    (iter, h)

/-- [moulin_majority_full::packed::check::unmasked]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.unmasked
  (sums : Slice field.Fp) (masks : Slice field.Fp) :
  Result (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let i := Slice.len sums
  let i1 ← i / 8#usize
  let v := alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) i1
  let h ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) v
  let i2 := Slice.len sums
  let i3 ← i2 / 8#usize
  packed.check.unmasked_loop { start := 0#usize, «end» := i3 } sums masks h

/-- [moulin_majority_full::packed::check::last_entry]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.last_entry
  (folded : packed.check.Folded) (own : Slice field.Fp) (sums : Slice field.Fp)
  (r : field.Ext field.Fp 8#usize 7#usize) (a : Array Std.Usize 2#usize)
  (fits : Array (secret.Secret (alloc.vec.Vec Std.U8)) 3#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let k1 ← Array.index_usize a 0#usize
  let k2 ← Array.index_usize a 1#usize
  let v ← engine.check.integers_as_points k2
  let s := alloc.vec.Vec.deref v
  let weights ← engine.check.weights_at r s
  let v1 := alloc.vec.Vec.with_capacity field.Fp 16#usize
  let left ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let s1 := alloc.vec.Vec.deref weights
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) folded.x
  let s2 := alloc.vec.Vec.deref v2
  let e ← engine.check.inner s1 s2
  let s3 ← lift (Array.to_slice e)
  let left1 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
      left s3
  let s4 := alloc.vec.Vec.deref weights
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) folded.y
  let s5 := alloc.vec.Vec.deref v3
  let e1 ← engine.check.inner s4 s5
  let s6 ← lift (Array.to_slice e1)
  let left2 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
      left1 s6
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) left2
  let s7 := alloc.vec.Vec.deref v4
  let v5 ← wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s7
  let s8 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v5
  let v6 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s8
  let s9 := alloc.vec.Vec.deref v6
  let s10 ← Array.index_usize fits 0#usize
  let v7 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s10
  let s11 := alloc.vec.Vec.deref v7
  let entry ← engine.check.joined s9 s11
  let v8 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) folded.z
  let b ← alloc.vec.Vec.is_empty Global v8
  if b
  then ok entry
  else
    let entry1 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) entry
    let a1 ← packed.check.starts k1
    let i ← Array.index_usize a1 2#usize
    let s12 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) own
        { start := i }
    let h ← packed.check.unmasked sums s12
    let i1 ← 2#usize * k2
    let v9 ← engine.check.integers_as_points i1
    let s13 := alloc.vec.Vec.deref v9
    let all ← engine.check.weights_at r s13
    let v10 := alloc.vec.Vec.with_capacity field.Fp 24#usize
    let kept ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) v10
    let s14 := alloc.vec.Vec.deref weights
    let v11 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) folded.xk
    let s15 := alloc.vec.Vec.deref v11
    let e2 ← engine.check.inner s14 s15
    let s16 ← lift (Array.to_slice e2)
    let kept1 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        kept s16
    let s17 := alloc.vec.Vec.deref weights
    let v12 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) folded.yk
    let s18 := alloc.vec.Vec.deref v12
    let e3 ← engine.check.inner s17 s18
    let s19 ← lift (Array.to_slice e3)
    let kept2 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        kept1 s19
    let e4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) all 0#usize
    let v13 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) h
    let e5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v13 0#usize
    let e6 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e4 e5
    let e7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) all 1#usize
    let v14 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) folded.z
    let e8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v14 0#usize
    let v15 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) h
    let s20 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) v15
        { start := 1#usize, «end» := k2 }
    let e9 ← engine.check.less e8 s20
    let e10 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e7 e9
    let e11 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e6 e10
    let s21 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) all { start := 2#usize }
    let v16 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) h
    let s22 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) v16 { start := 1#usize }
    let e12 ← engine.check.inner s21 s22
    let e13 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e11 e12
    let s23 ← lift (Array.to_slice e13)
    let kept3 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        kept2 s23
    let v17 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) entry1
    let s24 := alloc.vec.Vec.deref v17
    let v18 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) kept3
    let s25 := alloc.vec.Vec.deref v18
    let v19 ←
      wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s25
    let s26 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v19
    let v20 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s26
    let s27 := alloc.vec.Vec.deref v20
    let v21 ← engine.check.joined s24 s27
    let entry2 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v21
    let v22 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) entry2
    let s28 := alloc.vec.Vec.deref v22
    let s29 ← Array.index_usize fits 1#usize
    let v23 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s29
    let s30 := alloc.vec.Vec.deref v23
    let v24 ← engine.check.joined s28 s30
    let entry3 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v24
    let v25 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) entry3
    let s31 := alloc.vec.Vec.deref v25
    let s32 ← Array.index_usize fits 2#usize
    let v26 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s32
    let s33 := alloc.vec.Vec.deref v26
    engine.check.joined s31 s33

/-- [moulin_majority_full::packed::check::last_step]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.last_step
  (folded : Option packed.check.Folded) (packed1 : packed.program.Packed)
  (own : Slice field.Fp) (sums : Slice field.Fp)
  (coins : ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext field.Fq 16#usize
  5#usize) × (field.Ext field.Fp 8#usize 7#usize)))
  (sizes : Array Std.Usize 2#usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  match folded with
  | none => ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  | some folded1 =>
    let (e, e1, e2) := coins
    let a ← packed.program.Packed.fits packed1 e e1
    let v ← packed.check.last_entry folded1 own sums e2 sizes a
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
        Std.U8) 1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::packed::check::padded_over_s]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.padded_over_s
  (link1 : link.Link) (values : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (v, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) values
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ←
    link.Link.pad_run field.Fp.Insts.Moulin_majority_fullFieldScalar link1
      (Rust.toStr "show pad") link1.round quorum.Side.Old s
  let v1 := deref_mut_back1 s1
  let values1 := deref_mut_back v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
  let s2 := alloc.vec.Vec.deref v2
  wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s2

/-- [moulin_majority_full::packed::check::pair_at]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.pair_at
  (values : Slice field.Fp) (e : Std.Usize) :
  Result (Array (field.Ext field.Fp 8#usize 7#usize) 2#usize)
  := do
  let e1 ←
    field.Ext.at 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar
      values e
  let i ← e + 1#usize
  let e2 ←
    field.Ext.at 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar
      values i
  ok (Array.make 2#usize [ e1, e2 ])

/-- [moulin_majority_full::packed::check::both_sent]: loop body 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.check.both_sent_loop.body
  (mu : field.Ext field.Fp 8#usize 7#usize)
  (first : Slice (field.Ext field.Fp 8#usize 7#usize)) (weight : field.Fp)
  (second : Slice (field.Ext field.Fp 8#usize 7#usize))
  (masks : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (values : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some e =>
    let e1 ← Slice.index_usize first e
    let sum ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar mu e1
    let i := Slice.len second
    let sum1 ←
      if e < i
      then
        do
        let e2 ← Slice.index_usize second e
        let e3 ←
          field.Ext.at 8#usize 7#usize
            field.Fp.Insts.Moulin_majority_fullFieldScalar masks e
        let e4 ←
          field.Ext.Insts.CoreOpsArithSubExtExt.sub
            field.Fp.Insts.Moulin_majority_fullFieldScalar e2 e3
        let e5 ←
          field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar e4
            weight
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar sum e5
      else ok sum
    let s ← lift (Array.to_slice sum1)
    let values1 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        values s
    ok (cont (iter1, values1))

/-- [moulin_majority_full::packed::check::both_sent]: loop 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.check.both_sent_loop
  (iter : core.ops.range.Range Std.Usize)
  (mu : field.Ext field.Fp 8#usize 7#usize)
  (first : Slice (field.Ext field.Fp 8#usize 7#usize)) (weight : field.Fp)
  (second : Slice (field.Ext field.Fp 8#usize 7#usize))
  (masks : Slice field.Fp) (values : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, values1) => packed.check.both_sent_loop.body mu first weight
      second masks iter1 values1)
    (iter, values)

/-- [moulin_majority_full::packed::check::both_sent]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.both_sent
  (mu : field.Ext field.Fp 8#usize 7#usize)
  (first : Slice (field.Ext field.Fp 8#usize 7#usize)) (weight : field.Fp)
  (second : Slice (field.Ext field.Fp 8#usize 7#usize))
  (masks : Slice field.Fp) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len first
  let i1 ← 8#usize * i
  let v := alloc.vec.Vec.with_capacity field.Fp i1
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i2 := Slice.len first
  packed.check.both_sent_loop { start := 0#usize, «end» := i2 } mu first weight
    second masks values

/-- [moulin_majority_full::packed::check::second_sums]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.second_sums
  (lists : packed.check.Lists) (own : Slice field.Fp) (pair : Slice field.Fp)
  (sums : Slice field.Fp) (r : field.Ext field.Fp 8#usize 7#usize)
  (k1 : Std.Usize) :
  Result (packed.check.Folded × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let p ← engine.check.roots_as_points k1
  let «at» ← packed.check.starts k1
  let (pieces, all) := p
  let s := alloc.vec.Vec.deref pieces
  let weights ← engine.check.weights_at r s
  let s1 := alloc.vec.Vec.deref weights
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.first.x
  let s2 := alloc.vec.Vec.deref v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) lists.first.y
  let s3 := alloc.vec.Vec.deref v1
  let s4 := alloc.vec.Vec.deref lists.first.tail
  let a ← packed.check.pair_at pair 0#usize
  let (x, y) ← packed.products.tailed_fold s1 s2 s3 lists.first.at s4 a
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) x
  let s5 := alloc.vec.Vec.deref v2
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) y
  let s6 := alloc.vec.Vec.deref v3
  let products ← engine.check.second_products s5 s6
  let empty ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) (alloc.vec.Vec.new
      (field.Ext field.Fp 8#usize 7#usize))
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.z
  let b ← alloc.vec.Vec.is_empty Global v4
  if b
  then
    let v5 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.mu
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v5 0#usize
    let v6 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) products
    let s7 := alloc.vec.Vec.deref v6
    let s8 ←
      lift (Array.to_slice
        (Std.Array.empty (field.Ext field.Fp 8#usize 7#usize)))
    let s9 ← lift (Array.to_slice (Std.Array.empty field.Fp))
    let sent ← packed.check.both_sent e s7 field.Fp.ZERO s8 s9
    let s10 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) (alloc.vec.Vec.new
        (field.Ext field.Fp 8#usize 7#usize))
    ok ({ x, y, xk := empty, yk := s10, z := lists.z }, sent)
  else
    let i ← Array.index_usize «at» 0#usize
    let s7 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) own
        { start := i }
    let h ← packed.check.unmasked sums s7
    let s8 := alloc.vec.Vec.deref all
    let moved1 ← engine.check.weights_at r s8
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) moved1 0#usize
    let v5 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.z
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v5 0#usize
    let v6 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) h
    let i1 ← k1 - 1#usize
    let s9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) v6 { «end» := i1 }
    let e2 ← engine.check.less e1 s9
    let e3 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e e2
    let s10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        (field.Ext field.Fp 8#usize 7#usize)) moved1 { start := 1#usize }
    let v7 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) h
    let s11 := alloc.vec.Vec.deref v7
    let e4 ← engine.check.inner s10 s11
    let e5 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e3 e4
    let (v8, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v8 0#usize
    let s12 := alloc.vec.Vec.deref weights
    let v9 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.xk
    let s13 := alloc.vec.Vec.deref v9
    let v10 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) lists.yk
    let s14 := alloc.vec.Vec.deref v10
    let i2 ← Array.index_usize «at» 1#usize
    let i3 ← i2 / 8#usize
    let a1 ← packed.check.pair_at own i3
    let (xk, yk) ← engine.check.fold s12 s13 s14 a1
    let v11 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) xk
    let s15 := alloc.vec.Vec.deref v11
    let v12 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) yk
    let s16 := alloc.vec.Vec.deref v12
    let kept ← engine.check.second_products s15 s16
    let v13 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.mu
    let e6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v13 0#usize
    let v14 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) products
    let s17 := alloc.vec.Vec.deref v14
    let v15 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) lists.weight
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v15
        0#usize
    let v16 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) kept
    let s18 := alloc.vec.Vec.deref v16
    let i4 ← Array.index_usize «at» 2#usize
    let s19 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) own
        { start := i4 }
    let sent ← packed.check.both_sent e6 s17 f s18 s19
    let v17 := index_mut_back e5
    let z := deref_mut_back v17
    ok ({ x, y, xk, yk, z }, sent)

/-- [moulin_majority_full::packed::check::second_step]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.second_step
  (link1 : Option link.Link) (lists : Option packed.check.Lists)
  (own : Slice field.Fp) (pair : Slice field.Fp) (sums : Slice field.Fp)
  (r : field.Ext field.Fp 8#usize 7#usize) (k1 : Std.Usize) :
  Result ((Option packed.check.Folded) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  match lists with
  | none => ok (none, alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  | some lists1 =>
    match link1 with
    | none => ok (none, alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    | some link2 =>
      let (folded, sent) ← packed.check.second_sums lists1 own pair sums r k1
      let v ← packed.check.padded_over_s link2 sent
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (some folded, ret)

/-- [moulin_majority_full::packed::check::slot_points]: loop body 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.check.slot_points_loop.body
  (iter : core.ops.range.Range Std.Usize) (slots : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let i ← lift (UScalar.hcast .I64 s)
    let i1 ← 128#i64 + i
    let f ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i1
    let slots1 ← alloc.vec.Vec.push slots f
    ok (cont (iter1, slots1))

/-- [moulin_majority_full::packed::check::slot_points]: loop 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.check.slot_points_loop
  (iter : core.ops.range.Range Std.Usize) (slots : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, slots1) => packed.check.slot_points_loop.body iter1 slots1)
    (iter, slots)

/-- [moulin_majority_full::packed::check::slot_points]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.slot_points
  (k : Std.Usize) : Result (alloc.vec.Vec field.Fp) := do
  let slots := alloc.vec.Vec.with_capacity field.Fp k
  let slots1 ← alloc.vec.Vec.push slots field.Fp.ZERO
  packed.check.slot_points_loop { start := 1#usize, «end» := k } slots1

/-- [moulin_majority_full::packed::check::weighed]: loop body 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.check.weighed_loop.body
  (first : packed.claims.FirstPart) (iter : core.ops.range.Range Std.Usize)
  (xk : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
    (packed.claims.FirstPart × (secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, xk))
  | some i =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) xk
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v i
    let e1 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar first.top e
    let (v1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) xk
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v1 i
    let v2 := index_mut_back e1
    let xk1 := deref_mut_back v2
    ok (cont (iter1, xk1))

/-- [moulin_majority_full::packed::check::weighed]: loop 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.check.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (first : packed.claims.FirstPart)
  (xk : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) :
  Result (packed.claims.FirstPart × (secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))))
  := do
  loop
    (fun (iter1, xk1) => packed.check.weighed_loop.body first iter1 xk1)
    (iter, xk)

/-- [moulin_majority_full::packed::check::weighed]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.weighed
  (packed1 : packed.program.Packed) (link1 : link.Link)
  (coins : Array (field.Ext field.Fp 8#usize 7#usize) 2#usize) (k : Std.Usize)
  (length : Std.Usize) :
  Result (packed.check.Lists × packed.program.Packed)
  := do
  let r ← Array.index_usize coins 0#usize
  let e ← Array.index_usize coins 1#usize
  let factors ← packed.weights.slot_factors e k
  let slots ← packed.check.slot_points k
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let i ← quorum.Quorum.point q link1.place
  let i1 ← lift (UScalar.hcast .I64 i)
  let «at» ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i1
  let s := alloc.vec.Vec.deref factors
  let s1 := alloc.vec.Vec.deref slots
  let first ←
    packed.claims.first_part
      packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals
      packed1 r s s1 «at» length
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let v ← quorum.Quorum.points q1 quorum.Side.Old
  let s2 := alloc.vec.Vec.deref v
  let v1 ← shamir.numbers field.Fp.Insts.Moulin_majority_fullFieldScalar s2
  let s3 := alloc.vec.Vec.deref v1
  let s4 := alloc.vec.Vec.deref slots
  let s5 := alloc.vec.Vec.deref factors
  let slot_weight ← packed.weights.mu s3 «at» s4 s5
  let q2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let v2 ← quorum.Quorum.points q2 quorum.Side.Dealers
  let s6 := alloc.vec.Vec.deref v2
  let v3 ← shamir.numbers field.Fp.Insts.Moulin_majority_fullFieldScalar s6
  let s7 := alloc.vec.Vec.deref v3
  let weight ← packed.weights.at_zero s7 «at»
  let q3 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let b ← quorum.Quorum.has q3 quorum.Side.Signers link1.place
  if b
  then
    let (p, packed2) ← packed.program.Packed.take_summed packed1
    let (xk, yk, z) ← program.Program.weigh p r length
    let v4 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) xk
    let i2 := alloc.vec.Vec.len v4
    let (first1, xk1) ←
      packed.check.weighed_loop { start := 0#usize, «end» := i2 } first xk
    let v5 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) first1.z
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v5 0#usize
    let v6 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) z
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v6 0#usize
    let e3 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar first1.top e2
    let e4 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar e1 e3
    let (v7, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v7 0#usize
    let v8 := index_mut_back e4
    let z1 := deref_mut_back v8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ slot_weight ] : Array
        (field.Ext field.Fp 8#usize 7#usize) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let s8 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) ret
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ weight ] : Array field.Fp
        1#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    let s9 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) ret1
    ok ({ first := first1, xk := xk1, yk, z := z1, mu := s8, weight := s9 },
      packed2)
  else
    let xk ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) (alloc.vec.Vec.new
        (field.Ext field.Fp 8#usize 7#usize))
    let yk ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fp)
    let z ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) (alloc.vec.Vec.new
        (field.Ext field.Fp 8#usize 7#usize))
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ slot_weight ] : Array
        (field.Ext field.Fp 8#usize 7#usize) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let s8 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) ret
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ weight ] : Array field.Fp
        1#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    let s9 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) ret1
    ok ({ first, xk, yk, z, mu := s8, weight := s9 }, packed1)

/-- [moulin_majority_full::packed::check::first_sums]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.first_sums
  (lists : packed.check.Lists) (own : Slice field.Fp) (k1 : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.first.x
  let s := alloc.vec.Vec.deref v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) lists.first.y
  let s1 := alloc.vec.Vec.deref v1
  let s2 := alloc.vec.Vec.deref lists.first.tail
  let products ← packed.products.tailed_products k1 s s1 lists.first.at s2
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.z
  let b ← alloc.vec.Vec.is_empty Global v2
  if b
  then
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.mu
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v3 0#usize
    let v4 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) products
    let s3 := alloc.vec.Vec.deref v4
    let s4 ←
      lift (Array.to_slice
        (Std.Array.empty (field.Ext field.Fp 8#usize 7#usize)))
    let s5 ← lift (Array.to_slice (Std.Array.empty field.Fp))
    packed.check.both_sent e s3 field.Fp.ZERO s4 s5
  else
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.xk
    let s3 := alloc.vec.Vec.deref v3
    let v4 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) lists.yk
    let s4 := alloc.vec.Vec.deref v4
    let kept ← engine.check.first_products k1 s3 s4
    let v5 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) lists.mu
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v5 0#usize
    let v6 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) products
    let s5 := alloc.vec.Vec.deref v6
    let v7 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) lists.weight
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v7
        0#usize
    let v8 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) kept
    let s6 := alloc.vec.Vec.deref v8
    let a ← packed.check.starts k1
    let i ← Array.index_usize a 0#usize
    let s7 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) own
        { start := i }
    packed.check.both_sent e s5 f s6 s7

/-- [moulin_majority_full::packed::check::first_step]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.first_step
  (link1 : Option link.Link) (packed1 : packed.program.Packed)
  (own : Slice field.Fp)
  (coins : Array (field.Ext field.Fp 8#usize 7#usize) 2#usize) (k : Std.Usize)
  (k1 : Std.Usize) (k2 : Std.Usize) :
  Result (((Option packed.check.Lists) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) × packed.program.Packed)
  := do
  match link1 with
  | none => ok ((none, alloc.vec.Vec.new (alloc.vec.Vec Std.U8)), packed1)
  | some link2 =>
    let i ← k1 * k2
    let (lists, packed2) ← packed.check.weighed packed1 link2 coins k i
    let s ← packed.check.first_sums lists own k1
    let sent ← packed.check.padded_over_s link2 s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ sent ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok ((some lists, ret), packed2)

/-- [moulin_majority_full::packed::check::taken]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.taken
  (packed1 : packed.program.Packed) (sizes : Array Std.Usize 2#usize) :
  Result (((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq))) ×
    packed.program.Packed)
  := do
  let (own, packed2) ← packed.program.Packed.take_check packed1 sizes
  let packed3 ← packed.program.Packed.close packed2
  ok (own, packed3)

/-- [moulin_majority_full::packed::check::first_listed]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.first_listed
  (first : alloc.vec.Vec Std.U8) (own : Slice field.Fp) (rq : Slice field.Fq) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) first
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.Fp) own { start := 8#usize, «end» := 16#usize }
  let v1 ← wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s2
  let s3 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s3
  let s4 := alloc.vec.Vec.deref v2
  let v3 ← engine.check.joined s1 s4
  let both ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v3
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) both
  let s5 := alloc.vec.Vec.deref v4
  let v5 ← wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar rq
  let s6 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v5
  let v6 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s6
  let s7 := alloc.vec.Vec.deref v6
  engine.check.joined s5 s7

/-- [moulin_majority_full::packed::check::listed_coins]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.listed_coins
  (link1 : Option link.Link) (own : Slice field.Fp) (rq : Slice field.Fq)
  (n : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  match link1 with
  | none => ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  | some link2 =>
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link2.quorum
    let b ← quorum.Quorum.is_dealer q link2.place
    let entry ←
      if b
      then
        do
        let b1 ← core.slice.Slice.is_empty own
        if b1
        then ok (alloc.vec.Vec.new Std.U8)
        else
          let first ←
            if n = 0#usize
            then ok 0#usize
            else do
                 let i ← 8#usize * n
                 i + 8#usize
          let i ← first + 8#usize
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) own
              { start := first, «end» := i }
          let entry1 ←
            wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
          if n = 0#usize
          then packed.check.first_listed entry1 own rq
          else ok entry1
      else ok (alloc.vec.Vec.new Std.U8)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ entry ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::packed::check::value_at]: loop body 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.check.value_at_loop.body
  (coefficients : Slice field.Fp) (x : field.Fp) (value : field.Fp)
  (c : Std.Usize) :
  Result (ControlFlow (field.Fp × Std.Usize) field.Fp)
  := do
  if c > 0#usize
  then
    let c1 ← c - 1#usize
    let f ← field.Fp.Insts.CoreOpsArithMulFpFp.mul value x
    let f1 ← Slice.index_usize coefficients c1
    let value1 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    ok (cont (value1, c1))
  else ok (done value)

/-- [moulin_majority_full::packed::check::value_at]: loop 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.check.value_at_loop
  (coefficients : Slice field.Fp) (x : field.Fp) (value : field.Fp)
  (c : Std.Usize) :
  Result field.Fp
  := do
  loop
    (fun (value1, c1) => packed.check.value_at_loop.body coefficients x value1
      c1)
    (value, c)

/-- [moulin_majority_full::packed::check::value_at]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.value_at
  (coefficients : Slice field.Fp) (x : field.Fp) : Result field.Fp := do
  let c := Slice.len coefficients
  packed.check.value_at_loop coefficients x field.Fp.ZERO c

/-- [moulin_majority_full::packed::check::over_slots_fitted]: loop body 1:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.check.over_slots_fitted_loop0_loop0.body
  (degree : Std.Usize) (slots : Slice field.Fp)
  (coefficients : alloc.vec.Vec field.Fp) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Array field.Fp 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.Fp
    16#usize)) (Array field.Fp 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some g =>
    let i ← degree + 1#usize
    let i1 ← i * g
    let i2 ← degree + 1#usize
    let i3 ← g + 1#usize
    let i4 ← i2 * i3
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp)
        coefficients { start := i1, «end» := i4 }
    let f ← Slice.index_usize slots s
    let f1 ← packed.check.value_at s1 f
    let a ← Array.update «at» g f1
    ok (cont (iter1, a))

/-- [moulin_majority_full::packed::check::over_slots_fitted]: loop 1:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.check.over_slots_fitted_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (slots : Slice field.Fp) (coefficients : alloc.vec.Vec field.Fp)
  (s : Std.Usize) («at» : Array field.Fp 16#usize) :
  Result (Array field.Fp 16#usize)
  := do
  loop
    (fun (iter1, at1) => packed.check.over_slots_fitted_loop0_loop0.body degree
      slots coefficients s iter1 at1)
    (iter, «at»)

/-- [moulin_majority_full::packed::check::over_slots_fitted]: loop body 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.check.over_slots_fitted_loop0.body
  (degree : Std.Usize) (slots : Slice field.Fp)
  (coefficients : alloc.vec.Vec field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.Ext field.Fp 8#usize 7#usize))) (alloc.vec.Vec (field.Ext field.Fp
    8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some s =>
    let «at» := Array.repeat 16#usize field.Fp.ZERO
    let at1 ←
      packed.check.over_slots_fitted_loop0_loop0
        { start := 0#usize, «end» := 16#usize } degree slots coefficients s
        «at»
    let s1 ← lift (Array.to_slice at1)
    let e ←
      field.Ext.at 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar s1 0#usize
    let s2 ← lift (Array.to_slice at1)
    let e1 ←
      field.Ext.at 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar s2 1#usize
    let e2 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e e1
    let products1 ← alloc.vec.Vec.push products e2
    ok (cont (iter1, products1))

/-- [moulin_majority_full::packed::check::over_slots_fitted]: loop 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.check.over_slots_fitted_loop0
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (slots : Slice field.Fp) (coefficients : alloc.vec.Vec field.Fp)
  (products : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, products1) => packed.check.over_slots_fitted_loop0.body degree
      slots coefficients iter1 products1)
    (iter, products)

/-- [moulin_majority_full::packed::check::over_slots_fitted]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.over_slots_fitted
  (parties : Slice Std.U8) (degree : Std.Usize) (rows : Slice field.Fp)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (slots : Slice field.Fp) :
  Result (Option (field.Ext field.Fp 8#usize 7#usize))
  := do
  let f ←
    shamir.Fit.coefficients field.Fp.Insts.Moulin_majority_fullFieldScalar
      parties degree
  let o ← shamir.Fit.open field.Fp.Insts.Moulin_majority_fullFieldScalar f rows
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len slots
    let products :=
      alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) i
    let i1 := Slice.len slots
    let products1 ←
      packed.check.over_slots_fitted_loop0 { start := 0#usize, «end» := i1 }
        degree slots val products
    let s := alloc.vec.Vec.deref products1
    let e ← packed.weights.over_slots factors s
    ok (some e)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (field.Ext field.Fp 8#usize 7#usize) residual

/-- [moulin_majority_full::packed::check::gate_at]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.gate_at
  (parties : Slice Std.U8) (signers : Slice Std.U8) (d : Std.Usize)
  (f : Std.Usize) (k : Std.Usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (rows : packed.check.GateRows) :
  Result (core.result.Result Unit End)
  := do
  let s := alloc.vec.Vec.deref rows.first
  let v ← packed.check.slot_points k
  let s1 := alloc.vec.Vec.deref v
  let first ← packed.check.over_slots_fitted parties d s factors s1
  let f1 ←
    shamir.Fit.at_zero field.Fp.Insts.Moulin_majority_fullFieldScalar signers f
  let s2 := alloc.vec.Vec.deref rows.kept
  let kept ←
    shamir.Fit.open field.Fp.Insts.Moulin_majority_fullFieldScalar f1 s2
  let holds1 : Bool ←
    match first with
    | none => ok false
    | some slots =>
      match kept with
      | none => ok false
      | some kept1 =>
        do
        let s3 := alloc.vec.Vec.deref kept1
        let e ←
          field.Ext.at 8#usize 7#usize
            field.Fp.Insts.Moulin_majority_fullFieldScalar s3 0#usize
        let s4 := alloc.vec.Vec.deref kept1
        let e1 ←
          field.Ext.at 8#usize 7#usize
            field.Fp.Insts.Moulin_majority_fullFieldScalar s4 1#usize
        let e2 ←
          field.Ext.Insts.CoreOpsArithMulExtExt.mul
            field.Fp.Insts.Moulin_majority_fullFieldScalar e e1
        let e3 ←
          field.Ext.Insts.CoreOpsArithAddExtExt.add
            field.Fp.Insts.Moulin_majority_fullFieldScalar slots e2
        let s5 := alloc.vec.Vec.deref kept1
        let e4 ←
          field.Ext.at 8#usize 7#usize
            field.Fp.Insts.Moulin_majority_fullFieldScalar s5 2#usize
        field.Ext.Insts.CoreCmpPartialEqExt.eq
          field.Fp.Insts.CoreCmpPartialEqFp e3 e4
  let r ← check Test.Products holds1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let f2 ←
      shamir.Fit.at_zero field.Fp.Insts.Moulin_majority_fullFieldScalar parties
        d
    let s3 := alloc.vec.Vec.deref rows.plain
    let o ←
      shamir.Fit.open field.Fp.Insts.Moulin_majority_fullFieldScalar f2 s3
    let plain := core.option.Option.is_some o
    let f3 ←
      shamir.Fit.at_zero field.Fp.Insts.Moulin_majority_fullFieldScalar signers
        f
    let s4 := alloc.vec.Vec.deref rows.kept_p
    let o1 ←
      shamir.Fit.open field.Fp.Insts.Moulin_majority_fullFieldScalar f3 s4
    let kept_p := core.option.Option.is_some o1
    let f4 ←
      shamir.Fit.at_zero field.Fq.Insts.Moulin_majority_fullFieldScalar signers
        f
    let s5 := alloc.vec.Vec.deref rows.kept_q
    let o2 ←
      shamir.Fit.open field.Fq.Insts.Moulin_majority_fullFieldScalar f4 s5
    let kept_q := core.option.Option.is_some o2
    let kept_q1 : Bool ←
      if plain
      then if kept_p
           then ok kept_q
           else ok false
      else ok false
    check Test.DealtDegree kept_q1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame End) residual

/-- [moulin_majority_full::packed::check::gate_holds]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.gate_holds
  (parties : Slice Std.U8) (signers : Slice Std.U8) (f : Std.Usize)
  (k : Std.Usize) (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (rows : packed.check.GateRows) :
  Result (core.result.Result Unit End)
  := do
  let i ← f + k
  let d ← i - 1#usize
  packed.check.gate_at parties signers d f k factors rows

/-- [moulin_majority_full::packed::check::rows_of]: loop body 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.check.rows_of_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (received : link.received.Received) (k : Std.Usize) (quorum1 : quorum.Quorum)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some place =>
    let f ← link.received.Received.field received 0#usize
    let forms ← wire.Field.entry_of f quorum1 place
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice wire.Vector) forms
        { «end» := k }
    let start ← wire.len s
    let s1 ← link.received.Received.entry received 0#usize place
    let v ← Slice.index_usize forms k
    let i ← wire.Vector.len v
    let i1 ← start + i
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) s1 { start, «end» := i1 }
    let rows1 ← wire.read_into fieldScalarInst s2 rows
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::packed::check::rows_of]: loop 0:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.check.rows_of_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (received : link.received.Received)
  (k : Std.Usize) (quorum1 : quorum.Quorum) (rows : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, rows1) => packed.check.rows_of_loop.body fieldScalarInst
      received k quorum1 iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::packed::check::rows_of]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.rows_of
  {F : Type} (fieldScalarInst : field.Scalar F)
  (received : link.received.Received) (side : quorum.Side) (k : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let quorum1 ← link.received.Received.impl.quorum received
  let iter ← quorum.Quorum.places quorum1 side
  packed.check.rows_of_loop fieldScalarInst iter received k quorum1
    (alloc.vec.Vec.new F)

/-- [moulin_majority_full::packed::check::gated]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.gated
  (received : link.received.Received) (k : Std.Usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (core.result.Result Unit End)
  := do
  let quorum1 ← link.received.Received.impl.quorum received
  let v ←
    packed.check.rows_of field.Fp.Insts.Moulin_majority_fullFieldScalar
      received quorum.Side.Old 0#usize
  let v1 ←
    packed.check.rows_of field.Fp.Insts.Moulin_majority_fullFieldScalar
      received quorum.Side.Old 1#usize
  let v2 ←
    packed.check.rows_of field.Fp.Insts.Moulin_majority_fullFieldScalar
      received quorum.Side.Signers 2#usize
  let v3 ←
    packed.check.rows_of field.Fp.Insts.Moulin_majority_fullFieldScalar
      received quorum.Side.Signers 3#usize
  let v4 ←
    packed.check.rows_of field.Fq.Insts.Moulin_majority_fullFieldScalar
      received quorum.Side.Signers 4#usize
  let v5 ← quorum.Quorum.points quorum1 quorum.Side.Old
  let s := alloc.vec.Vec.deref v5
  let v6 ← quorum.Quorum.points quorum1 quorum.Side.Signers
  let s1 := alloc.vec.Vec.deref v6
  packed.check.gate_holds s s1 quorum1.f k factors
    { first := v, plain := v1, kept := v2, kept_p := v3, kept_q := v4 }

/-- [moulin_majority_full::packed::check::gate]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.gate : Result (alloc.vec.Vec wire.Field) := do
  let p ← wire.Vector.values 8#usize
  let q ← wire.Vector.values_q 16#usize
  let v ← wire.Vector.values 16#usize
  let v1 ← wire.Vector.values 24#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 5#usize [ v, p, v1, p, q ] : Array
      wire.Vector 5#usize))
  let ret := alloc.slice.Slice.into_vec y
  let f ← wire.Field.of (wire.Route.Echo wire.Name.Gate) ret
  let v2 ← wire.Vector.values 16#usize
  let y1 ←
    lift (Std.Array.to_slice (Array.make 2#usize [ v2, p ] : Array wire.Vector
      2#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let f1 ← wire.Field.with_other_entry f ret1
  let y2 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y2)

/-- [moulin_majority_full::packed::check::summed]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.summed
  (count : Std.Usize) : Result (alloc.vec.Vec wire.Field) := do
  let i ← 8#usize * count
  let f ← wire.Field.values i
  let f1 ← wire.Field.impl.from f quorum.Side.Old
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::packed::check::coin]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.coin : Result (alloc.vec.Vec wire.Field) := do
  let v ← wire.Vector.values 8#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array wire.Vector
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let f ← wire.Field.of wire.Route.Listed ret
  let f1 ← wire.Field.impl.from f quorum.Side.Dealers
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [moulin_majority_full::packed::check::packed_products]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.packed_products
  (attempts : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  let c ← core.num.Usize.div_ceil hadamard.SYLVESTER k
  let groups ← core.num.Usize.div_ceil attempts k
  let i ← 82#usize * 11#usize
  let i1 ← i * c
  let i2 ← i1 * attempts
  let i3 ← 3457#usize * groups
  let i4 ← i2 + i3
  let i5 ← i4 + c
  let first ← i5 + 1#usize
  let i6 ← 2816#usize * attempts
  if first > i6
  then ok first
  else 2816#usize * attempts

/-- [moulin_majority_full::packed::check::second_fold]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.second_fold
  (received : link.received.Received) (attempts : Std.Usize) (k : Std.Usize) :
  Result (core.result.Result (field.Ext field.Fp 8#usize 7#usize) End)
  := do
  let i ← packed.check.packed_products attempts k
  engine.check.last_coin received i

/-- [moulin_majority_full::packed::check::opened_first]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.opened_first
  (received : link.received.Received) :
  Result (core.result.Result ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext
    field.Fp 8#usize 7#usize) × (field.Ext field.Fq 16#usize 5#usize)) End)
  := do
  let r ←
    engine.check.listed field.Fp.Insts.Moulin_majority_fullFieldExtendedExtFp87
      received 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      engine.check.listed
        field.Fp.Insts.Moulin_majority_fullFieldExtendedExtFp87 received
        1#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ←
        engine.check.listed
          field.Fq.Insts.Moulin_majority_fullFieldExtendedExtFq165 received
          2#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let e ←
          field.Ext.zero 8#usize 7#usize
            field.Fp.Insts.Moulin_majority_fullFieldScalar
        let b ←
          core.cmp.PartialEq.ne.trait_default
            (field.Ext.Insts.CoreCmpPartialEqExt 8#usize 7#usize
            field.Fp.Insts.CoreCmpPartialEqFp) val1 e
        let r3 ← check Test.CoinRange b
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (val, val1, val2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext field.Fp 8#usize
            7#usize) × (field.Ext field.Fq 16#usize 5#usize))
            (core.convert.FromSame End) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext field.Fp 8#usize
          7#usize) × (field.Ext field.Fq 16#usize 5#usize))
          (core.convert.FromSame End) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext field.Fp 8#usize
        7#usize) × (field.Ext field.Fq 16#usize 5#usize))
        (core.convert.FromSame End) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext field.Fp 8#usize
      7#usize) × (field.Ext field.Fq 16#usize 5#usize)) (core.convert.FromSame
      End) residual

/-- [moulin_majority_full::packed::check::first_coins]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.first_coins : Result (alloc.vec.Vec wire.Field) := do
  let v ← wire.Vector.values 8#usize
  let v1 ← wire.Vector.values 8#usize
  let v2 ← wire.Vector.values_q 16#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ v, v1, v2 ] : Array
      wire.Vector 3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let f ← wire.Field.of wire.Route.Listed ret
  let f1 ← wire.Field.impl.from f quorum.Side.Dealers
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [moulin_majority_full::packed::check::check_packed]:
    Source: 'moulin/majority-full/src/packed/check.rs' -/
def _root_.moulin_majority_full.packed.check.check_packed
  {T0 : Type} (prepRunningInst : prep.Running T0) (role : T0)
  (packed1 : packed.program.Packed) :
  Result ((core.result.Result Unit End) × T0 × packed.program.Packed)
  := do
  let a ← prepRunningInst.quorum role
  let quorum1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
  let products ← packed.check.packed_products packed1.layout.attempts q1.k
  let a1 ← engine.check.pieces products
  let k1 ← Array.index_usize a1 0#usize
  let k2 ← Array.index_usize a1 1#usize
  let ((own, pair, rq), packed2) ←
    packed.check.taken packed1 (Array.make 2#usize [ k1, k2 ])
  let v ← packed.check.first_coins
  let o ← prepRunningInst.link role
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) own
  let s := alloc.vec.Vec.deref v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) rq
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← packed.check.listed_coins o s s1 0#usize
  let (r, role1) ← prepRunningInst.carry role v v3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← packed.check.opened_first val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r0, sigma, r_q) := val1
      let factors ← packed.weights.slot_factors sigma q.k
      let o1 ← prepRunningInst.link role1
      let v4 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) own
      let s2 := alloc.vec.Vec.deref v4
      let ((lists, data), packed3) ←
        packed.check.first_step o1 packed2 s2
          (Array.make 2#usize [ r0, sigma ]) q.k k1 k2
      let i ← 2#usize * k1
      let i1 ← i - 2#usize
      let v5 ← packed.check.summed i1
      let (r2, role2) ← prepRunningInst.carry role1 v5 data
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v6 ← packed.check.coin
        let o2 ← prepRunningInst.link role2
        let v7 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) own
        let s3 := alloc.vec.Vec.deref v7
        let v8 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) rq
        let s4 := alloc.vec.Vec.deref v8
        let v9 ← packed.check.listed_coins o2 s3 s4 1#usize
        let (r3, role3) ← prepRunningInst.carry role2 v6 v9
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let r4 ←
            engine.check.listed
              field.Fp.Insts.Moulin_majority_fullFieldExtendedExtFp87 val3
              0#usize
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let o3 ← prepRunningInst.link role3
            let v10 ←
              secret.Secret.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fp.Insts.ZeroizeDefaultIsZeroes) own
            let s5 := alloc.vec.Vec.deref v10
            let v11 ←
              secret.Secret.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fp.Insts.ZeroizeDefaultIsZeroes) pair
            let s6 := alloc.vec.Vec.deref v11
            let v12 ←
              link.received.Received.values
                field.Fp.Insts.Moulin_majority_fullFieldScalar val2 0#usize
            let s7 := alloc.vec.Vec.deref v12
            let (folded, data1) ←
              packed.check.second_step o3 lists s5 s6 s7 val4 k1
            let i2 ← 2#usize * k2
            let v13 ← packed.check.summed i2
            let (r5, role4) ← prepRunningInst.carry role3 v13 data1
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let v14 ← packed.check.coin
              let o4 ← prepRunningInst.link role4
              let v15 ←
                secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                  field.Fp.Insts.ZeroizeDefaultIsZeroes) own
              let s8 := alloc.vec.Vec.deref v15
              let v16 ←
                secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                  field.Fq.Insts.ZeroizeDefaultIsZeroes) rq
              let s9 := alloc.vec.Vec.deref v16
              let v17 ← packed.check.listed_coins o4 s8 s9 2#usize
              let (r6, role5) ← prepRunningInst.carry role4 v14 v17
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let r7 ←
                  packed.check.second_fold val6 packed3.layout.attempts q.k
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  let v18 ←
                    secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                      field.Fp.Insts.ZeroizeDefaultIsZeroes) own
                  let s10 := alloc.vec.Vec.deref v18
                  let v19 ←
                    link.received.Received.values
                      field.Fp.Insts.Moulin_majority_fullFieldScalar val5
                      0#usize
                  let s11 := alloc.vec.Vec.deref v19
                  let data2 ←
                    packed.check.last_step folded packed3 s10 s11 (r0, r_q,
                      val7) (Array.make 2#usize [ k1, k2 ])
                  let v20 ← packed.check.gate
                  let (r8, role6) ← prepRunningInst.carry role5 v20 data2
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val8 =>
                    let s12 := alloc.vec.Vec.deref factors
                    let r9 ← packed.check.gated val8 q.k s12
                    ok (r9, role6, packed3)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r9 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame End) residual
                    ok (r9, role6, packed3)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame End) residual
                  ok (r8, role5, packed3)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame End) residual
                ok (r7, role5, packed3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame End) residual
              ok (r6, role4, packed3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame End) residual
            ok (r5, role3, packed3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame End) residual
          ok (r4, role3, packed3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame End) residual
        ok (r3, role2, packed3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame End) residual
      ok (r2, role1, packed2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, role1, packed2)

end moulin_majority_full
