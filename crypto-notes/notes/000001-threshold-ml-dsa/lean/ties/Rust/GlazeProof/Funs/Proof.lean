-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProof.Types
import Rust.GlazeProof.Ext
import Rust.GlazeProof.Funs.CoreSrcSliceCmp
import Rust.GlazeProof.Funs.Field
import Rust.GlazeProof.Funs.Hash
import Rust.GlazeProof.Funs.Lppc
import Rust.GlazeProof.Funs.Pack
import Rust.GlazeProof.Funs.Params
import Rust.GlazeProof.Funs.Pcs
import Rust.GlazeProof.Funs.Poly
import Rust.GlazeProof.Funs.Relation
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

variable [X : Ext]

/-- [glaze_proof::proof::{glaze_proof::proof::Setup}::new]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.Setup.new (p : params.Params) : Result proof.Setup := do
  let layout ← relation.Layout.new p.s p.kappa_digits
  let frame ← lppc.Frame.new p.s p.lp
  let v ← params.degrees p
  let s := alloc.vec.Vec.deref v
  let shape ← pcs.Shape.new s p.mu p.beta p.lp p.queries p.eta p.log_n
  ok { p, layout, frame, shape }

/-- [glaze_proof::proof::{glaze_proof::proof::Setup}::hashers]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.Setup.hashers
  (self : proof.Setup) (block_context : Slice Std.U8) :
  Result pcs.Hashers
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 112#u8, 114#u8, 111#u8,
        111#u8, 102#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8
        ]))
  let h ← hash.Hasher.with_context s block_context self.p.hash_bytes
  let s1 ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 112#u8, 114#u8, 111#u8,
        111#u8, 102#u8, 47#u8, 110#u8, 111#u8, 100#u8, 101#u8
        ]))
  let h1 ← hash.Hasher.new s1 self.p.hash_bytes
  ok { leaf := h, node := h1, salt := self.p.salt_bytes }

/-- [glaze_proof::proof::block_digest]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.block_digest
  (su : proof.Setup) (context : Slice Std.U8) (root : Array Std.U8 64#usize)
  (test : Slice field.Fp) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 28#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 112#u8, 114#u8, 111#u8,
        111#u8, 102#u8, 47#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8, 45#u8,
        99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8, 109#u8, 101#u8, 110#u8,
        116#u8
        ]))
  let h ← hash.Hasher.new s su.p.hash_bytes
  let x ← hash.Hasher.start h
  let x1 ← mldsa.keccak.Xof.absorb_string x context
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) root
      { «end» := su.p.hash_bytes }
  let x2 ← mldsa.keccak.Xof.absorb x1 s1
  let x3 ← hash.absorb_elements x2 test
  hash.Hasher.end h x3

/-- [glaze_proof::proof::block_gamma]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.block_gamma
  (su : proof.Setup) (context : Slice Std.U8) (root : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 112#u8, 114#u8, 111#u8,
        111#u8, 102#u8, 47#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8
        ]))
  let t ← hash.Transcript.new s
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 111#u8, 110#u8, 116#u8, 101#u8, 120#u8, 116#u8
        ]))
  let t1 ← hash.Transcript.absorb t s1 context
  let s2 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 114#u8, 111#u8, 111#u8, 116#u8 ]))
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) root
      { «end» := su.p.hash_bytes }
  let t2 ← hash.Transcript.absorb t1 s2 s3
  let s4 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        100#u8, 101#u8, 103#u8, 114#u8, 101#u8, 101#u8, 32#u8, 116#u8, 101#u8,
        115#u8, 116#u8
        ]))
  let s5 ← hash.Transcript.stream t2 s4
  let (v, _) ← pcs.test_challenge su.shape s5
  ok v

/-- [glaze_proof::proof::leaf_digest]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.leaf_digest
  (p : params.Params) (block_context : Slice Std.U8) (attempt : Std.U64)
  (values : Slice field.Fp) (salt : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 24#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 112#u8, 114#u8, 111#u8,
        111#u8, 102#u8, 47#u8, 97#u8, 116#u8, 116#u8, 101#u8, 109#u8, 112#u8,
        116#u8, 45#u8, 108#u8, 101#u8, 97#u8, 102#u8
        ]))
  let h ← hash.Hasher.new s p.hash_bytes
  let x ← hash.Hasher.start h
  let x1 ← mldsa.keccak.Xof.absorb_string x block_context
  let x2 ← mldsa.keccak.Xof.absorb_number x1 attempt
  let i := Slice.len values
  let i1 ← lift (UScalar.cast .U64 i)
  let x3 ← mldsa.keccak.Xof.absorb_number x2 i1
  let x4 ← hash.absorb_elements x3 values
  let x5 ← mldsa.keccak.Xof.absorb_string x4 salt
  hash.Hasher.end h x5

/-- [glaze_proof::proof::ternary]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.ternary_loop.body
  (c : Array Std.I8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let i1 ← Array.index_usize c i
    let b : Bool ←
      if (-1)#i8 <= i1
      then do
           let i2 ← Array.index_usize c i
           ok (i2 <= 1#i8)
      else ok false
    ok (cont (iter1, ok1 && b))

/-- [glaze_proof::proof::ternary]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.ternary_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I8 256#usize)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => proof.ternary_loop.body c iter1 ok2)
    (iter, ok1)

/-- [glaze_proof::proof::ternary]:
    Source: 'glaze/proof/src/proof.rs' -/
@[reducible]
def _root_.glaze_proof.proof.ternary (c : Array Std.I8 256#usize) : Result Bool := do
  proof.ternary_loop { start := 0#usize, «end» := 256#usize } c true

/-- [glaze_proof::proof::well_formed]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.well_formed (st : relation.Statement) : Result Bool := do
  let i := Slice.len st.opened
  let i1 ← relation.LEAF
  if i = i1
  then
    let i2 := Slice.len st.rotation
    let i3 ← relation.NA * relation.NA
    if i2 = i3
    then
      let i4 ← Array.index_usize st.shifts 0#usize
      if i4 < 32#u8
      then
        let i5 ← Array.index_usize st.shifts 1#usize
        if i5 < 32#u8
        then
          let b ← proof.ternary st.challenge
          if b
          then
            let i6 ← 1#u64 <<< 16#i32
            if st.b_scaled < i6
            then let i7 ← 1#u64 <<< 20#i32
                 ok (st.multiplier < i7)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [glaze_proof::proof::challenge_bytes]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.challenge_bytes_loop.body
  (c : Array Std.I8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize)) (Array Std.U8 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize c i
    let i2 ← lift (IScalar.hcast .U8 i1)
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [glaze_proof::proof::challenge_bytes]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.challenge_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I8 256#usize)
  (out : Array Std.U8 256#usize) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, out1) => proof.challenge_bytes_loop.body c iter1 out1)
    (iter, out)

/-- [glaze_proof::proof::challenge_bytes]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.challenge_bytes
  (c : Array Std.I8 256#usize) : Result (Array Std.U8 256#usize) := do
  let out := Array.repeat 256#usize 0#u8
  proof.challenge_bytes_loop { start := 0#usize, «end» := 256#usize } c out

/-- [glaze_proof::proof::rotation_bytes]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.rotation_bytes_loop.body
  (rotation : Slice Std.I16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize rotation i
    let i2 ← lift (IScalar.hcast .U16 i1)
    let a ← lift (core.num.U16.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_proof::proof::rotation_bytes]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.rotation_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (rotation : Slice Std.I16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => proof.rotation_bytes_loop.body rotation iter1 out1)
    (iter, out)

/-- [glaze_proof::proof::rotation_bytes]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.rotation_bytes
  (rotation : Slice Std.I16) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len rotation
  let i1 ← 2#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len rotation
  proof.rotation_bytes_loop { start := 0#usize, «end» := i2 } rotation out

/-- [glaze_proof::proof::put_ends]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.put_ends_loop.body
  (ends : Array Std.U32 63#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize ends i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_proof::proof::put_ends]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.put_ends_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (ends : Array Std.U32 63#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => proof.put_ends_loop.body ends iter1 out1)
    (iter, out)

/-- [glaze_proof::proof::put_ends]:
    Source: 'glaze/proof/src/proof.rs' -/
@[reducible]
def _root_.glaze_proof.proof.put_ends
  (out : alloc.vec.Vec Std.U8) (ends : Array Std.U32 63#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  proof.put_ends_loop { start := 0#usize, «end» := 63#usize } out ends

/-- [glaze_proof::proof::absorb_statement]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.absorb_statement
  (t : hash.Transcript) (p : params.Params) (st : relation.Statement) :
  Result hash.Transcript
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 108#u8, 97#u8, 109#u8, 98#u8, 100#u8, 97#u8 ]))
  let i ← lift (UScalar.cast .U64 p.lambda)
  let t1 ← hash.Transcript.absorb_number t s i
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 97#u8, 114#u8, 116#u8, 121#u8 ]))
  let t2 ← hash.Transcript.absorb t1 s1 st.party
  let s2 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8
        ]))
  let t3 ← hash.Transcript.absorb t2 s2 st.content
  let s3 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        97#u8, 116#u8, 116#u8, 101#u8, 109#u8, 112#u8, 116#u8
        ]))
  let t4 ← hash.Transcript.absorb_number t3 s3 st.attempt
  let s4 ←
    lift (Array.to_slice
      (Array.make 9#usize [
        99#u8, 104#u8, 97#u8, 108#u8, 108#u8, 101#u8, 110#u8, 103#u8, 101#u8
        ]))
  let a ← proof.challenge_bytes st.challenge
  let s5 ← lift (Array.to_slice a)
  let t5 ← hash.Transcript.absorb t4 s4 s5
  let s6 ←
    lift (Array.to_slice
      (Array.make 8#usize [
        114#u8, 111#u8, 116#u8, 97#u8, 116#u8, 105#u8, 111#u8, 110#u8
        ]))
  let v ← proof.rotation_bytes st.rotation
  let s7 := alloc.vec.Vec.deref v
  let t6 ← hash.Transcript.absorb t5 s6 s7
  let s8 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 115#u8, 104#u8, 105#u8, 102#u8, 116#u8, 115#u8 ]))
  let s9 ← lift (Array.to_slice st.shifts)
  let t7 ← hash.Transcript.absorb t6 s8 s9
  let i1 ← 8#usize * 63#usize
  let e := alloc.vec.Vec.with_capacity Std.U8 i1
  let e1 ← proof.put_ends e st.low
  let e2 ← proof.put_ends e1 st.high
  let s10 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 115#u8, 104#u8, 101#u8, 108#u8, 108#u8, 115#u8 ]))
  let s11 := alloc.vec.Vec.deref e2
  let t8 ← hash.Transcript.absorb t7 s10 s11
  let s12 ←
    lift (Array.to_slice
      (Array.make 14#usize [
        108#u8, 105#u8, 110#u8, 107#u8, 32#u8, 99#u8, 104#u8, 97#u8, 108#u8,
        108#u8, 101#u8, 110#u8, 103#u8, 101#u8
        ]))
  let s13 ← lift (Array.to_slice st.link_challenge)
  let t9 ← hash.Transcript.absorb_fps t8 s12 s13
  let s14 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 115#u8, 101#u8, 110#u8, 116#u8 ]))
  let s15 ← lift (Array.to_slice (Array.make 1#usize [ st.sent ]))
  let t10 ← hash.Transcript.absorb_fps t9 s14 s15
  let s16 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 108#u8, 105#u8, 110#u8, 107#u8, 115#u8 ]))
  let s17 ← lift (Array.to_slice st.links)
  let t11 ← hash.Transcript.absorb_fps t10 s16 s17
  let s18 ← lift (Array.to_slice (Array.make 1#usize [ 98#u8 ]))
  let t12 ← hash.Transcript.absorb_number t11 s18 st.b_scaled
  let s19 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        104#u8, 97#u8, 108#u8, 102#u8, 32#u8, 98#u8, 50#u8
        ]))
  let s20 ← lift (Array.to_slice (Array.make 1#usize [ st.half_b2 ]))
  let t13 ← hash.Transcript.absorb_fps t12 s19 s20
  let s21 ←
    lift (Array.to_slice
      (Array.make 10#usize [
        109#u8, 117#u8, 108#u8, 116#u8, 105#u8, 112#u8, 108#u8, 105#u8, 101#u8,
        114#u8
        ]))
  let t14 ← hash.Transcript.absorb_number t13 s21 st.multiplier
  let s22 ←
    lift (Array.to_slice
      (Array.make 13#usize [
        98#u8, 108#u8, 111#u8, 99#u8, 107#u8, 32#u8, 99#u8, 111#u8, 110#u8,
        116#u8, 101#u8, 120#u8, 116#u8
        ]))
  let t15 ← hash.Transcript.absorb t14 s22 st.block_context
  let s23 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 98#u8, 108#u8, 111#u8, 99#u8, 107#u8 ]))
  let s24 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) st.block
      { «end» := p.hash_bytes }
  let t16 ← hash.Transcript.absorb t15 s23 s24
  let s25 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 111#u8, 112#u8, 101#u8, 110#u8, 101#u8, 100#u8 ]))
  hash.Transcript.absorb_fps t16 s25 st.opened

/-- [glaze_proof::proof::opening]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.opening
  (p : params.Params) (st : relation.Statement) (root : Array Std.U8 64#usize)
  (test : Slice field.Fp) (post : Slice field.Fp) :
  Result hash.Transcript
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 112#u8, 114#u8, 111#u8,
        111#u8, 102#u8, 47#u8, 116#u8, 114#u8, 97#u8, 110#u8, 115#u8, 99#u8,
        114#u8, 105#u8, 112#u8, 116#u8
        ]))
  let t ← hash.Transcript.new s
  let t1 ← proof.absorb_statement t p st
  let s1 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 114#u8, 111#u8, 111#u8, 116#u8 ]))
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) root
      { «end» := p.hash_bytes }
  let t2 ← hash.Transcript.absorb t1 s1 s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 116#u8, 101#u8, 115#u8, 116#u8 ]))
  let t3 ← hash.Transcript.absorb_fps t2 s3 test
  let s4 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 112#u8, 111#u8, 115#u8, 116#u8 ]))
  hash.Transcript.absorb_fps t3 s4 post

/-- [glaze_proof::proof::absorb_q]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.absorb_q_loop.body
  (q : Slice (alloc.vec.Vec field.Fp)) (iter : core.ops.range.Range Std.Usize)
  (t : hash.Transcript) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Transcript)
    hash.Transcript)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some k =>
    let s ← lift (Array.to_slice (Array.make 1#usize [ 113#u8 ]))
    let v ← Slice.index_usize q k
    let s1 := alloc.vec.Vec.deref v
    let t1 ← hash.Transcript.absorb_fps t s s1
    ok (cont (iter1, t1))

/-- [glaze_proof::proof::absorb_q]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.absorb_q_loop
  (iter : core.ops.range.Range Std.Usize) (t : hash.Transcript)
  (q : Slice (alloc.vec.Vec field.Fp)) :
  Result hash.Transcript
  := do
  loop
    (fun (iter1, t1) => proof.absorb_q_loop.body q iter1 t1)
    (iter, t)

/-- [glaze_proof::proof::absorb_q]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.absorb_q
  (t : hash.Transcript) (q : Slice (alloc.vec.Vec field.Fp)) :
  Result hash.Transcript
  := do
  let i := Slice.len q
  proof.absorb_q_loop { start := 0#usize, «end» := i } t q

/-- [glaze_proof::proof::draw_points]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.draw_points_loop.body
  (lp : Std.Usize) (s : mldsa.keccak.Stream) (v : alloc.vec.Vec field.Fp) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec field.Fp))
    ((alloc.vec.Vec field.Fp) × mldsa.keccak.Stream))
  := do
  let i := alloc.vec.Vec.len v
  if i < lp
  then
    let (x, s1) ← hash.sample_fp s
    let i1 ← field.Fp.to_u64 x
    let i2 ← 1#u64 <<< 20#i32
    if i1 >= i2
    then
      let s2 := alloc.vec.Vec.deref v
      let b ← core.slice.Slice.contains field.Fp.Insts.CoreCmpPartialEqFp s2 x
      if b
      then ok (cont (s1, v))
      else let v1 ← alloc.vec.Vec.push v x
           ok (cont (s1, v1))
    else ok (cont (s1, v))
  else ok (done (v, s))

/-- [glaze_proof::proof::draw_points]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.draw_points_loop
  (s : mldsa.keccak.Stream) (lp : Std.Usize) (v : alloc.vec.Vec field.Fp) :
  Result ((alloc.vec.Vec field.Fp) × mldsa.keccak.Stream)
  := do
  loop
    (fun (s1, v1) => proof.draw_points_loop.body lp s1 v1)
    (s, v)

/-- [glaze_proof::proof::draw_points]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.draw_points
  (s : mldsa.keccak.Stream) (lp : Std.Usize) :
  Result ((alloc.vec.Vec field.Fp) × mldsa.keccak.Stream)
  := do
  let v := alloc.vec.Vec.with_capacity field.Fp lp
  proof.draw_points_loop s lp v

/-- [glaze_proof::proof::draw_positions]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.draw_positions_loop0.body
  (q : Std.Usize) (log_n : Std.U32) (s : mldsa.keccak.Stream)
  (v : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec Std.Usize))
    (mldsa.keccak.Stream × (alloc.vec.Vec Std.Usize)))
  := do
  let i := alloc.vec.Vec.len v
  if i < q
  then
    let i1 ← 1#usize <<< log_n
    let (x, s1) ← hash.sample_index s i1
    let s2 := alloc.vec.Vec.deref v
    let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s2 x
    if b
    then ok (cont (s1, v))
    else let v1 ← alloc.vec.Vec.push v x
         ok (cont (s1, v1))
  else ok (done (s, v))

/-- [glaze_proof::proof::draw_positions]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.draw_positions_loop0
  (s : mldsa.keccak.Stream) (q : Std.Usize) (log_n : Std.U32)
  (v : alloc.vec.Vec Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (s1, v1) => proof.draw_positions_loop0.body q log_n s1 v1)
    (s, v)

/-- [glaze_proof::proof::draw_positions]: loop body 1:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.draw_positions_loop1.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sorted : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sorted)
  | some x =>
    let s := alloc.vec.Vec.deref v
    let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s x
    if b
    then let sorted1 ← alloc.vec.Vec.push sorted x
         ok (cont (iter1, sorted1))
    else ok (cont (iter1, sorted))

/-- [glaze_proof::proof::draw_positions]: loop 1:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.draw_positions_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (sorted : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, sorted1) => proof.draw_positions_loop1.body v iter1 sorted1)
    (iter, sorted)

/-- [glaze_proof::proof::draw_positions]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.draw_positions
  (s : mldsa.keccak.Stream) (q : Std.Usize) (log_n : Std.U32) :
  Result ((alloc.vec.Vec Std.Usize) × mldsa.keccak.Stream)
  := do
  let v := alloc.vec.Vec.with_capacity Std.Usize q
  let (s1, v1) ← proof.draw_positions_loop0 s q log_n v
  let sorted := alloc.vec.Vec.with_capacity Std.Usize q
  let i ← 1#usize <<< log_n
  let sorted1 ←
    proof.draw_positions_loop1 { start := 0#usize, «end» := i } v1 sorted
  ok (sorted1, s1)

/-- [glaze_proof::proof::grind_ok]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.grind_ok
  (t : hash.Transcript) (nonce : Std.U64) (bits : Std.U32) : Result Bool := do
  let t1 ← hash.Transcript.Insts.CoreCloneClone.clone t
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
  let t2 ← hash.Transcript.absorb_number t1 s nonce
  let b := Array.repeat 8#usize 0#u8
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 103#u8, 114#u8, 105#u8, 110#u8, 100#u8 ]))
  let s2 ← hash.Transcript.stream t2 s1
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  if bits = 0#u32
  then ok true
  else
    let b1 := to_slice_mut_back s4
    let i ← lift (core.num.U64.from_le_bytes b1)
    let i1 ← 1#u64 <<< bits
    let i2 ← i1 - 1#u64
    let i3 ← lift (i &&& i2)
    ok (i3 = 0#u64)

/-- [glaze_proof::proof::decode]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.decode
  (su : proof.Setup) (bytes : Slice Std.U8) :
  Result (Option proof.Message)
  := do
  let r ← pack.Reader.new bytes
  let (root, r1) ← pack.Reader.digest r su.p.hash_bytes
  let i ← pcs.Shape.test_len su.shape
  let (test, r2) ← pack.Reader.fps r1 i
  let v ← relation.Layout.post_places su.layout
  let i1 := alloc.vec.Vec.len v
  let (post, r3) ← pack.Reader.fps r2 i1
  let i2 ← su.frame.d1 + 1#usize
  let (q1, r4) ← pack.Reader.rows r3 su.p.rho i2
  let (q2, r5) ← pack.Reader.rows r4 su.p.rho su.frame.dgl
  let i3 ← su.p.lp * su.shape.nu
  let (v1, r6) ← pack.Reader.fps r5 i3
  let i4 ← su.p.lp * su.shape.beta
  let i5 ← i4 * su.p.queries
  let (vbar, r7) ← pack.Reader.fps r6 i5
  let (nonce, r8) ← pack.Reader.bits r7 64#u32
  let i6 ← pcs.Shape.column_len su.shape
  let i7 ← su.p.queries * i6
  let (cols, r9) ← pack.Reader.fps r8 i7
  let i8 ← su.p.queries * su.p.salt_bytes
  let (salts, r10) ← pack.Reader.bytes r9 i8
  let (i9, r11) ← pack.Reader.bits r10 16#u32
  let n ← lift (UScalar.cast .Usize i9)
  let i10 ← lift (UScalar.cast .Usize su.p.log_n)
  let i11 ← su.p.queries * i10
  if n > i11
  then ok none
  else
    let (nodes, r12) ← pack.Reader.digests r11 n su.p.hash_bytes
    let (b, _) ← pack.Reader.end r12
    if b
    then
      ok (some
        { root, test, post, q1, q2, v := v1, vbar, nonce, cols, salts, nodes })
    else ok none

/-- [glaze_proof::proof::place]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.place_loop.body
  (places : Slice (Std.Usize × Std.Usize)) (values : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (d : Slice (alloc.vec.Vec field.Fp))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    field.Fp))) (Slice (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let «at» ← Slice.index_usize places i
    let f ← Slice.index_usize values i
    let (i1, i2) := «at»
    let (v, index_mut_back) ← Slice.index_mut_usize d i1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v i2
    let v1 := index_mut_back1 f
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [glaze_proof::proof::place]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.place_loop
  (iter : core.ops.range.Range Std.Usize) (d : Slice (alloc.vec.Vec field.Fp))
  (places : Slice (Std.Usize × Std.Usize)) (values : Slice field.Fp) :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, d1) => proof.place_loop.body places values iter1 d1)
    (iter, d)

/-- [glaze_proof::proof::place]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.place
  (d : Slice (alloc.vec.Vec field.Fp)) (places : Slice (Std.Usize × Std.Usize))
  (values : Slice field.Fp) :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len places
  proof.place_loop { start := 0#usize, «end» := i } d places values

/-- [glaze_proof::proof::offsets]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.offsets
  (su : proof.Setup) (opened : Slice field.Fp) (post : Slice field.Fp) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  let v ←
    alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO su.p.s
  let d ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v su.layout.rows
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut d)
  let v1 ← relation.Layout.leaf_places su.layout
  let s1 := alloc.vec.Vec.deref v1
  let s2 ← proof.place s s1 opened
  let d1 := deref_mut_back s2
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut d1)
  let v2 ← relation.Layout.post_places su.layout
  let s4 := alloc.vec.Vec.deref v2
  let s5 ← proof.place s3 s4 post
  ok (deref_mut_back1 s5)

/-- [glaze_proof::proof::at_point]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.at_point_loop.body
  (i : Std.Usize) (offs : Slice (alloc.vec.Vec field.Fp))
  (vals : Slice field.Fp) (wts : alloc.vec.Vec field.Fp)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some r =>
    let f ← Slice.index_usize vals r
    let v ← Slice.index_usize offs r
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref wts
    let f1 ← poly.dot s s1 i
    let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let rows1 ← alloc.vec.Vec.push rows f2
    ok (cont (iter1, rows1))

/-- [glaze_proof::proof::at_point]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.at_point_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (offs : Slice (alloc.vec.Vec field.Fp)) (vals : Slice field.Fp)
  (wts : alloc.vec.Vec field.Fp) (rows : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, rows1) => proof.at_point_loop.body i offs vals wts iter1
      rows1)
    (iter, rows)

/-- [glaze_proof::proof::at_point]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.at_point
  (su : proof.Setup) (offs : Slice (alloc.vec.Vec field.Fp)) (e : field.Fp)
  (vals : Slice field.Fp) :
  Result lppc.AtPoint
  := do
  let wts ← poly.Interp.weights su.frame.rows e
  let rows := alloc.vec.Vec.with_capacity field.Fp su.layout.rows
  let rows1 ←
    proof.at_point_loop { start := 0#usize, «end» := su.layout.rows } 
      su.p.s offs vals wts rows
  let i ← su.layout.rows + su.p.rho
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.Fp) vals { start := su.layout.rows, «end» := i }
  let v ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s
  let i1 ← su.layout.rows + su.p.rho
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) vals
      { start := i1 }
  let v1 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s1
  ok { e, rows := rows1, m1 := v, m2 := v1 }

/-- [glaze_proof::proof::at_points]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.at_points_loop.body
  (p : params.Params) (l : relation.Layout) (f : lppc.Frame) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (i8 : Std.U32) (i9 : poly.Interp)
  (offs : Slice (alloc.vec.Vec field.Fp)) (points : Slice field.Fp)
  («at» : Slice field.Fp) (npolys : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec lppc.AtPoint) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lppc.AtPoint)) (alloc.vec.Vec lppc.AtPoint))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i10 =>
    let f1 ← Slice.index_usize points i10
    let i11 ← i10 * npolys
    let i12 ← i10 + 1#usize
    let i13 ← i12 * npolys
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) «at» { start := i11, «end» := i13 }
    let ap ←
      proof.at_point
        {
          p,
          layout := l,
          frame := f,
          shape :=
            {
              lp := i,
              mu := i1,
              beta := i2,
              degs := v,
              cols := v1,
              first := v2,
              nu := i3,
              nc := i4,
              nr := i5,
              queries := i6,
              eta := i7,
              log_n := i8,
              lvcs := i9
            }
        } offs f1 s
    let out1 ← alloc.vec.Vec.push out ap
    ok (cont (iter1, out1))

/-- [glaze_proof::proof::at_points]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.at_points_loop
  (iter : core.ops.range.Range Std.Usize) (p : params.Params)
  (l : relation.Layout) (f : lppc.Frame) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : poly.Interp) (offs : Slice (alloc.vec.Vec field.Fp))
  (points : Slice field.Fp) («at» : Slice field.Fp) (npolys : Std.Usize)
  (out : alloc.vec.Vec lppc.AtPoint) :
  Result (alloc.vec.Vec lppc.AtPoint)
  := do
  loop
    (fun (iter1, out1) => proof.at_points_loop.body p l f i i1 i2 v v1 v2 i3 i4
      i5 i6 i7 i8 i9 offs points «at» npolys iter1 out1)
    (iter, out)

/-- [glaze_proof::proof::at_points]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.at_points
  (su : proof.Setup) (offs : Slice (alloc.vec.Vec field.Fp))
  (points : Slice field.Fp) («at» : Slice field.Fp) :
  Result (alloc.vec.Vec lppc.AtPoint)
  := do
  let npolys := alloc.vec.Vec.len su.shape.degs
  let i := Slice.len points
  let out := alloc.vec.Vec.with_capacity lppc.AtPoint i
  let i1 := Slice.len points
  proof.at_points_loop { start := 0#usize, «end» := i1 } su.p su.layout
    su.frame su.shape.lp su.shape.mu su.shape.beta su.shape.degs su.shape.cols
    su.shape.first su.shape.nu su.shape.nc su.shape.nr su.shape.queries
    su.shape.eta su.shape.log_n su.shape.lvcs offs points «at» npolys out

/-- [glaze_proof::proof::last_checks]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.last_checks
  (su : proof.Setup) (st : relation.Statement) (sys : lppc.System)
  (m : proof.Message) (gamma_test : Slice (alloc.vec.Vec field.Fp))
  (gamma : Slice (alloc.vec.Vec field.Fp)) (points : Slice field.Fp)
  (positions : Slice Std.Usize) :
  Result (core.result.Result Unit proof.Refusal)
  := do
  let i := alloc.vec.Vec.len m.nodes
  let i1 ← hash.nodes_needed positions su.p.log_n
  if i != i1
  then ok (core.result.Result.Err proof.Refusal.Opening)
  else
    let s := alloc.vec.Vec.deref m.test
    let s1 := alloc.vec.Vec.deref m.v
    let s2 := alloc.vec.Vec.deref m.vbar
    let s3 := alloc.vec.Vec.deref m.cols
    let s4 := alloc.vec.Vec.deref m.salts
    let s5 := alloc.vec.Vec.deref m.nodes
    let h ← proof.Setup.hashers su st.block_context
    let o ←
      pcs.check su.shape
        {
          root := m.root,
          test := s,
          v := s1,
          vbar := s2,
          cols := s3,
          salts := s4,
          nodes := s5
        } gamma_test points positions h
    let r ← core.option.Option.ok_or o proof.Refusal.Opening
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s6 := alloc.vec.Vec.deref m.post
      let v ← proof.offsets su st.opened s6
      let s7 := alloc.vec.Vec.deref v
      let s8 := alloc.vec.Vec.deref val
      let «at» ← proof.at_points su s7 points s8
      let s9 := alloc.vec.Vec.deref m.q1
      let s10 := alloc.vec.Vec.deref m.q2
      let s11 := alloc.vec.Vec.deref «at»
      let b ← lppc.check sys su.frame gamma s9 s10 s11
      if b
      then ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err proof.Refusal.Relation)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame proof.Refusal) residual

/-- [glaze_proof::proof::verify_at]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.verify_at
  (p : params.Params) (st : relation.Statement) (proof1 : Slice Std.U8) :
  Result (core.result.Result Unit proof.Refusal)
  := do
  let b ← proof.well_formed st
  if b
  then
    let su ← proof.Setup.new p
    let o ← proof.decode su proof1
    let r ← core.option.Option.ok_or o proof.Refusal.Malformed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val.test
      let digest ← proof.block_digest su st.block_context val.root s
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) digest
          { «end» := p.hash_bytes }
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) st.block
          { «end» := p.hash_bytes }
      let b1 ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s1 s2
      if b1
      then ok (core.result.Result.Err proof.Refusal.Block)
      else
        let gamma_test ← proof.block_gamma su st.block_context val.root
        let sys ← relation.system su.layout st
        let s3 := alloc.vec.Vec.deref val.test
        let s4 := alloc.vec.Vec.deref val.post
        let t ← proof.opening p st val.root s3 s4
        let s5 ←
          lift (Array.to_slice
            (Array.make 11#usize [
              99#u8, 111#u8, 109#u8, 98#u8, 105#u8, 110#u8, 97#u8, 116#u8,
              105#u8, 111#u8, 110#u8
              ]))
        let s6 ← hash.Transcript.stream t s5
        let i ← lppc.System.challenges sys
        let (gamma, _) ← hash.sample_rows s6 p.rho i
        let s7 := alloc.vec.Vec.deref val.q1
        let t1 ← proof.absorb_q t s7
        let s8 := alloc.vec.Vec.deref val.q2
        let t2 ← proof.absorb_q t1 s8
        let s9 ←
          lift (Array.to_slice
            (Array.make 6#usize [
              112#u8, 111#u8, 105#u8, 110#u8, 116#u8, 115#u8
              ]))
        let s10 ← hash.Transcript.stream t2 s9
        let (points, _) ← proof.draw_points s10 p.lp
        let s11 ←
          lift (Array.to_slice
            (Array.make 11#usize [
              101#u8, 118#u8, 97#u8, 108#u8, 117#u8, 97#u8, 116#u8, 105#u8,
              111#u8, 110#u8, 115#u8
              ]))
        let s12 := alloc.vec.Vec.deref val.v
        let t3 ← hash.Transcript.absorb_fps t2 s11 s12
        let s13 ←
          lift (Array.to_slice
            (Array.make 18#usize [
              109#u8, 97#u8, 115#u8, 107#u8, 101#u8, 100#u8, 32#u8, 101#u8,
              118#u8, 97#u8, 108#u8, 117#u8, 97#u8, 116#u8, 105#u8, 111#u8,
              110#u8, 115#u8
              ]))
        let s14 := alloc.vec.Vec.deref val.vbar
        let t4 ← hash.Transcript.absorb_fps t3 s13 s14
        let b2 ← proof.grind_ok t4 val.nonce p.grind
        if b2
        then
          let s15 ←
            lift (Array.to_slice
              (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
          let t5 ← hash.Transcript.absorb_number t4 s15 val.nonce
          let s16 ←
            lift (Array.to_slice
              (Array.make 9#usize [
                112#u8, 111#u8, 115#u8, 105#u8, 116#u8, 105#u8, 111#u8, 110#u8,
                115#u8
                ]))
          let s17 ← hash.Transcript.stream t5 s16
          let (positions, _) ← proof.draw_positions s17 p.queries p.log_n
          let s18 := alloc.vec.Vec.deref gamma_test
          let s19 := alloc.vec.Vec.deref gamma
          let s20 := alloc.vec.Vec.deref points
          let s21 := alloc.vec.Vec.deref positions
          proof.last_checks su st sys val s18 s19 s20 s21
        else ok (core.result.Result.Err proof.Refusal.Grind)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame proof.Refusal) residual
  else ok (core.result.Result.Err proof.Refusal.Malformed)

/-- [glaze_proof::proof::verify]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.verify
  (p : params.Params) (st : relation.Statement) (proof1 : Slice Std.U8) :
  Result (core.result.Result Unit proof.Refusal)
  := do
  let b ← params.Params.known p
  if b
  then proof.verify_at p st proof1
  else ok (core.result.Result.Err proof.Refusal.Malformed)

end glaze_proof
