-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLeversSession.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLeversSession.Funs.Session
import Rust.GlazeLeversSession.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::check::STEP]
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.check.STEP : Std.U8 := 12#u8

/-- [glaze_lasting_levers::check::BYTES]
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.check.BYTES : Result Std.Usize := do
  let i ← glaze_lasting.zq.bytes session.LANES
  let i1 ← i + 64#usize
  i1 + glaze_lasting.pairs.TAG

/-- [glaze_lasting_levers::check::context]: loop body 1:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.context_loop0_loop0.body
  (n : Std.Usize) (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bytes, fits))
  | some j =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) terms j
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) terms j
    let i2 ← lift (UScalar.cast .U16 i1)
    let a ← lift (core.num.U16.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    let (_, f) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) terms j
    let i3 ← moulin_core.field.Fp.value f
    let a1 ← lift (core.num.U64.to_le_bytes i3)
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
        { «end» := 6#usize }
    let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s1
    ok (cont (iter1, bytes2, fits && (i < n)))

/-- [glaze_lasting_levers::check::context]: loop 1:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.context_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) (fits : Bool)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, bytes1, fits1) => check.context_loop0_loop0.body n terms iter1
      bytes1 fits1)
    (iter, bytes, fits)

/-- [glaze_lasting_levers::check::context]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.context_loop0.body
  (claims1 : Slice glaze_lasting.check.Claim) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bytes, fits))
  | some i =>
    let c ← Slice.index_usize claims1 i
    let i1 := alloc.vec.Vec.len c.terms
    let i2 ← 1#usize <<< 16#i32
    let i3 := alloc.vec.Vec.len c.terms
    let i4 ← lift (UScalar.cast .U16 i3)
    let a ← lift (core.num.U16.to_le_bytes i4)
    let s ← lift (Array.to_slice a)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    let i5 := alloc.vec.Vec.len c.terms
    let (bytes2, fits1) ←
      check.context_loop0_loop0 { start := 0#usize, «end» := i5 } n bytes1
        (fits && (i1 < i2)) c.terms
    let c1 ← Slice.index_usize claims1 i
    let i6 ← moulin_core.field.Fp.value c1.value
    let a1 ← lift (core.num.U64.to_le_bytes i6)
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
        { «end» := 6#usize }
    let bytes3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes2 s1
    ok (cont (iter1, bytes3, fits1))

/-- [glaze_lasting_levers::check::context]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.context_loop0
  (iter : core.ops.range.Range Std.Usize)
  (claims1 : Slice glaze_lasting.check.Claim) (n : Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) (fits : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, bytes1, fits1) => check.context_loop0.body claims1 n iter1
      bytes1 fits1)
    (iter, bytes, fits)

/-- [glaze_lasting_levers::check::context]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.context
  (vw : Array Std.U8 64#usize) (group : Std.Usize)
  (claims1 : Slice glaze_lasting.check.Claim) (n : Std.Usize) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let i := Slice.len claims1
  let i1 ← 1#usize <<< 16#i32
  let i2 := Slice.len claims1
  let (bytes, fits) ←
    check.context_loop0 { start := 0#usize, «end» := i2 } claims1 n
      (alloc.vec.Vec.new Std.U8) (i < i1)
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 99#u8, 104#u8, 101#u8, 99#u8,
        107#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice vw)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let i3 ← lift (UScalar.cast .U8 group)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i3 ]))
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let s3 := alloc.vec.Vec.deref bytes
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s3
  if fits
  then let a ← mldsa.keccak.Xof.digest64 x3
       ok (some a)
  else ok none

/-- [glaze_lasting_levers::check::lanes]: loop body 2:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.lanes_loop0_loop0_loop0.body
  (l : Std.Usize) (x : moulin_core.field.Fp)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) weights l
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) terms j
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let (_, f1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) terms j
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul x f1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f2
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec moulin_core.field.Fp)) weights l
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) terms j
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i1
    let v2 := index_mut_back1 f3
    let weights1 := index_mut_back v2
    ok (cont (iter1, weights1))

/-- [glaze_lasting_levers::check::lanes]: loop 2:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.lanes_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (l : Std.Usize) (x : moulin_core.field.Fp)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, weights1) => check.lanes_loop0_loop0_loop0.body l x terms
      iter1 weights1)
    (iter, weights)

/-- [glaze_lasting_levers::check::lanes]: loop body 1:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.lanes_loop0_loop0.body
  (claims1 : Slice glaze_lasting.check.Claim) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec
    moulin_core.field.Fp)) (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, weights, values))
  | some i =>
    let (x, s1) ← glaze_lasting.pairs.draw_p s
    let c ← Slice.index_usize claims1 i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values l
    let c1 ← Slice.index_usize claims1 i
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul x c1.value
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values l
    let i1 := alloc.vec.Vec.len c.terms
    let values1 := index_mut_back f2
    let weights1 ←
      check.lanes_loop0_loop0_loop0 { start := 0#usize, «end» := i1 } weights l
        x c.terms
    ok (cont (iter1, s1, weights1, values1))

/-- [glaze_lasting_levers::check::lanes]: loop 1:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.lanes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (claims1 : Slice glaze_lasting.check.Claim) (s : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (values : alloc.vec.Vec moulin_core.field.Fp) (l : Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1, weights1, values1) => check.lanes_loop0_loop0.body claims1
      l iter1 s1 weights1 values1)
    (iter, s, weights, values)

/-- [glaze_lasting_levers::check::lanes]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.lanes_loop0.body
  (claims1 : Slice glaze_lasting.check.Claim)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec
    moulin_core.field.Fp)) (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, weights, values))
  | some l =>
    let i := Slice.len claims1
    let (s1, weights1, values1) ←
      check.lanes_loop0_loop0 { start := 0#usize, «end» := i } claims1 s
        weights values l
    ok (cont (iter1, s1, weights1, values1))

/-- [glaze_lasting_levers::check::lanes]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.lanes_loop0
  (iter : core.ops.range.Range Std.Usize)
  (claims1 : Slice glaze_lasting.check.Claim) (s : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1, weights1, values1) => check.lanes_loop0.body claims1 iter1
      s1 weights1 values1)
    (iter, s, weights, values)

/-- [glaze_lasting_levers::check::lanes]: loop body 3:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.lanes_loop1.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (beta : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done beta)
  | some _ =>
    let (z, s1) ← glaze_lasting.zq.Zq.draw s
    let beta1 ← alloc.vec.Vec.push beta z
    ok (cont (iter1, s1, beta1))

/-- [glaze_lasting_levers::check::lanes]: loop 3:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.lanes_loop1
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (beta : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, s1, beta1) => check.lanes_loop1.body iter1 s1 beta1)
    (iter, s, beta)

/-- [glaze_lasting_levers::check::lanes]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.lanes
  (context : Array Std.U8 64#usize) (claims1 : Slice glaze_lasting.check.Claim)
  (n : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 108#u8, 97#u8, 110#u8, 101#u8,
        115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice context)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← mldsa.keccak.Xof.finish x1
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO n
  let weights ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      moulin_core.field.Fp.Insts.CoreCloneClone) v session.LANES
  let values ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO session.LANES
  let (s3, weights1, values1) ←
    check.lanes_loop0 { start := 0#usize, «end» := session.LANES } claims1 s2
      weights values
  let beta := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq session.LANES
  let beta1 ←
    check.lanes_loop1 { start := 0#usize, «end» := session.LANES } s3 beta
  ok (weights1, values1, beta1)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::check::Call}::sums]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.Call.sums_loop.body
  (self : check.Call) (fresh : Slice glaze_lasting.zq.Zq)
  (weight : glaze_lasting.zq.Zq) (lasting : Slice glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let s := alloc.vec.Vec.deref self.beta
    let z ← check.joined s fresh l
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) self.lasting l
    let s1 := alloc.vec.Vec.deref v
    let z1 ← glaze_lasting.zq.dot s1 lasting
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul weight z1
    let z3 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z z2
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v1 l
    let v2 := index_mut_back z3
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::check::Call}::sums]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.Call.sums_loop
  (iter : core.ops.range.Range Std.Usize) (self : check.Call)
  (fresh : Slice glaze_lasting.zq.Zq) (weight : glaze_lasting.zq.Zq)
  (lasting : Slice glaze_lasting.zq.Zq)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, out1) => check.Call.sums_loop.body self fresh weight lasting
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::check::Call}::sums]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.Call.sums
  (self : check.Call) (fresh : Slice glaze_lasting.zq.Zq)
  (weight : glaze_lasting.zq.Zq) (lasting : Slice glaze_lasting.zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let v ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO session.LANES
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  check.Call.sums_loop { start := 0#usize, «end» := session.LANES } self fresh
    weight lasting out

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::check::Call}::due]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.Call.due_loop.body
  (sent : Slice glaze_lasting.zq.Zq) (digit : glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v l
    let z1 ← Slice.index_usize sent l
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul digit z1
    let z3 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubAssignZq.sub_assign z z2
    let v1 := index_mut_back z3
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::check::Call}::due]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.Call.due_loop
  (iter : core.ops.range.Range Std.Usize) (sent : Slice glaze_lasting.zq.Zq)
  (digit : glaze_lasting.zq.Zq)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, out1) => check.Call.due_loop.body sent digit iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::check::Call}::due]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.Call.due
  (self : check.Call) (k : Std.Usize) (weight : glaze_lasting.zq.Zq)
  (on : glaze_lasting_samples.samples.On) (sent : Slice glaze_lasting.zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.keys
  let i ← 2#usize * session.LANES
  let i1 ← i * k
  let i2 ← 2#usize * session.LANES
  let i3 ← k + 1#usize
  let i4 ← i2 * i3
  let keys ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      glaze_lasting.zq.Zq) v { start := i1, «end» := i4 }
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) on.digits
  let s := alloc.vec.Vec.deref v1
  let digit ← glaze_lasting_samples.samples.digit_q s
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) on.joined
  let s1 := alloc.vec.Vec.deref v2
  let out ← check.Call.sums self keys weight s1
  check.Call.due_loop { start := 0#usize, «end» := session.LANES } sent digit
    out

/-- [glaze_lasting_levers::check::add]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.add_loop.body
  (sent : Slice glaze_lasting.zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_lasting.zq.Zq)) (Slice glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let (z, index_mut_back) ← Slice.index_mut_usize sums l
    let z1 ← Slice.index_usize sent l
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z z1
    let s := index_mut_back z2
    ok (cont (iter1, s))

/-- [glaze_lasting_levers::check::add]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.add_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice glaze_lasting.zq.Zq)
  (sent : Slice glaze_lasting.zq.Zq) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, sums1) => check.add_loop.body sent iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_levers::check::add]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.check.add
  (sums : Slice glaze_lasting.zq.Zq) (sent : Slice glaze_lasting.zq.Zq) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  check.add_loop { start := 0#usize, «end» := session.LANES } sums sent

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::unspent]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.Session.unspent
  (self : session.Session) (group : Std.Usize) : Result Bool := do
  if group < self.plan.groups
  then let i ← self.spent >>> group
       let i1 ← lift (i &&& 1#u64)
       ok (i1 = 0#u64)
  else ok false

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::of_group]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.Session.of_group
  (self : session.Session) (all : Slice glaze_lasting.zq.Zq)
  (group : Std.Usize) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  let i ← session.Plan.first self.plan group
  let i1 ← group + 1#usize
  let i2 ← session.Plan.first self.plan i1
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    glaze_lasting.zq.Zq) all { start := i, «end» := i2 }

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::call]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.Session.call_loop0.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (p : session.Plan) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i2 : Std.U64)
  (group : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done keys)
  | some k =>
    let m ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice session.Macs)
        v7 k
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) m.joined
    let s8 := alloc.vec.Vec.deref v8
    let s9 ←
      check.Session.of_group
        {
          pairs := { set := v, place := i, keys := z },
          plan := p,
          load := l,
          sid := a,
          weighed := a1,
          stage := i1,
          draws := o,
          vectors := v1,
          weights := v2,
          keyed := s,
          rest := s1,
          ct := v3,
          phase := s2,
          slots := s3,
          products := s4,
          y := s5,
          z := v4,
          matrix := o1,
          early := o2,
          pads := s6,
          held := v5,
          tags := v6,
          keys := v7,
          verdict := s7,
          spent := i2
        } s8 group
    let keys1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes keys s9
    ok (cont (iter1, keys1))

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::call]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.Session.call_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (p : session.Plan) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i2 : Std.U64)
  (group : Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, keys1) => check.Session.call_loop0.body v i z p l a a1 i1 o v1
      v2 s s1 v3 s2 s3 s4 s5 v4 o1 o2 s6 v5 v6 v7 s7 i2 group iter1 keys1)
    (iter, keys)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::call]: loop body 2:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.Session.call_loop1_loop0.body
  (phi : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) phi i
    let z ← glaze_lasting.zq.Zq.from_i64 i1
    let g1 ← alloc.vec.Vec.push g z
    ok (cont (iter1, g1))

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::call]: loop 2:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.Session.call_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (phi : alloc.vec.Vec Std.I64)
  (g : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, g1) => check.Session.call_loop1_loop0.body phi iter1 g1)
    (iter, g)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::call]: loop body 3:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.Session.call_loop1_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (back : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done back)
  | some i =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) back i
    let z1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithNegZq.neg z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) back i
    let back1 := index_mut_back z1
    ok (cont (iter1, back1))

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::call]: loop 3:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.Session.call_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (back : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, back1) => check.Session.call_loop1_loop1.body iter1 back1)
    (iter, back)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::call]: loop body 1:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.Session.call_loop1.body
  (v : ring.Vectors)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (n : Std.Usize) (pads : Slice glaze_lasting.zq.Zq)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (own : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (class1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_lasting.zq.Zq)) × (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq))) ((alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq)) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v2, own, class1, keyed))
  | some l =>
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) weights l
    let s3 := alloc.vec.Vec.deref v3
    let phi ← ring.functional s3
    let g := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq n
    let g1 ←
      check.Session.call_loop1_loop0 { start := 0#usize, «end» := n } phi g
    let s4 := alloc.vec.Vec.deref g1
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let s5 := alloc.vec.Vec.deref v4
    let z ← glaze_lasting.zq.dot s4 s5
    let keyed1 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes keyed z
    let s6 := alloc.vec.Vec.deref v1
    let z1 ← check.joined s6 pads l
    let s7 := alloc.vec.Vec.deref g1
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s1
    let s8 := alloc.vec.Vec.deref v5
    let z2 ← glaze_lasting.zq.dot s7 s8
    let z3 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z1 z2
    let s9 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes own z3
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) class1
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v6 l
    let v7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) weights l
    let s10 := alloc.vec.Vec.deref v7
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
    let s11 := alloc.vec.Vec.deref v8
    let f1 ← moulin_core.field.Fp.dot s10 s11
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let (v9, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) class1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v9 l
    let s12 := alloc.vec.Vec.deref g1
    let back ← ring.Vectors.adjoint v s12
    let i := alloc.vec.Vec.len back
    let v10 := index_mut_back f2
    let s13 := deref_mut_back v10
    let back1 ←
      check.Session.call_loop1_loop1 { start := 0#usize, «end» := i } back
    let v11 ← alloc.vec.Vec.push v2 back1
    ok (cont (iter1, v11, s9, s13, keyed1))

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::call]: loop 1:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.Session.call_loop1
  (iter : core.ops.range.Range Std.Usize) (v : ring.Vectors)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (n : Std.Usize) (pads : Slice glaze_lasting.zq.Zq)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (own : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (class1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  loop
    (fun (iter1, v3, own1, class2, keyed1) => check.Session.call_loop1.body v s
      s1 s2 n pads weights v1 iter1 v3 own1 class2 keyed1)
    (iter, v2, own, class1, keyed)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::call]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.Session.call
  (self : session.Session) (group : Std.Usize)
  (context : Array Std.U8 64#usize) (claims1 : Slice glaze_lasting.check.Claim)
  :
  Result (check.Call × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.slots
  let n := alloc.vec.Vec.len v
  let pads ← session.Session.toward self self.pairs.place group
  let (weights, values, beta) ← check.lanes context claims1 n
  let v1 := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq session.LANES
  let own ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v1
  let class1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
  let i ← 2#usize * session.LANES
  let i1 := alloc.vec.Vec.len self.keys
  let i2 ← i * i1
  let v2 := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq i2
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v2
  let i3 := alloc.vec.Vec.len self.keys
  let keys1 ←
    check.Session.call_loop0 { start := 0#usize, «end» := i3 } self.pairs.set
      self.pairs.place self.pairs.keys self.plan self.load self.sid
      self.weighed self.stage self.draws self.vectors self.weights self.keyed
      self.rest self.ct self.phase self.slots self.products self.y self.z
      self.matrix self.early self.pads self.held self.tags self.keys
      self.verdict self.spent group keys
  let s := alloc.vec.Vec.deref beta
  let v3 ← check.powers s
  let v4 := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq session.LANES
  let keyed ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v4
  let (v5, s1, s2, keyed1) ←
    check.Session.call_loop1 { start := 0#usize, «end» := session.LANES }
      self.vectors self.keyed self.rest self.slots n pads weights v3
      (alloc.vec.Vec.new (alloc.vec.Vec glaze_lasting.zq.Zq)) own class1 keyed
  ok
    ({
       context,
       beta := v3,
       lasting := v5,
       own := s1,
       «class» := s2,
       keys := keys1
     }, keyed1)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::check]: loop body 1:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.Session.check_loop0_loop0.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (p : session.Plan) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i2 : Std.U64)
  (group : Std.Usize) (call : check.Call)
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sent : Array glaze_lasting.zq.Zq 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_lasting.zq.Zq 5#usize)) (check.Call × (Array glaze_lasting.zq.Zq
    5#usize)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (call, sent))
  | some l1 =>
    let s8 := alloc.vec.Vec.deref call.beta
    let s9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))) v5 k
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s9
    let s10 := alloc.vec.Vec.deref v8
    let s11 ←
      check.Session.of_group
        {
          pairs := { set := v, place := i, keys := z },
          plan := p,
          load := l,
          sid := a,
          weighed := a1,
          stage := i1,
          draws := o,
          vectors := v1,
          weights := v2,
          keyed := s,
          rest := s1,
          ct := v3,
          phase := s2,
          slots := s3,
          products := s4,
          y := s5,
          z := v4,
          matrix := o1,
          early := o2,
          pads := s6,
          held := v5,
          tags := v6,
          keys := v7,
          verdict := s7,
          spent := i2
        } s10 group
    let z1 ← check.joined s8 s11 l1
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) keyed
    let z2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v9 l1
    let z3 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub z1 z2
    let a2 ← Array.update sent l1 z3
    ok (cont (iter1, a2))

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::check]: loop 1:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.Session.check_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (p : session.Plan) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i2 : Std.U64)
  (group : Std.Usize) (call : check.Call)
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (k : Std.Usize) (sent : Array glaze_lasting.zq.Zq 5#usize) :
  Result (check.Call × (Array glaze_lasting.zq.Zq 5#usize))
  := do
  loop
    (fun (iter1, sent1) => check.Session.check_loop0_loop0.body v i z p l a a1
      i1 o v1 v2 s s1 v3 s2 s3 s4 s5 v4 o1 o2 s6 v5 v6 v7 s7 i2 group call
      keyed k iter1 sent1)
    (iter, sent)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::check]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.Session.check_loop0.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (p : session.Plan) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i2 : Std.U64)
  (loaded : glaze_lasting_samples.store.Loaded) (group : Std.Usize)
  (context : Array Std.U8 64#usize)
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (others : alloc.vec.Vec Std.Usize) (weight : glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize) (call : check.Call)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.Call ×
    (alloc.vec.Vec Std.U8)) (check.Call × (alloc.vec.Vec Std.U8)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (call, out))
  | some k =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let partner ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i3
    let sent := Array.repeat 5#usize glaze_lasting.zq.Zq.ZERO
    let (call1, sent1) ←
      check.Session.check_loop0_loop0
        { start := 0#usize, «end» := session.LANES } v i z p l a a1 i1 o v1 v2
        s s1 v3 s2 s3 s4 s5 v4 o1 o2 s6 v5 v6 v7 s7 i2 group call keyed k sent
    let m ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice session.Macs)
        v6 k
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) m.joined
    let s8 := alloc.vec.Vec.deref v8
    let tags ←
      check.Session.of_group
        {
          pairs := { set := v, place := i, keys := z },
          plan := p,
          load := l,
          sid := a,
          weighed := a1,
          stage := i1,
          draws := o,
          vectors := v1,
          weights := v2,
          keyed := s,
          rest := s1,
          ct := v3,
          phase := s2,
          slots := s3,
          products := s4,
          y := s5,
          z := v4,
          matrix := o1,
          early := o2,
          pads := s6,
          held := v5,
          tags := v6,
          keys := v7,
          verdict := s7,
          spent := i2
        } s8 group
    let (t, _) ← glaze_lasting_samples.store.Loaded.toward loaded partner
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) t.joined
    let s9 := alloc.vec.Vec.deref v9
    let sums ← check.Call.sums call1 tags weight s9
    let i4 ← check.BYTES
    let message := alloc.vec.Vec.with_capacity Std.U8 i4
    let s10 ← lift (Array.to_slice sent1)
    let message1 ← glaze_lasting.zq.pack s10 message
    let i5 ←
      glaze_lasting.pairs.Pairs.party { set := v, place := i, keys := z }
    let s11 := alloc.vec.Vec.deref message1
    let v10 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) sums
    let s12 := alloc.vec.Vec.deref v10
    let hash ←
      session.hashed context (Array.make 2#usize [ i5, partner ]) s11 s12
    let s13 ← lift (Array.to_slice hash)
    let message2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1 s13
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let s14 ← lift (Array.to_slice context)
    let s15 := alloc.vec.Vec.deref message2
    let out1 ←
      glaze_lasting.pairs.Pairs.hand { set := v, place := i, keys := z } i6
        check.STEP s14 s15 out
    ok (cont (iter1, call1, out1))

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::check]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.Session.check_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (p : session.Plan) (l : glaze_lasting.ext.Load) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.U8)
  (o : Option glaze_lasting.draws.Draws) (v1 : ring.Vectors)
  (v2 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec glaze_lasting.zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (v6 : alloc.vec.Vec session.Macs)
  (v7 : alloc.vec.Vec session.Macs)
  (s7 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i2 : Std.U64)
  (loaded : glaze_lasting_samples.store.Loaded) (group : Std.Usize)
  (context : Array Std.U8 64#usize) (call : check.Call)
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (others : alloc.vec.Vec Std.Usize) (weight : glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec Std.U8) :
  Result (check.Call × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, call1, out1) => check.Session.check_loop0.body v i z p l a a1
      i1 o v1 v2 s s1 v3 s2 s3 s4 s5 v4 o1 o2 s6 v5 v6 v7 s7 i2 loaded group
      context keyed others weight iter1 call1 out1)
    (iter, call, out)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::check]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.Session.check
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (group : Std.Usize) (claims1 : Slice glaze_lasting.check.Claim)
  (vw : Array Std.U8 64#usize) :
  Result ((core.result.Result (check.Call × (alloc.vec.Vec Std.U8))
    glaze_lasting.error.Abort) × session.Session)
  := do
  let b ← session.Session.ready self
  let b1 ← if b
           then check.Session.unspent self group
           else ok false
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.State b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← session.Session.admitted self loaded
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.slots
      let i := alloc.vec.Vec.len v
      let o ← check.context vw group claims1 i
      let r2 ← core.option.Option.ok_or o glaze_lasting.error.Abort.State
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 ← 1#u64 <<< group
        let i2 ← lift (self.spent ||| i1)
        let (call, keyed) ←
          check.Session.call { self with spent := i2 } group val claims1
        let others ← session.Session.others { self with spent := i2 }
        let weight ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_lasting.zq.Zq) self.weights self.pairs.place
        let i3 := alloc.vec.Vec.len others
        let (call1, out) ←
          check.Session.check_loop0 { start := 0#usize, «end» := i3 }
            self.pairs.set self.pairs.place self.pairs.keys self.plan 
            self.load self.sid self.weighed self.stage self.draws self.vectors
            self.weights self.keyed self.rest self.ct self.phase self.slots
            self.products self.y self.z self.matrix self.early self.pads
            self.held self.tags self.keys self.verdict i2 loaded group val call
            keyed others weight (alloc.vec.Vec.new Std.U8)
        let i4 ← session.Plan.first self.plan group
        let i5 ← group + 1#usize
        let i6 ← session.Plan.first self.plan i5
        let self1 ← session.Session.erase { self with spent := i2 } i4 i6
        let s := alloc.vec.Vec.deref out
        ct.open_slice core.marker.CopyU8 s
        ok (core.result.Result.Ok (call1, out), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (check.Call × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (check.Call × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (check.Call × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::read_check]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.Session.read_check
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (call : check.Call) (messages : Slice Std.U8) :
  Result (core.result.Result check.Read glaze_lasting.error.Abort)
  := do
  let r ← session.Session.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      session.Session.read self check.STEP call.context messages session.LANES
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok { call, messages := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        check.Read (core.convert.FromSame glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      check.Read (core.convert.FromSame glaze_lasting.error.Abort) residual

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::test]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.Session.test_loop.body
  (v : alloc.vec.Vec glaze_lasting.zq.Zq)
  (loaded : glaze_lasting_samples.store.Loaded)
  (v1 : alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec
  Std.U8) × (alloc.vec.Vec Std.U8))) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (others : alloc.vec.Vec Std.Usize) (partners : alloc.vec.Vec Std.Usize)
  (own : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (any : moulin_core.secret.Secret (Array Std.U64 1#usize))
  (failed : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (moulin_core.secret.Secret (Array Std.U64 1#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    ((moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (moulin_core.secret.Secret (Array Std.U64 1#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, any, failed))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let (_, on) ← glaze_lasting_samples.store.Loaded.toward loaded i
    let (sent, bytes, hash) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec Std.U8) ×
        (alloc.vec.Vec Std.U8))) v1 k
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v i1
    let s3 := alloc.vec.Vec.deref sent
    let due ←
      check.Call.due
        {
          context := a,
          beta := v2,
          lasting := v3,
          own := s,
          «class» := s1,
          keys := s2
        } k z on s3
    let (v4, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) sums
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let s5 := alloc.vec.Vec.deref sent
    let s6 ← check.add s4 s5
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let s7 := alloc.vec.Vec.deref bytes
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) due
    let s8 := alloc.vec.Vec.deref v5
    let a1 ← session.hashed a (Array.make 2#usize [ i2, own ]) s7 s8
    let s9 := alloc.vec.Vec.deref hash
    let i3 ← glaze_lasting_samples.samples.differ a1 s9
    let (v6, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) failed
    let (i4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v6 k
    let i5 ← lift (i4 ||| i3)
    let v7 := index_mut_back i5
    let failed1 := deref_mut_back2 v7
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) failed1
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v8 k
    let (a2, deref_mut_back3) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) any
    let i7 ← Array.index_usize a2 0#usize
    let i8 ← lift (i7 ||| i6)
    let a3 ← Array.update a2 0#usize i8
    let v9 := deref_mut_back1 s6
    let sums1 := deref_mut_back v9
    let s10 := deref_mut_back3 a3
    ok (cont (iter1, sums1, s10, failed1))

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::test]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.Session.test_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.Zq)
  (loaded : glaze_lasting_samples.store.Loaded)
  (v1 : alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec
  Std.U8) × (alloc.vec.Vec Std.U8))) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (others : alloc.vec.Vec Std.Usize) (partners : alloc.vec.Vec Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (any : moulin_core.secret.Secret (Array Std.U64 1#usize))
  (failed : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (own : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) ×
    (moulin_core.secret.Secret (Array Std.U64 1#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, sums1, any1, failed1) => check.Session.test_loop.body v loaded
      v1 a v2 v3 s s1 s2 others partners own iter1 sums1 any1 failed1)
    (iter, sums, any, failed)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::test]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.Session.test
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (read : check.Read) (more : Slice Std.U64) :
  Result ((core.result.Result (check.Tested ×
    glaze_lasting_samples.store.Write) glaze_lasting.error.Abort) ×
    glaze_lasting_samples.store.Loaded)
  := do
  let r ← session.Session.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let others ← session.Session.others self
    let partners ← session.Session.partners self
    let i := Slice.len more
    let i1 := alloc.vec.Vec.len partners
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.State (i = i1)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) read.call.own
      let s := alloc.vec.Vec.deref v
      let v1 ←
        alloc.slice.Slice.to_vec glaze_lasting.zq.Zq.Insts.CoreCloneClone s
      let sums ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v1
      let any ←
        moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
          1#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
          (Array.make 1#usize [ 0#u64 ])
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU64 more
      let failed ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) v2
      let own ← glaze_lasting.pairs.Pairs.party self.pairs
      let i2 := alloc.vec.Vec.len partners
      let (sums1, any1, failed1) ←
        check.Session.test_loop { start := 0#usize, «end» := i2 } self.weights
          loaded read.messages read.call.context read.call.beta
          read.call.lasting read.call.own read.call.class read.call.keys others
          partners sums any failed own
      let s1 := alloc.vec.Vec.deref partners
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) failed1
      let s2 := alloc.vec.Vec.deref v3
      let (w, loaded1) ← glaze_lasting_samples.store.Loaded.mark loaded s1 s2
      ok (core.result.Result.Ok
        ({ sums := sums1, «class» := read.call.class, failed := any1 }, w),
        loaded1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (check.Tested × glaze_lasting_samples.store.Write)
          (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, loaded)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (check.Tested × glaze_lasting_samples.store.Write)
        (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, loaded)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::accept]: loop body 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.check.Session.accept_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (bound : moulin_mpc.ring.int192.I192) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U64) (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («over», off))
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v l
    let lw ← glaze_lasting.zq.Zq.centred z
    let i ← moulin_mpc.ring.int192.I192.above lw bound
    let over1 ← lift («over» ||| i)
    let f ← glaze_lasting.draws.mod_p lw
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 l
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let i1 ← moulin_core.field.Fp.value f2
    let off1 ← lift (off ||| i1)
    ok (cont (iter1, over1, off1))

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::accept]: loop 0:
    Source: 'glaze/lasting-levers/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.check.Session.accept_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (bound : moulin_mpc.ring.int192.I192) («over» : Std.U64) (off : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, over1, off1) => check.Session.accept_loop.body s s1 bound
      iter1 over1 off1)
    (iter, «over», off)

/-- [glaze_lasting_levers::check::{glaze_lasting_levers::session::Session}::accept]:
    Source: 'glaze/lasting-levers/src/check.rs' -/
def _root_.glaze_lasting_levers.check.Session.accept
  (self : session.Session) (loaded : glaze_lasting_samples.store.Loaded)
  (tested : check.Tested) :
  Result (core.result.Result Unit glaze_lasting.error.Abort)
  := do
  let a ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) tested.failed
  let i ← Array.index_usize a 0#usize
  let r ← session.Session.passed self loaded i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let c ← session.Session.constants self
    let i1 ← glaze_lasting.pairs.Pairs.len self.pairs
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 - 1#u64
    let bound ← moulin_mpc.ring.int192.I192.mul_u64 c.lane_bound i3
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) tested.sums
    let i4 := alloc.vec.Vec.len v
    let («over», off) ←
      check.Session.accept_loop { start := 0#usize, «end» := i4 } tested.sums
        tested.class bound 0#u64 0#u64
    let r1 ←
      glaze_lasting.error.check glaze_lasting.error.Abort.LaneBound («over» =
        0#u64)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      glaze_lasting.error.check glaze_lasting.error.Abort.LaneClass (off =
        0#u64)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame glaze_lasting.error.Abort) residual

end glaze_lasting_levers
