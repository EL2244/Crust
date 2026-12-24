-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingSession.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLastingSession.Funs.Session
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::check::STEP]
    Source: 'glaze/lasting/src/check.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.check.STEP : Std.U8 := 12#u8

/-- [glaze_lasting::check::{impl core::clone::Clone for glaze_lasting::check::Claim}::clone]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Claim.Insts.CoreCloneClone.clone
  (self : check.Claim) : Result check.Claim := do
  let v ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × moulin_core.field.Fp))
      self.terms
  let f ← moulin_core.field.Fp.Insts.CoreCloneClone.clone self.value
  ok { terms := v, value := f }

/-- Trait implementation: [glaze_lasting::check::{impl core::clone::Clone for glaze_lasting::check::Claim}]
    Source: 'glaze/lasting/src/check.rs' -/
@[reducible]
def _root_.glaze_lasting.check.Claim.Insts.CoreCloneClone : core.clone.Clone check.Claim := {
  clone := check.Claim.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting::check::count]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.count (lanes1 : Std.Usize) : Result Std.Usize := do
  let i ← params.GAPS
  let i1 ← 2#usize * i
  let i2 ← lanes1 + i1
  let i3 ← params.FREE
  let i4 ← 2#usize * i3
  i2 + i4

/-- [glaze_lasting::check::bytes]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.bytes (lanes1 : Std.Usize) : Result Std.Usize := do
  let i ← check.count lanes1
  let i1 ← zq.bytes i
  let i2 ← i1 + 64#usize
  i2 + pairs.TAG

/-- [glaze_lasting::check::context]: loop body 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.context_loop0_loop0.body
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

/-- [glaze_lasting::check::context]: loop 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.context_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) (fits : Bool)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, bytes1, fits1) => check.context_loop0_loop0.body n terms iter1
      bytes1 fits1)
    (iter, bytes, fits)

/-- [glaze_lasting::check::context]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.context_loop0.body
  (claims1 : Slice check.Claim) (n : Std.Usize)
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

/-- [glaze_lasting::check::context]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.context_loop0
  (iter : core.ops.range.Range Std.Usize) (claims1 : Slice check.Claim)
  (n : Std.Usize) (bytes : alloc.vec.Vec Std.U8) (fits : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, bytes1, fits1) => check.context_loop0.body claims1 n iter1
      bytes1 fits1)
    (iter, bytes, fits)

/-- [glaze_lasting::check::context]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.context
  (vw : Array Std.U8 64#usize) (group : Std.Usize)
  (claims1 : Slice check.Claim) (n : Std.Usize) :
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

/-- [glaze_lasting::check::lanes]: loop body 2:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.lanes_loop0_loop0_loop0.body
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

/-- [glaze_lasting::check::lanes]: loop 2:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.lanes_loop0_loop0_loop0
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

/-- [glaze_lasting::check::lanes]: loop body 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.lanes_loop0_loop0.body
  (claims1 : Slice check.Claim) (l : Std.Usize)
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
    let (x, s1) ← pairs.draw_p s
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

/-- [glaze_lasting::check::lanes]: loop 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.lanes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (claims1 : Slice check.Claim)
  (s : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (values : alloc.vec.Vec moulin_core.field.Fp) (l : Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1, weights1, values1) => check.lanes_loop0_loop0.body claims1
      l iter1 s1 weights1 values1)
    (iter, s, weights, values)

/-- [glaze_lasting::check::lanes]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.lanes_loop0.body
  (claims1 : Slice check.Claim) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream)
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

/-- [glaze_lasting::check::lanes]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.lanes_loop0
  (iter : core.ops.range.Range Std.Usize) (claims1 : Slice check.Claim)
  (s : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1, weights1, values1) => check.lanes_loop0.body claims1 iter1
      s1 weights1 values1)
    (iter, s, weights, values)

/-- [glaze_lasting::check::lanes]: loop body 3:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.lanes_loop1.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (beta : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done beta)
  | some _ =>
    let (z, s1) ← zq.Zq.draw s
    let beta1 ← alloc.vec.Vec.push beta z
    ok (cont (iter1, s1, beta1))

/-- [glaze_lasting::check::lanes]: loop 3:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.lanes_loop1
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (beta : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, s1, beta1) => check.lanes_loop1.body iter1 s1 beta1)
    (iter, s, beta)

/-- [glaze_lasting::check::lanes]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.lanes
  (context : Array Std.U8 64#usize) (claims1 : Slice check.Claim)
  (lanes1 : Std.Usize) (n : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec zq.Zq))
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
      moulin_core.field.Fp.Insts.CoreCloneClone) v lanes1
  let values ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO lanes1
  let (s3, weights1, values1) ←
    check.lanes_loop0 { start := 0#usize, «end» := lanes1 } claims1 s2 weights
      values
  let beta := alloc.vec.Vec.with_capacity zq.Zq lanes1
  let beta1 ← check.lanes_loop1 { start := 0#usize, «end» := lanes1 } s3 beta
  ok (weights1, values1, beta1)

/-- [glaze_lasting::check::powers]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.powers_loop.body
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec zq.Zq))) (alloc.vec.Vec (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← m - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        zq.Zq)) out i
    let i1 ← l - 1#usize
    let top ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v i1
    let next ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO l
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        zq.Zq) next { start := 1#usize }
    let i2 ← m - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        zq.Zq)) out i2
    let i3 ← l - 1#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)
        v1 { «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice zq.Zq.Insts.CoreMarkerCopy s s1
    let z ← zq.Zq.from_u64 4#u64
    let z1 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul top z
    let next1 := index_mut_back s2
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq)
        next1 0#usize
    let next2 := index_mut_back1 z1
    let (z2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq)
        next2 1#usize
    let z3 ← zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z2 top
    let next3 := index_mut_back2 z3
    let out1 ← alloc.vec.Vec.push out next3
    ok (cont (iter1, out1))

/-- [glaze_lasting::check::powers]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.powers_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) :
  Result (alloc.vec.Vec (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, out1) => check.powers_loop.body l iter1 out1)
    (iter, out)

/-- [glaze_lasting::check::powers]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.powers
  (beta : Slice zq.Zq) : Result (alloc.vec.Vec (alloc.vec.Vec zq.Zq)) := do
  let l := Slice.len beta
  let v ← alloc.slice.Slice.to_vec zq.Zq.Insts.CoreCloneClone beta
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
      zq.Zq) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  check.powers_loop { start := 1#usize, «end» := l } l ret

/-- [glaze_lasting::check::joined]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.joined_loop.body
  (beta : Slice (alloc.vec.Vec zq.Zq)) (both : Slice zq.Zq) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Zq) zq.Zq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ← Slice.index_usize beta m
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v l
    let i := Slice.len beta
    let i1 ← i + m
    let z1 ← Slice.index_usize both i1
    let z2 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z z1
    let out1 ← zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign out z2
    ok (cont (iter1, out1))

/-- [glaze_lasting::check::joined]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.joined_loop
  (iter : core.ops.range.Range Std.Usize) (beta : Slice (alloc.vec.Vec zq.Zq))
  (both : Slice zq.Zq) (l : Std.Usize) (out : zq.Zq) :
  Result zq.Zq
  := do
  loop
    (fun (iter1, out1) => check.joined_loop.body beta both l iter1 out1)
    (iter, out)

/-- [glaze_lasting::check::joined]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.joined
  (beta : Slice (alloc.vec.Vec zq.Zq)) (both : Slice zq.Zq) (l : Std.Usize) :
  Result zq.Zq
  := do
  let out ← Slice.index_usize both l
  let i := Slice.len beta
  check.joined_loop { start := 0#usize, «end» := i } beta both l out

/-- [glaze_lasting::check::second]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.second_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (z, s1) ← zq.Zq.draw s
    let out1 ← alloc.vec.Vec.push out z
    ok (cont (iter1, s1, out1))

/-- [glaze_lasting::check::second]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.second_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, s1, out1) => check.second_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [glaze_lasting::check::second]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.second
  (context : Array Std.U8 64#usize) (prover : Std.Usize) (verifier : Std.Usize)
  (sent : Slice zq.Zq) (lanes1 : Std.Usize) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 115#u8, 101#u8, 99#u8, 111#u8,
        110#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let bytes ← zq.pack sent (alloc.vec.Vec.new Std.U8)
  let s1 ← lift (Array.to_slice context)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let i ← lift (UScalar.cast .U8 prover)
  let i1 ← lift (UScalar.cast .U8 verifier)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let s3 := alloc.vec.Vec.deref bytes
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s3
  let s4 ← mldsa.keccak.Xof.finish x3
  let i2 ← 2#usize * lanes1
  let out := alloc.vec.Vec.with_capacity zq.Zq i2
  let i3 ← 2#usize * lanes1
  check.second_loop { start := 0#usize, «end» := i3 } s4 out

/-- [glaze_lasting::check::combined]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.combined_loop.body
  (factors : Slice zq.Zq) (lanes1 : Slice (Array zq.Zq 31#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Array zq.Zq 31#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    31#usize)) (Array zq.Zq 31#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let z ← Slice.index_usize factors l
    let a ← Slice.index_usize lanes1 l
    let out1 ← session.scaled z a out
    ok (cont (iter1, out1))

/-- [glaze_lasting::check::combined]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.combined_loop
  (iter : core.ops.range.Range Std.Usize) (factors : Slice zq.Zq)
  (lanes1 : Slice (Array zq.Zq 31#usize)) (out : Array zq.Zq 31#usize) :
  Result (Array zq.Zq 31#usize)
  := do
  loop
    (fun (iter1, out1) => check.combined_loop.body factors lanes1 iter1 out1)
    (iter, out)

/-- [glaze_lasting::check::combined]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.combined
  (cover : Array zq.Zq 31#usize) (factors : Slice zq.Zq)
  (lanes1 : Slice (Array zq.Zq 31#usize)) :
  Result (Array zq.Zq 31#usize)
  := do
  let i := Slice.len lanes1
  check.combined_loop { start := 0#usize, «end» := i } factors lanes1 cover

/-- [glaze_lasting::check::expected]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.expected_loop.body
  (verifier : columns.Verifier) (covers : columns.Keys) (xi : Slice zq.Zq)
  (sent : Slice zq.Zq) (keys : Slice (Array zq.Zq 31#usize))
  (lanes1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (due : Array (Array zq.Zq 31#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array zq.Zq
    31#usize) 2#usize)) (Array (Array zq.Zq 31#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done due)
  | some e =>
    let i ← lanes1 * e
    let i1 ← e + 1#usize
    let i2 ← lanes1 * i1
    let factors ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        zq.Zq) xi { start := i, «end» := i2 }
    let i3 ← params.GAPS
    let i4 ← 2#usize * i3
    let i5 ← lanes1 + i4
    let i6 ← params.FREE
    let i7 ← i6 * e
    let «at» ← i5 + i7
    let i8 ← params.FREE
    let i9 ← «at» + i8
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        zq.Zq) sent { start := «at», «end» := i9 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq) sent
        { «end» := lanes1 }
    let z ← zq.dot factors s1
    let r ← code.complete s z
    let a ← code.Table.row covers.keys e
    let a1 ← check.combined a factors keys
    let a2 ← columns.Verifier.expected verifier r a1
    let a3 ← Array.update due e a2
    ok (cont (iter1, a3))

/-- [glaze_lasting::check::expected]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.expected_loop
  (iter : core.ops.range.Range Std.Usize) (verifier : columns.Verifier)
  (covers : columns.Keys) (xi : Slice zq.Zq) (sent : Slice zq.Zq)
  (keys : Slice (Array zq.Zq 31#usize)) (lanes1 : Std.Usize)
  (due : Array (Array zq.Zq 31#usize) 2#usize) :
  Result (Array (Array zq.Zq 31#usize) 2#usize)
  := do
  loop
    (fun (iter1, due1) => check.expected_loop.body verifier covers xi sent keys
      lanes1 iter1 due1)
    (iter, due)

/-- [glaze_lasting::check::expected]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.expected
  (verifier : columns.Verifier) (covers : columns.Keys) (xi : Slice zq.Zq)
  (sent : Slice zq.Zq) (keys : Slice (Array zq.Zq 31#usize)) :
  Result (Array (Array zq.Zq 31#usize) 2#usize)
  := do
  let lanes1 := Slice.len keys
  let a := Array.repeat 31#usize zq.Zq.ZERO
  let due := Array.repeat 2#usize a
  check.expected_loop { start := 0#usize, «end» := 2#usize } verifier covers xi
    sent keys lanes1 due

/-- [glaze_lasting::check::{glaze_lasting::check::Call}::over_lasting]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Call.over_lasting_loop.body
  (weight : zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array zq.Zq 31#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    zq.Zq 31#usize))) (alloc.vec.Vec (Array zq.Zq 31#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array zq.Zq
        31#usize)) out l
    let a1 := Array.repeat 31#usize zq.Zq.ZERO
    let a2 ← session.scaled weight a a1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        zq.Zq 31#usize)) out l
    let out1 := index_mut_back a2
    ok (cont (iter1, out1))

/-- [glaze_lasting::check::{glaze_lasting::check::Call}::over_lasting]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Call.over_lasting_loop
  (iter : core.ops.range.Range Std.Usize) (weight : zq.Zq)
  (out : alloc.vec.Vec (Array zq.Zq 31#usize)) :
  Result (alloc.vec.Vec (Array zq.Zq 31#usize))
  := do
  loop
    (fun (iter1, out1) => check.Call.over_lasting_loop.body weight iter1 out1)
    (iter, out)

/-- [glaze_lasting::check::{glaze_lasting::check::Call}::over_lasting]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Call.over_lasting
  (self : check.Call) (weight : zq.Zq) (table : code.Table) :
  Result (alloc.vec.Vec (Array zq.Zq 31#usize))
  := do
  let s := alloc.vec.Vec.deref self.lasting
  let out ← code.dots s table
  let i := alloc.vec.Vec.len out
  check.Call.over_lasting_loop { start := 0#usize, «end» := i } weight out

/-- [glaze_lasting::check::{glaze_lasting::check::Call}::with_fresh]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Call.with_fresh_loop.body
  (self : check.Call) (table : code.Table)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array zq.Zq 31#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    zq.Zq 31#usize))) (alloc.vec.Vec (Array zq.Zq 31#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice code.Table)
        self.fresh l
    let a ← code.dot t table self.first
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array zq.Zq
        31#usize)) sums l
    let a2 ← session.scaled zq.Zq.ONE a a1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        zq.Zq 31#usize)) sums l
    let sums1 := index_mut_back a2
    ok (cont (iter1, sums1))

/-- [glaze_lasting::check::{glaze_lasting::check::Call}::with_fresh]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Call.with_fresh_loop
  (iter : core.ops.range.Range Std.Usize) (self : check.Call)
  (sums : alloc.vec.Vec (Array zq.Zq 31#usize)) (table : code.Table) :
  Result (alloc.vec.Vec (Array zq.Zq 31#usize))
  := do
  loop
    (fun (iter1, sums1) => check.Call.with_fresh_loop.body self table iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting::check::{glaze_lasting::check::Call}::with_fresh]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Call.with_fresh
  (self : check.Call) (sums : alloc.vec.Vec (Array zq.Zq 31#usize))
  (table : code.Table) :
  Result (alloc.vec.Vec (Array zq.Zq 31#usize))
  := do
  let i := alloc.vec.Vec.len sums
  check.Call.with_fresh_loop { start := 0#usize, «end» := i } self sums table

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::unspent]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Session.unspent
  (self : session.Session) (group : Std.Usize) : Result Bool := do
  if group < self.plan.groups
  then let i ← self.spent >>> group
       let i1 ← lift (i &&& 1#u64)
       ok (i1 = 0#u64)
  else ok false

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::call]: loop body 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.call_loop0_loop0.body
  (phi : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) phi i
    let z ← zq.Zq.from_i64 i1
    let g1 ← alloc.vec.Vec.push g z
    ok (cont (iter1, g1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::call]: loop 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.call_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (phi : alloc.vec.Vec Std.I64)
  (g : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, g1) => check.Session.call_loop0_loop0.body phi iter1 g1)
    (iter, g)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::call]: loop body 2:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.call_loop0_loop1.body
  (iter : core.ops.range.Range Std.Usize) (back : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done back)
  | some i =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) back i
    let z1 ← zq.Zq.Insts.CoreOpsArithNegZq.neg z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq)
        back i
    let back1 := index_mut_back z1
    ok (cont (iter1, back1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::call]: loop 2:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.call_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (back : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, back1) => check.Session.call_loop0_loop1.body iter1 back1)
    (iter, back)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::call]: loop body 3:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.call_loop0_loop2.body
  (self : session.Session) («at» : Std.Usize)
  (beta : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fresh : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fresh)
  | some m =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        zq.Zq)) beta m
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v l
    let i ← «at» % params.WIDTH
    let i1 ← i + self.plan.lanes
    let i2 ← i1 + m
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq)
        fresh i2
    let fresh1 := index_mut_back z
    ok (cont (iter1, fresh1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::call]: loop 3:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.call_loop0_loop2
  (self : session.Session) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (beta : alloc.vec.Vec (alloc.vec.Vec zq.Zq))
  (l : Std.Usize) (fresh : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, fresh1) => check.Session.call_loop0_loop2.body self «at» beta
      l iter1 fresh1)
    (iter, fresh)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::call]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.call_loop0.body
  (self : session.Session) (v : ring.Vectors)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (n : Std.Usize) («at» : Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (beta : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) (pads : Slice zq.Zq)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec code.Grouped)
  (v2 : alloc.vec.Vec code.Table)
  (own : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  («class» : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    code.Grouped) × (alloc.vec.Vec code.Table) × (moulin_core.secret.Secret
    (alloc.vec.Vec zq.Zq)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    ((alloc.vec.Vec code.Grouped) × (alloc.vec.Vec code.Table) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2, own, «class», keyed))
  | some l =>
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) weights l
    let s3 := alloc.vec.Vec.deref v3
    let phi ← ring.functional s3
    let g := alloc.vec.Vec.with_capacity zq.Zq n
    let g1 ←
      check.Session.call_loop0_loop0 { start := 0#usize, «end» := n } phi g
    let s4 := alloc.vec.Vec.deref g1
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let s5 := alloc.vec.Vec.deref v4
    let z ← zq.dot s4 s5
    let keyed1 ←
      moulin_core.secret.SecretVec.push zq.Zq.Insts.ZeroizeDefaultIsZeroes
        keyed z
    let s6 := alloc.vec.Vec.deref beta
    let z1 ← check.joined s6 pads l
    let s7 := alloc.vec.Vec.deref g1
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s1
    let s8 := alloc.vec.Vec.deref v5
    let z2 ← zq.dot s7 s8
    let z3 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z1 z2
    let s9 ←
      moulin_core.secret.SecretVec.push zq.Zq.Insts.ZeroizeDefaultIsZeroes own
        z3
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) «class»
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
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) «class»
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v9 l
    let s12 := alloc.vec.Vec.deref g1
    let back ← ring.Vectors.adjoint v s12
    let i := alloc.vec.Vec.len back
    let v10 := index_mut_back f2
    let s13 := deref_mut_back v10
    let back1 ←
      check.Session.call_loop0_loop1 { start := 0#usize, «end» := i } back
    let s14 := alloc.vec.Vec.deref back1
    let g2 ← code.encode_grouped s14
    let v11 ← alloc.vec.Vec.push v1 g2
    let i1 ← «at» % params.WIDTH
    let i2 ← 2#usize * self.plan.lanes
    let i3 ← i1 + i2
    let fresh ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i3
    let i4 ← «at» % params.WIDTH
    let i5 ← i4 + l
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq)
        fresh i5
    let fresh1 := index_mut_back1 zq.Zq.ONE
    let fresh2 ←
      check.Session.call_loop0_loop2 self
        { start := 0#usize, «end» := self.plan.lanes } «at» beta l fresh1
    let s15 := alloc.vec.Vec.deref fresh2
    let t ← code.encode s15
    let v12 ← alloc.vec.Vec.push v2 t
    ok (cont (iter1, v11, v12, s9, s13, keyed1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::call]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.call_loop0
  (self : session.Session) (iter : core.ops.range.Range Std.Usize)
  (v : ring.Vectors) (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (n : Std.Usize) («at» : Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (beta : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) (pads : Slice zq.Zq)
  (v1 : alloc.vec.Vec code.Grouped) (v2 : alloc.vec.Vec code.Table)
  (own : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  («class» : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result ((alloc.vec.Vec code.Grouped) × (alloc.vec.Vec code.Table) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  loop
    (fun (iter1, v3, v4, own1, class1, keyed1) => check.Session.call_loop0.body
      self v s s1 s2 n «at» weights beta pads iter1 v3 v4 own1 class1 keyed1)
    (iter, v1, v2, own, «class», keyed)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::call]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Session.call
  (self : session.Session) (group : Std.Usize)
  (context : Array Std.U8 64#usize) (claims1 : Slice check.Claim) :
  Result (check.Call × (alloc.vec.Vec (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.slots
  let n := alloc.vec.Vec.len v
  let «at» ← session.Plan.first self.plan group
  let (weights, values, beta) ← check.lanes context claims1 self.plan.lanes n
  let s := alloc.vec.Vec.deref beta
  let beta1 ← check.powers s
  let first ← «at» / params.WIDTH
  let pads ← session.Session.toward self self.pairs.place group
  let v1 := alloc.vec.Vec.with_capacity zq.Zq self.plan.lanes
  let own ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v1
  let «class» ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
  let v2 := alloc.vec.Vec.with_capacity zq.Zq self.plan.lanes
  let keyed ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v2
  let (v3, v4, s1, s2, keyed1) ←
    check.Session.call_loop0 self
      { start := 0#usize, «end» := self.plan.lanes } self.vectors self.keyed
      self.rest self.slots n «at» weights beta1 pads (alloc.vec.Vec.new
      code.Grouped) (alloc.vec.Vec.new code.Table) own «class» keyed
  ok
    ({
       group,
       context,
       lasting := v3,
       fresh := v4,
       first,
       own := s1,
       «class» := s2
     }, beta1, keyed1)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::omega]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.omega_loop.body
  (beta : Slice (alloc.vec.Vec zq.Zq)) (keyed : Slice zq.Zq)
  (held : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (iter : core.ops.range.Range Std.Usize) (sent : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sent)
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) held
    let s := alloc.vec.Vec.deref v
    let z ← check.joined beta s l
    let z1 ← Slice.index_usize keyed l
    let z2 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub z z1
    let sent1 ← alloc.vec.Vec.push sent z2
    ok (cont (iter1, sent1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::omega]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.omega_loop
  (iter : core.ops.range.Range Std.Usize) (beta : Slice (alloc.vec.Vec zq.Zq))
  (keyed : Slice zq.Zq)
  (held : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (sent : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, sent1) => check.Session.omega_loop.body beta keyed held iter1
      sent1)
    (iter, sent)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::omega]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Session.omega
  (self : session.Session) (beta : Slice (alloc.vec.Vec zq.Zq))
  (keyed : Slice zq.Zq) (place : Std.Usize) (group : Std.Usize) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  let held ← session.Session.held self place group
  let i ← check.count self.plan.lanes
  let sent := alloc.vec.Vec.with_capacity zq.Zq i
  check.Session.omega_loop { start := 0#usize, «end» := self.plan.lanes } beta
    keyed held sent

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::hand]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.hand_loop0.body
  (call : check.Call) (v : alloc.vec.Vec Bool) (i : Std.Usize)
  (lanes1 : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec columns.Fresh) (sent : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    columns.Fresh) × (alloc.vec.Vec zq.Zq)) ((alloc.vec.Vec columns.Fresh) ×
    (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, sent))
  | some e =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        columns.Fresh) v1 k
    let i1 ←
      session.Plan.cover { opened := v, groups := i, lanes := lanes1 }
        call.group e
    let (f1, sent1) ← columns.Fresh.put_cover f i1 zq.Zq.ZERO sent
    let v2 := index_mut_back f1
    ok (cont (iter1, v2, sent1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::hand]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.hand_loop0
  (call : check.Call) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Bool) (i : Std.Usize) (lanes1 : Std.Usize)
  (v1 : alloc.vec.Vec columns.Fresh) (k : Std.Usize)
  (sent : alloc.vec.Vec zq.Zq) :
  Result ((alloc.vec.Vec columns.Fresh) × (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, v2, sent1) => check.Session.hand_loop0.body call v i lanes1 k
      iter1 v2 sent1)
    (iter, v1, sent)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::hand]: loop body 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.hand_loop1.body
  (call : check.Call) (v : alloc.vec.Vec Bool) (i : Std.Usize)
  (lanes1 : Std.Usize) (xi : alloc.vec.Vec zq.Zq) (t : code.Table)
  (t1 : code.Table) (values : alloc.vec.Vec (Array zq.Zq 31#usize))
  (tags : alloc.vec.Vec (Array zq.Zq 31#usize))
  (iter : core.ops.range.Range Std.Usize) (sent : alloc.vec.Vec zq.Zq)
  (sums : Array (Array zq.Zq 31#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec zq.Zq)
    × (Array (Array zq.Zq 31#usize) 2#usize)) ((alloc.vec.Vec zq.Zq) × (Array
    (Array zq.Zq 31#usize) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sent, sums))
  | some e =>
    let place ←
      session.Plan.cover { opened := v, groups := i, lanes := lanes1 }
        call.group e
    let i1 ← lanes1 * e
    let i2 ← e + 1#usize
    let i3 ← lanes1 * i2
    let factors ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq) xi
        { start := i1, «end» := i3 }
    let a ← code.Table.row t place
    let s := alloc.vec.Vec.deref values
    let a1 ← check.combined a factors s
    let i4 ← params.FREE
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)) a1
        { «end» := i4 }
    let sent1 ←
      alloc.vec.Vec.extend_from_slice zq.Zq.Insts.CoreCloneClone sent s1
    let a2 ← code.Table.row t1 place
    let s2 := alloc.vec.Vec.deref tags
    let a3 ← check.combined a2 factors s2
    let a4 ← Array.update sums e a3
    ok (cont (iter1, sent1, a4))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::hand]: loop 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.hand_loop1
  (call : check.Call) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Bool) (i : Std.Usize) (lanes1 : Std.Usize)
  (sent : alloc.vec.Vec zq.Zq) (xi : alloc.vec.Vec zq.Zq) (t : code.Table)
  (t1 : code.Table) (values : alloc.vec.Vec (Array zq.Zq 31#usize))
  (tags : alloc.vec.Vec (Array zq.Zq 31#usize))
  (sums : Array (Array zq.Zq 31#usize) 2#usize) :
  Result ((alloc.vec.Vec zq.Zq) × (Array (Array zq.Zq 31#usize) 2#usize))
  := do
  loop
    (fun (iter1, sent1, sums1) => check.Session.hand_loop1.body call v i lanes1
      xi t t1 values tags iter1 sent1 sums1)
    (iter, sent, sums)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::hand]: loop body 2:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.hand_loop2.body
  (call : check.Call) (v : alloc.vec.Vec Bool) (i : Std.Usize)
  (lanes1 : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec columns.Fresh) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    columns.Fresh)) (alloc.vec.Vec columns.Fresh))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some e =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        columns.Fresh) v1 k
    let i1 ←
      session.Plan.cover { opened := v, groups := i, lanes := lanes1 }
        call.group e
    let t ← code.Table.erase f.values i1
    let v2 := index_mut_back { f with values := t }
    let (f1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        columns.Fresh) v2 k
    let i2 ←
      session.Plan.cover { opened := v, groups := i, lanes := lanes1 }
        call.group e
    let t1 ← code.Table.erase f1.tags i2
    let v3 := index_mut_back1 { f1 with tags := t1 }
    ok (cont (iter1, v3))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::hand]: loop 2:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.hand_loop2
  (call : check.Call) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Bool) (i : Std.Usize) (lanes1 : Std.Usize)
  (v1 : alloc.vec.Vec columns.Fresh) (k : Std.Usize) :
  Result (alloc.vec.Vec columns.Fresh)
  := do
  loop
    (fun (iter1, v2) => check.Session.hand_loop2.body call v i lanes1 k iter1
      v2)
    (iter, v1)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::hand]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Session.hand
  (self : session.Session) (loaded : store.Loaded) (call : check.Call)
  (lasting : Slice (Array zq.Zq 31#usize)) (k : Std.Usize)
  (sent : alloc.vec.Vec zq.Zq) (out : alloc.vec.Vec Std.U8) :
  Result (session.Session × (alloc.vec.Vec Std.U8))
  := do
  let v ← session.Session.others self
  let other ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
  let partner ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.pairs.set other
  let weight ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq)
      self.weights self.pairs.place
  let (v1, sent1) ←
    check.Session.hand_loop0 call { start := 0#usize, «end» := 2#usize }
      self.plan.opened self.plan.groups self.plan.lanes self.fresh k sent
  let s := alloc.vec.Vec.deref sent1
  ct.open_slice zq.Zq.Insts.CoreMarkerCopy s
  let i ← pairs.Pairs.party self.pairs
  let s1 := alloc.vec.Vec.deref sent1
  let xi ← check.second call.context i partner s1 self.plan.lanes
  let fresh ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice columns.Fresh)
      v1 k
  let v2 ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 31#usize
      zq.Zq.Insts.CoreCloneClone) lasting
  let values ← check.Call.with_fresh call v2 fresh.values
  let (p, _) ← store.Loaded.toward loaded partner
  let tags ← check.Call.over_lasting call weight p.tags
  let tags1 ← check.Call.with_fresh call tags fresh.tags
  let a := Array.repeat 31#usize zq.Zq.ZERO
  let sums := Array.repeat 2#usize a
  let (sent2, sums1) ←
    check.Session.hand_loop1 call { start := 0#usize, «end» := 2#usize }
      self.plan.opened self.plan.groups self.plan.lanes sent1 xi fresh.values
      fresh.tags values tags1 sums
  let i1 ← check.bytes self.plan.lanes
  let message := alloc.vec.Vec.with_capacity Std.U8 i1
  let s2 := alloc.vec.Vec.deref sent2
  let message1 ← zq.pack s2 message
  let s3 ← lift (Array.to_slice call.context)
  let i2 ← pairs.Pairs.party self.pairs
  let s4 ← lift (Array.to_slice sums1)
  let a1 ← columns.hash s3 i2 partner s4
  let s5 ← lift (Array.to_slice a1)
  let message2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1 s5
  let s6 ← lift (Array.to_slice call.context)
  let s7 := alloc.vec.Vec.deref message2
  let out1 ← pairs.Pairs.hand self.pairs other check.STEP s6 s7 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      31#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes))
      values
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      31#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes))
      tags1
  let v3 ←
    check.Session.hand_loop2 call { start := 0#usize, «end» := 2#usize }
      self.plan.opened self.plan.groups self.plan.lanes v1 k
  ok ({ self with fresh := v3 }, out1)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::check]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.check_loop.body
  (s : store.Store) (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (t : code.Table) (i : Std.U32) (b : Bool)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (l : ext.Load)
  (group : Std.Usize) (call : check.Call)
  (beta : alloc.vec.Vec (alloc.vec.Vec zq.Zq))
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (others : alloc.vec.Vec Std.Usize)
  (lasting : alloc.vec.Vec (Array zq.Zq 31#usize))
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Session ×
    (alloc.vec.Vec Std.U8)) (session.Session × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some k =>
    let s2 := alloc.vec.Vec.deref beta
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) keyed
    let s3 := alloc.vec.Vec.deref v
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let sent ← check.Session.omega self s2 s3 i1 group
    let s4 := alloc.vec.Vec.deref lasting
    let (self1, out1) ←
      check.Session.hand self
        {
          store := s,
          hat := s1,
          rows := t,
          marks := i,
          owed := b,
          keys := z,
          load := l
        } call s4 k sent out
    ok (cont (iter1, self1, out1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::check]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.check_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (s : store.Store) (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (t : code.Table) (i : Std.U32) (b : Bool)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (l : ext.Load)
  (group : Std.Usize) (call : check.Call)
  (beta : alloc.vec.Vec (alloc.vec.Vec zq.Zq))
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (others : alloc.vec.Vec Std.Usize)
  (lasting : alloc.vec.Vec (Array zq.Zq 31#usize)) (out : alloc.vec.Vec Std.U8)
  :
  Result (session.Session × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, out1) => check.Session.check_loop.body s s1 t i b z l
      group call beta keyed others lasting iter1 self1 out1)
    (iter, self, out)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::check]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Session.check
  (self : session.Session) (loaded : store.Loaded) (group : Std.Usize)
  (claims1 : Slice check.Claim) (vw : Array Std.U8 64#usize) :
  Result ((core.result.Result (check.Call × (alloc.vec.Vec Std.U8))
    error.Abort) × session.Session)
  := do
  let b ← session.Session.ready self
  let b1 ← if b
           then check.Session.unspent self group
           else ok false
  let r ← error.check error.Abort.State b1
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
      let r2 ← core.option.Option.ok_or o error.Abort.State
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 ← 1#u64 <<< group
        let i2 ← lift (self.spent ||| i1)
        let (call, beta, keyed) ←
          check.Session.call { self with spent := i2 } group val claims1
        let others ← session.Session.others { self with spent := i2 }
        let weight ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq)
            self.weights self.pairs.place
        let lasting ← check.Call.over_lasting call weight loaded.rows
        let i3 := alloc.vec.Vec.len others
        let (self1, out) ←
          check.Session.check_loop { start := 0#usize, «end» := i3 }
            { self with spent := i2 } loaded.store loaded.hat loaded.rows
            loaded.marks loaded.owed loaded.keys loaded.load group call beta
            keyed others lasting (alloc.vec.Vec.new Std.U8)
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
            (Array.Insts.ZeroizeZeroize 31#usize (zeroize.Zeroize.Blanket
            zq.Zq.Insts.ZeroizeDefaultIsZeroes)) lasting
        let s := alloc.vec.Vec.deref out
        ct.open_slice core.marker.CopyU8 s
        ok (core.result.Result.Ok (call, out), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (check.Call × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            error.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (check.Call × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (check.Call × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::covers]: loop body 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.covers_loop0_loop0.body
  (e : Std.Usize) (row : Array zq.Zq 31#usize)
  (iter : core.ops.range.Range Std.Usize)
  (data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some c =>
    let z ← Array.index_usize row c
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) data
    let i ← 2#usize * c
    let i1 ← i + e
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) v
        i1
    let v1 := index_mut_back z
    let data1 := deref_mut_back v1
    ok (cont (iter1, data1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::covers]: loop 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.covers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (e : Std.Usize)
  (row : Array zq.Zq 31#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, data1) => check.Session.covers_loop0_loop0.body e row iter1
      data1)
    (iter, data)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::covers]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.covers_loop0.body
  (self : session.Session) (k : Std.Usize) (group : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))) (session.Session ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, data))
  | some e =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice columns.Keys)
        self.keys k
    let i ← session.Plan.cover self.plan group e
    let row ← code.Table.row k1.keys i
    let data1 ←
      check.Session.covers_loop0_loop0
        { start := 0#usize, «end» := params.COLUMNS } data e row
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) row
    ok (cont (iter1, data1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::covers]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.covers_loop0
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (k : Std.Usize) (group : Std.Usize)
  (data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (session.Session × (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  loop
    (fun (iter1, data1) => check.Session.covers_loop0.body self k group iter1
      data1)
    (iter, data)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::covers]: loop body 2:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.covers_loop1.body
  (self : session.Session) (loaded : store.Loaded) (k : Std.Usize)
  (differences : Slice zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (keys : columns.Keys) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × columns.Keys)
    columns.Keys)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some e =>
    let v ← session.Session.partners self
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let (_, verifier) ← store.Loaded.toward loaded i
    let i1 ← params.GAPS
    let i2 ← i1 * e
    let i3 ← e + 1#usize
    let i4 ← params.GAPS
    let i5 ← i4 * i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        zq.Zq) differences { start := i2, «end» := i5 }
    let keys1 ← columns.Verifier.take_cover verifier keys e s
    ok (cont (iter1, keys1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::covers]: loop 2:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.covers_loop1
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (loaded : store.Loaded) (k : Std.Usize) (differences : Slice zq.Zq)
  (keys : columns.Keys) :
  Result columns.Keys
  := do
  loop
    (fun (iter1, keys1) => check.Session.covers_loop1.body self loaded k
      differences iter1 keys1)
    (iter, keys)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::covers]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Session.covers
  (self : session.Session) (loaded : store.Loaded) (k : Std.Usize)
  (group : Std.Usize) (differences : Slice zq.Zq) :
  Result columns.Keys
  := do
  let i ← 2#usize * params.COLUMNS
  let v ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i
  let data ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let (self1, data1) ←
    check.Session.covers_loop0 { start := 0#usize, «end» := 2#usize } self k
      group data
  check.Session.covers_loop1 { start := 0#usize, «end» := 2#usize } self1
    loaded k differences { keys := { rows := 2#usize, data := data1 } }

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::opened]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Session.opened
  (self : session.Session) (loaded : store.Loaded) (call : check.Call)
  (k : Std.Usize) (sent : Slice zq.Zq) (hash : Slice Std.U8) :
  Result Std.U64
  := do
  let v ← session.Session.others self
  let other ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
  let own ← pairs.Pairs.party self.pairs
  let partner ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.pairs.set other
  let i ← params.GAPS
  let i1 ← 2#usize * i
  let cut ← self.plan.lanes + i1
  let (_, verifier) ← store.Loaded.toward loaded partner
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      zq.Zq) sent { «end» := cut }
  let xi ← check.second call.context partner own s self.plan.lanes
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      zq.Zq) sent { start := self.plan.lanes, «end» := cut }
  let covers ← check.Session.covers self loaded k call.group s1
  let z ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq)
      self.weights other
  let keys ← check.Call.over_lasting call z verifier.keys
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice columns.Keys)
      self.keys k
  let keys1 ← check.Call.with_fresh call keys k1.keys
  let s2 := alloc.vec.Vec.deref xi
  let s3 := alloc.vec.Vec.deref keys1
  let due ← check.expected verifier covers s2 sent s3
  let s4 ← lift (Array.to_slice call.context)
  let s5 ← lift (Array.to_slice due)
  let a ← columns.hash s4 partner own s5
  let failed ← columns.differ a hash
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      31#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes))
      keys1
  ok failed

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::forget]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.forget_loop.body
  (k : Std.Usize) (group : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : session.Session) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Session)
    session.Session)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some e =>
    let (k1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        columns.Keys) self.keys k
    let i ← session.Plan.cover self.plan group e
    let t ← code.Table.erase k1.keys i
    let v := index_mut_back { keys := t }
    ok (cont (iter1, { self with keys := v }))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::forget]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.forget_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (k : Std.Usize) (group : Std.Usize) :
  Result session.Session
  := do
  loop
    (fun (iter1, self1) => check.Session.forget_loop.body k group iter1 self1)
    (iter, self)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::forget]:
    Source: 'glaze/lasting/src/check.rs' -/
@[reducible]
def _root_.glaze_lasting.check.Session.forget
  (self : session.Session) (k : Std.Usize) (group : Std.Usize) :
  Result session.Session
  := do
  check.Session.forget_loop { start := 0#usize, «end» := 2#usize } self k group

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::test]: loop body 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.test_loop0_loop0.body
  (messages : alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) sums
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) v l
    let (v1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) messages k
    let z1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v1 l
    let z2 ← zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z z1
    let v2 := index_mut_back z2
    let sums1 := deref_mut_back v2
    ok (cont (iter1, sums1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::test]: loop 1:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.test_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
  (sums : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (k : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, sums1) => check.Session.test_loop0_loop0.body messages k iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::test]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.test_loop0.body
  (loaded : store.Loaded) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec code.Grouped) (v1 : alloc.vec.Vec code.Table)
  (i1 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (lanes1 : Std.Usize)
  (messages : alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (any : moulin_core.secret.Secret (Array Std.U64 1#usize))
  (failed : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Session ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (Array Std.U64 1#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))) (session.Session ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (Array Std.U64 1#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums, any, failed))
  | some k =>
    let (v2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) messages k
    let s2 := alloc.vec.Vec.deref v2
    let (_, v3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) messages k
    let s3 := alloc.vec.Vec.deref v3
    let i2 ←
      check.Session.opened self loaded
        {
          group := i,
          context := a,
          lasting := v,
          fresh := v1,
          first := i1,
          own := s,
          «class» := s1
        } k s2 s3
    let (v4, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) failed
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v4 k
    let v5 := index_mut_back i2
    let failed1 := deref_mut_back v5
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) failed1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v6 k
    let (a1, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 1#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) any
    let i4 ← Array.index_usize a1 0#usize
    let i5 ← lift (i4 ||| i3)
    let a2 ← Array.update a1 0#usize i5
    let sums1 ←
      check.Session.test_loop0_loop0 { start := 0#usize, «end» := lanes1 }
        messages sums k
    let self1 ← check.Session.forget self k i
    let s4 := deref_mut_back1 a2
    ok (cont (iter1, self1, sums1, s4, failed1))

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::test]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.test_loop0
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (loaded : store.Loaded) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec code.Grouped) (v1 : alloc.vec.Vec code.Table)
  (i1 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (lanes1 : Std.Usize)
  (messages : alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
  (sums : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (any : moulin_core.secret.Secret (Array Std.U64 1#usize))
  (failed : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (session.Session × (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) ×
    (moulin_core.secret.Secret (Array Std.U64 1#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, self1, sums1, any1, failed1) => check.Session.test_loop0.body
      loaded i a v v1 i1 s s1 lanes1 messages iter1 self1 sums1 any1 failed1)
    (iter, self, sums, any, failed)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::test]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Session.test
  (self : session.Session) (loaded : store.Loaded) (call : check.Call)
  (messages : Slice Std.U8) :
  Result ((core.result.Result (check.Tested × store.Write) error.Abort) ×
    session.Session × store.Loaded)
  := do
  let r ← session.Session.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let partners ← session.Session.partners self
    let i ← check.bytes self.plan.lanes
    let i1 ← check.count self.plan.lanes
    let r1 ← session.Session.read self check.STEP call.context messages i i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) call.own
      let s := alloc.vec.Vec.deref v
      let v1 ← alloc.slice.Slice.to_vec zq.Zq.Insts.CoreCloneClone s
      let sums ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) v1
      let any ←
        moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
          1#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
          (Array.make 1#usize [ 0#u64 ])
      let i2 := alloc.vec.Vec.len partners
      let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
      let failed ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) v2
      let i3 := alloc.vec.Vec.len partners
      let (self1, sums1, any1, failed1) ←
        check.Session.test_loop0 { start := 0#usize, «end» := i3 } self loaded
          call.group call.context call.lasting call.fresh call.first 
          call.own call.class self.plan.lanes val sums any failed
      let s1 := alloc.vec.Vec.deref partners
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) failed1
      let s2 := alloc.vec.Vec.deref v3
      let (w, loaded1) ← store.Loaded.mark loaded s1 s2
      ok (core.result.Result.Ok
        ({ sums := sums1, «class» := call.class, failed := any1 }, w), self1,
        loaded1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (check.Tested × store.Write) (core.convert.FromSame error.Abort)
          residual
      ok (r2, self, loaded)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (check.Tested × store.Write) (core.convert.FromSame error.Abort)
        residual
    ok (r1, self, loaded)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::accept]: loop body 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.check.Session.accept_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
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
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v l
    let lw ← zq.Zq.centred z
    let i ← moulin_mpc.ring.int192.I192.above lw bound
    let over1 ← lift («over» ||| i)
    let f ← draws.mod_p lw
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

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::accept]: loop 0:
    Source: 'glaze/lasting/src/check.rs' -/
@[rust_loop]
def _root_.glaze_lasting.check.Session.accept_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (bound : moulin_mpc.ring.int192.I192) («over» : Std.U64) (off : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, over1, off1) => check.Session.accept_loop.body s s1 bound
      iter1 over1 off1)
    (iter, «over», off)

/-- [glaze_lasting::check::{glaze_lasting::session::Session}::accept]:
    Source: 'glaze/lasting/src/check.rs' -/
def _root_.glaze_lasting.check.Session.accept
  (self : session.Session) (loaded : store.Loaded) (tested : check.Tested) :
  Result (core.result.Result Unit error.Abort)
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
    let i1 ← pairs.Pairs.len self.pairs
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 - 1#u64
    let i4 ← params.LANE_BOUND
    let bound ← moulin_mpc.ring.int192.I192.mul_u64 i4 i3
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) tested.sums
    let i5 := alloc.vec.Vec.len v
    let («over», off) ←
      check.Session.accept_loop { start := 0#usize, «end» := i5 } tested.sums
        tested.class bound 0#u64 0#u64
    let r1 ← error.check error.Abort.LaneBound («over» = 0#u64)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      error.check error.Abort.LaneClass (off = 0#u64)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame error.Abort) residual

end glaze_lasting
