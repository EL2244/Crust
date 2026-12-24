-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesInner.Types
import Rust.GlazeSamplesInner.Funs.Inner
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::samples::add_to]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.add_to_loop.body
  (dithers : Slice moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize)
  (numbers : Slice moulin_mpc.ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_mpc.ring.int192.I192)) (Slice moulin_mpc.ring.int192.I192))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some v =>
    let i ← Slice.index_usize numbers v
    let i1 ← Slice.index_usize dithers v
    let i2 ← moulin_mpc.ring.int192.I192.add i i1
    let s ← Slice.update numbers v i2
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::samples::add_to]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.add_to_loop
  (iter : core.ops.range.Range Std.Usize)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (dithers : Slice moulin_mpc.ring.int192.I192) :
  Result (Slice moulin_mpc.ring.int192.I192)
  := do
  loop
    (fun (iter1, numbers1) => samples.add_to_loop.body dithers iter1 numbers1)
    (iter, numbers)

/-- [glaze_lasting_samples::samples::add_to]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.add_to
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (dithers : Slice moulin_mpc.ring.int192.I192) :
  Result (Slice moulin_mpc.ring.int192.I192)
  := do
  let i := Slice.len numbers
  samples.add_to_loop { start := 0#usize, «end» := i } numbers dithers

/-- [glaze_lasting_samples::samples::dithered]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.dithered_loop.body
  (draws : glaze_lasting.draws.Draws) («name» : Str) (verifier : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (numbers : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some c =>
    let i ← params.COLUMNS * verifier
    let i1 ← i + c
    let c1 ← params.DITHER
    let dithers ← glaze_lasting.draws.Draws.chain draws «name» i1 c1 count
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) numbers
    let i2 ← c * count
    let i3 ← c + 1#usize
    let i4 ← i3 * count
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_mpc.ring.int192.I192) v { start := i2, «end» := i4 }
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) dithers
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← samples.add_to s s1
    let v2 := index_mut_back s2
    let numbers1 := deref_mut_back v2
    ok (cont (iter1, numbers1))

/-- [glaze_lasting_samples::samples::dithered]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.dithered_loop
  (iter : core.ops.range.Range Std.Usize) (draws : glaze_lasting.draws.Draws)
  («name» : Str) (verifier : Std.Usize)
  (numbers : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, numbers1) => samples.dithered_loop.body draws «name» verifier
      count iter1 numbers1)
    (iter, numbers)

/-- [glaze_lasting_samples::samples::dithered]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.dithered
  (long : Slice Std.I32) (vectors : inner.Vectors) (parts : Slice inner.Part)
  (draws : glaze_lasting.draws.Draws) («name» : Str) (verifier : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let numbers ← inner.inner vectors parts long
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) numbers
  let i := alloc.vec.Vec.len v
  let count ← i / params.COLUMNS
  samples.dithered_loop { start := 0#usize, «end» := params.COLUMNS } draws
    «name» verifier numbers count

/-- [glaze_lasting_samples::samples::tags]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.tags
  {M : Type} (wideModulusInst : wide.Modulus M) (long : Slice Std.I32)
  (vectors : inner.Vectors) (parts : Slice inner.Part)
  (rests : Slice moulin_mpc.ring.int192.I192)
  (draws : glaze_lasting.draws.Draws) («name» : Str) (verifier : Std.Usize) :
  Result (samples.Counters × (samples.Table M))
  := do
  let s ← samples.dithered long vectors parts draws «name» verifier
  let (v, _) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s
  let (s1, _) ← lift (alloc.vec.Vec.deref_mut v)
  let (p, _) ← samples.rounded wideModulusInst s1 rests
  ok p

/-- [glaze_lasting_samples::samples::keys]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.keys
  {M : Type} (wideModulusInst : wide.Modulus M) (digits : Slice Std.I32)
  (long : Slice Std.I32) (vectors : inner.Vectors) (parts : Slice inner.Part)
  (samples1 : Slice moulin_mpc.ring.int192.I192) (counters : samples.Counters)
  :
  Result (samples.Table M)
  := do
  let s ← inner.inner vectors parts long
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v
  samples.keyed wideModulusInst digits s1 samples1 counters

/-- [glaze_lasting_samples::samples::digit_k]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.digit_k_loop.body
  (digits : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (out : Array moulin_core.field.Fp 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    moulin_core.field.Fp 5#usize)) (Array moulin_core.field.Fp 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c / 4#usize
    let f ← Array.index_usize out i
    let i1 ← Slice.index_usize digits c
    let i2 ← lift (IScalar.cast .I64 i1)
    let f1 ←
      moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.small i2
    let i3 ← c % 4#usize
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← params.STEP * i4
    let i6 ← 1#i64 <<< i5
    let f2 ←
      moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.small i6
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let i7 ← c / 4#usize
    let a ← Array.update out i7 f4
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::samples::digit_k]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.digit_k_loop
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.I32)
  (out : Array moulin_core.field.Fp 5#usize) :
  Result (Array moulin_core.field.Fp 5#usize)
  := do
  loop
    (fun (iter1, out1) => samples.digit_k_loop.body digits iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::samples::digit_k]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.digit_k (digits : Slice Std.I32) : Result field.K := do
  let out := Array.repeat 5#usize moulin_core.field.Fp.ZERO
  let out1 ←
    samples.digit_k_loop { start := 0#usize, «end» := params.COLUMNS } digits
      out
  ok out1

end glaze_lasting_samples
