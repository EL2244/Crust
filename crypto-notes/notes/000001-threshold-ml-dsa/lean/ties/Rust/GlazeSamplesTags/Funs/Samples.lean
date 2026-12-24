-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesTags.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::samples::centre]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.centre
  {M : Type} (wideModulusInst : wide.Modulus M)
  (sample : moulin_mpc.ring.int192.I192) :
  Result moulin_mpc.ring.int192.I192
  := do
  let i ← wideModulusInst.CUT
  let i1 ← moulin_mpc.ring.int192.I192.shl sample i
  let i2 ← wideModulusInst.CUT
  let i3 ← i2 - 1#u32
  let i4 ← moulin_mpc.ring.int192.I192.pow2 i3
  moulin_mpc.ring.int192.I192.add i1 i4

/-- [glaze_lasting_samples::samples::commit::{impl core::ops::function::Fn<(), moulin_core::secret::Secret<alloc::vec::Vec<moulin_mpc::ring::int192::I192>>> for glaze_lasting_samples::samples::commit::{closure}<'_0, M>}::call]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.commit.closure.Insts.CoreOpsFunctionFnTupleSecretVecI192.call
  {M : Type} (wideModulusInst : wide.Modulus M) (c : samples.commit.closure M)
  (_ : Unit) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let i := Slice.len c
  let v ←
    alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
      moulin_mpc.ring.int192.I192.ZERO i
  moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
    moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v

/-- [glaze_lasting_samples::samples::commit]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.commit_loop.body
  {M : Type} (wideModulusInst : wide.Modulus M)
  (own : Slice moulin_mpc.ring.int192.I192) (values : Slice M)
  (noise : Slice moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
    ((moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, s1))
  | some v =>
    let i ← Slice.index_usize own v
    let t ← Slice.index_usize values v
    let i1 ← wideModulusInst.lifted t
    let i2 ← moulin_mpc.ring.int192.I192.add i i1
    let i3 ← Slice.index_usize noise v
    let i4 ← moulin_mpc.ring.int192.I192.add i2 i3
    let whole ← wide.reduce i4
    let i5 ← wideModulusInst.CUT
    let i6 ← moulin_mpc.ring.int192.I192.shr whole i5
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 v
    let v2 := index_mut_back i6
    let s2 := deref_mut_back v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s2
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v3 v
    let i8 ← samples.centre wideModulusInst i7
    let i9 ← moulin_mpc.ring.int192.I192.sub whole i8
    let (v4, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v4 v
    let v5 := index_mut_back1 i9
    let s3 := deref_mut_back1 v5
    ok (cont (iter1, s2, s3))

/-- [glaze_lasting_samples::samples::commit]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.commit_loop
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize)
  (own : Slice moulin_mpc.ring.int192.I192) (values : Slice M)
  (noise : Slice moulin_mpc.ring.int192.I192)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)))
  := do
  loop
    (fun (iter1, s2, s3) => samples.commit_loop.body wideModulusInst own values
      noise iter1 s2 s3)
    (iter, s, s1)

/-- [glaze_lasting_samples::samples::commit]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.commit
  {M : Type} (wideModulusInst : wide.Modulus M)
  (own : Slice moulin_mpc.ring.int192.I192) (values : Slice M)
  (noise : Slice moulin_mpc.ring.int192.I192) :
  Result samples.Sent
  := do
  let s ←
    samples.commit.closure.Insts.CoreOpsFunctionFnTupleSecretVecI192.call
      wideModulusInst values ()
  let s1 ←
    samples.commit.closure.Insts.CoreOpsFunctionFnTupleSecretVecI192.call
      wideModulusInst values ()
  let i := Slice.len values
  let (s2, s3) ←
    samples.commit_loop wideModulusInst { start := 0#usize, «end» := i } own
      values noise s s1
  ok { samples := s2, rests := s3 }

/-- [glaze_lasting_samples::samples::commit::{impl core::ops::function::FnMut<(), moulin_core::secret::Secret<alloc::vec::Vec<moulin_mpc::ring::int192::I192>>> for glaze_lasting_samples::samples::commit::{closure}<'_0, M>}::call_mut]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.commit.closure.Insts.CoreOpsFunctionFnMutTupleSecretVecI192.call_mut
  {M : Type} (wideModulusInst : wide.Modulus M)
  (state : samples.commit.closure M) (_ : Unit) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)) × (samples.commit.closure M))
  := do
  let s ←
    samples.commit.closure.Insts.CoreOpsFunctionFnTupleSecretVecI192.call
      wideModulusInst state ()
  ok (s, state)

/-- [glaze_lasting_samples::samples::commit::{impl core::ops::function::FnOnce<(), moulin_core::secret::Secret<alloc::vec::Vec<moulin_mpc::ring::int192::I192>>> for glaze_lasting_samples::samples::commit::{closure}<'_0, M>}::call_once]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.commit.closure.Insts.CoreOpsFunctionFnOnceTupleSecretVecI192.call_once
  {M : Type} (wideModulusInst : wide.Modulus M) (c : samples.commit.closure M)
  (_ : Unit) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let (s, _) ←
    samples.commit.closure.Insts.CoreOpsFunctionFnMutTupleSecretVecI192.call_mut
      wideModulusInst c ()
  ok s

/-- Trait implementation: [glaze_lasting_samples::samples::commit::{impl core::ops::function::FnOnce<(), moulin_core::secret::Secret<alloc::vec::Vec<moulin_mpc::ring::int192::I192>>> for glaze_lasting_samples::samples::commit::{closure}<'_0, M>}]
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.samples.commit.closure.Insts.CoreOpsFunctionFnOnceTupleSecretVecI192 {M :
  Type} (wideModulusInst : wide.Modulus M) : core.ops.function.FnOnce
  (samples.commit.closure M) Unit (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) := {
  call_once :=
    samples.commit.closure.Insts.CoreOpsFunctionFnOnceTupleSecretVecI192.call_once
    wideModulusInst
}

/-- Trait implementation: [glaze_lasting_samples::samples::commit::{impl core::ops::function::FnMut<(), moulin_core::secret::Secret<alloc::vec::Vec<moulin_mpc::ring::int192::I192>>> for glaze_lasting_samples::samples::commit::{closure}<'_0, M>}]
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.samples.commit.closure.Insts.CoreOpsFunctionFnMutTupleSecretVecI192 {M :
  Type} (wideModulusInst : wide.Modulus M) : core.ops.function.FnMut
  (samples.commit.closure M) Unit (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) := {
  FnOnceInst :=
    samples.commit.closure.Insts.CoreOpsFunctionFnOnceTupleSecretVecI192
    wideModulusInst
  call_mut :=
    samples.commit.closure.Insts.CoreOpsFunctionFnMutTupleSecretVecI192.call_mut
    wideModulusInst
}

/-- Trait implementation: [glaze_lasting_samples::samples::commit::{impl core::ops::function::Fn<(), moulin_core::secret::Secret<alloc::vec::Vec<moulin_mpc::ring::int192::I192>>> for glaze_lasting_samples::samples::commit::{closure}<'_0, M>}]
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.samples.commit.closure.Insts.CoreOpsFunctionFnTupleSecretVecI192 {M : Type}
  (wideModulusInst : wide.Modulus M) : core.ops.function.Fn
  (samples.commit.closure M) Unit (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) := {
  FnMutInst :=
    samples.commit.closure.Insts.CoreOpsFunctionFnMutTupleSecretVecI192
    wideModulusInst
  call := samples.commit.closure.Insts.CoreOpsFunctionFnTupleSecretVecI192.call
    wideModulusInst
}

/-- [glaze_lasting_samples::samples::bytes]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.bytes
  {M : Type} (wideModulusInst : wide.Modulus M) (count : Std.Usize) :
  Result Std.Usize
  := do
  let i ← wideModulusInst.BITS
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← count * i1
  core.num.Usize.div_ceil i2 8#usize

/-- [glaze_lasting_samples::samples::width]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.width
  {M : Type} (wideModulusInst : wide.Modulus M) (w : Std.U32) :
  Result Std.U32
  := do
  let i ← 64#u32 * w
  let i1 ← wideModulusInst.BITS
  let i2 ← i1 - i
  if i2 < 64#u32
  then let i3 ← 64#u32 * w
       let i4 ← wideModulusInst.BITS
       i4 - i3
  else ok 64#u32

/-- [glaze_lasting_samples::samples::pack]: loop body 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.pack_loop0_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M)
  (samples1 : Slice moulin_mpc.ring.int192.I192) (v : Std.Usize)
  (iter : core.ops.range.Range Std.U32) (out : alloc.vec.Vec Std.U8)
  (held : Std.U128) (bits : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec Std.U8)
    × Std.U128 × Std.U32) ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (out, held, bits))
  | some w =>
    let i ← lift (UScalar.cast .Usize w)
    let i1 ← Slice.index_usize samples1 v
    let i2 ← Array.index_usize i1 i
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← i3 <<< bits
    let held1 ← lift (held ||| i4)
    let i5 ← samples.width wideModulusInst w
    let bits1 ← bits + i5
    if bits1 >= 64#u32
    then
      let i6 ← lift (UScalar.cast .U64 held1)
      let a ← lift (core.num.U64.to_le_bytes i6)
      let s ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      let held2 ← held1 >>> 64#i32
      let bits2 ← bits1 - 64#u32
      ok (cont (iter1, out1, held2, bits2))
    else ok (cont (iter1, out, held1, bits1))

/-- [glaze_lasting_samples::samples::pack]: loop 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.pack_loop0_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.U32)
  (samples1 : Slice moulin_mpc.ring.int192.I192) (out : alloc.vec.Vec Std.U8)
  (held : Std.U128) (bits : Std.U32) (v : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
  := do
  loop
    (fun (iter1, out1, held1, bits1) => samples.pack_loop0_loop0.body
      wideModulusInst samples1 v iter1 out1 held1 bits1)
    (iter, out, held, bits)

/-- [glaze_lasting_samples::samples::pack]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.pack_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M)
  (samples1 : Slice moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (held : Std.U128) (bits : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U128 × Std.U32) ((alloc.vec.Vec Std.U8) × Std.U128 ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held, bits))
  | some v =>
    let i ← wideModulusInst.BITS
    let i1 ← core.num.U32.div_ceil i 64#u32
    let (out1, held1, bits1) ←
      samples.pack_loop0_loop0 wideModulusInst { start := 0#u32, «end» := i1 }
        samples1 out held bits v
    ok (cont (iter1, out1, held1, bits1))

/-- [glaze_lasting_samples::samples::pack]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.pack_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize)
  (samples1 : Slice moulin_mpc.ring.int192.I192) (out : alloc.vec.Vec Std.U8)
  (held : Std.U128) (bits : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
  := do
  loop
    (fun (iter1, out1, held1, bits1) => samples.pack_loop0.body wideModulusInst
      samples1 iter1 out1 held1 bits1)
    (iter, out, held, bits)

/-- [glaze_lasting_samples::samples::pack]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.pack
  {M : Type} (wideModulusInst : wide.Modulus M)
  (samples1 : Slice moulin_mpc.ring.int192.I192) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len samples1
  let i1 ← samples.bytes wideModulusInst i
  let out1 ← alloc.vec.Vec.reserve Global out i1
  let i2 := Slice.len samples1
  let (out2, held, bits) ←
    samples.pack_loop0 wideModulusInst { start := 0#usize, «end» := i2 }
      samples1 out1 0#u128 0#u32
  let a ← lift (core.num.U128.to_le_bytes held)
  let i3 ← core.num.U32.div_ceil bits 8#u32
  let i4 ← lift (UScalar.cast .Usize i3)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := i4 }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s

/-- [glaze_lasting_samples::samples::unpack]: loop body 2:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.unpack_loop0_loop0_loop0.body
  (bytes : Slice Std.U8) (size : Std.U32) (held : Std.U128) (bits : Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.U32 × Std.Usize) (Std.U128 × Std.U32 ×
    Std.Usize))
  := do
  if bits < size
  then
    let i ← Slice.index_usize bytes «at»
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← i1 <<< bits
    let held1 ← lift (held ||| i2)
    let bits1 ← bits + 8#u32
    let at1 ← «at» + 1#usize
    ok (cont (held1, bits1, at1))
  else ok (done (held, bits, «at»))

/-- [glaze_lasting_samples::samples::unpack]: loop 2:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.unpack_loop0_loop0_loop0
  (bytes : Slice Std.U8) (held : Std.U128) (bits : Std.U32) («at» : Std.Usize)
  (size : Std.U32) :
  Result (Std.U128 × Std.U32 × Std.Usize)
  := do
  loop
    (fun (held1, bits1, at1) => samples.unpack_loop0_loop0_loop0.body bytes
      size held1 bits1 at1)
    (held, bits, «at»)

/-- [glaze_lasting_samples::samples::unpack]: loop body 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.unpack_loop0_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M) (bytes : Slice Std.U8)
  (v : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192) (held : Std.U128)
  (bits : Std.U32) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    moulin_mpc.ring.int192.I192) × Std.U128 × Std.U32 × Std.Usize)
    ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × Std.U128 × Std.U32 ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (out, held, bits, «at»))
  | some w =>
    let size ← samples.width wideModulusInst w
    let (held1, bits1, at1) ←
      samples.unpack_loop0_loop0_loop0 bytes held bits «at» size
    let i ← 1#u128 <<< size
    let i1 ← i - 1#u128
    let i2 ← lift (held1 &&& i1)
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) out v
    let i4 ← lift (UScalar.cast .Usize w)
    let i5 ← lift (UScalar.cast .U64 i2)
    let a ← Array.update i3 i4 i5
    let held2 ← held1 >>> size
    let bits2 ← bits1 - size
    let v1 := index_mut_back a
    ok (cont (iter1, v1, held2, bits2, at1))

/-- [glaze_lasting_samples::samples::unpack]: loop 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.unpack_loop0_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.U32) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192) (held : Std.U128)
  (bits : Std.U32) («at» : Std.Usize) (v : Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × Std.U128 × Std.U32 ×
    Std.Usize)
  := do
  loop
    (fun (iter1, out1, held1, bits1, at1) => samples.unpack_loop0_loop0.body
      wideModulusInst bytes v iter1 out1 held1 bits1 at1)
    (iter, out, held, bits, «at»)

/-- [glaze_lasting_samples::samples::unpack]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.unpack_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192) (held : Std.U128)
  (bits : Std.U32) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.ring.int192.I192) × Std.U128 × Std.U32 × Std.Usize)
    ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held))
  | some v =>
    let i ← wideModulusInst.BITS
    let i1 ← core.num.U32.div_ceil i 64#u32
    let (out1, held1, bits1, at1) ←
      samples.unpack_loop0_loop0 wideModulusInst
        { start := 0#u32, «end» := i1 } bytes out held bits «at» v
    ok (cont (iter1, out1, held1, bits1, at1))

/-- [glaze_lasting_samples::samples::unpack]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.unpack_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192) (held : Std.U128)
  (bits : Std.U32) («at» : Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × Std.U128)
  := do
  loop
    (fun (iter1, out1, held1, bits1, at1) => samples.unpack_loop0.body
      wideModulusInst bytes iter1 out1 held1 bits1 at1)
    (iter, out, held, bits, «at»)

/-- [glaze_lasting_samples::samples::unpack]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.unpack
  {M : Type} (wideModulusInst : wide.Modulus M) (bytes : Slice Std.U8)
  (count : Std.Usize) :
  Result (Option (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  := do
  let i := Slice.len bytes
  let i1 ← samples.bytes wideModulusInst count
  if i != i1
  then ok none
  else
    let out ←
      alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
        moulin_mpc.ring.int192.I192.ZERO count
    let (out1, held) ←
      samples.unpack_loop0 wideModulusInst { start := 0#usize, «end» := count }
        bytes out 0#u128 0#u32 0#usize
    if held = 0#u128
    then ok (some out1)
    else ok none

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Counters}::write]: loop body 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.Counters.write_loop0_loop0.body
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some bit =>
    let i ← bit % 8#usize
    let i1 ← 1#u8 <<< i
    let i2 ← bit / 8#usize
    let i3 ← first + i2
    let (i4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i3
    let i5 ← lift (i4 ||| i1)
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Counters}::write]: loop 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.Counters.write_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (first : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => samples.Counters.write_loop0_loop0.body first iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Counters}::write]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.Counters.write_loop0.body
  (v : alloc.vec.Vec Std.U8) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v x
    let i1 ← lift (UScalar.cast .Usize i)
    let «end» ← «at» + i1
    let i2 ← «end» / 8#usize
    let i3 ← first + i2
    let i4 ← i3 + 1#usize
    let out1 ← alloc.vec.Vec.resize core.clone.CloneU8 out i4 0#u8
    let out2 ←
      samples.Counters.write_loop0_loop0 { start := «at», «end» } out1 first
    let at1 ← «end» + 1#usize
    ok (cont (iter1, out2, at1))

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Counters}::write]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.Counters.write_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec Std.U8) (first : Std.Usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, at1) => samples.Counters.write_loop0.body v first iter1
      out1 at1)
    (iter, out, «at»)

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Counters}::write]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.Counters.write
  (self : samples.Counters) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let first := alloc.vec.Vec.len out
  let i := alloc.vec.Vec.len self
  samples.Counters.write_loop0 { start := 0#usize, «end» := i } self out first
    0#usize

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Counters}::read]: loop body 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.Counters.read_loop0_loop0.body
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len bytes
  let i1 ← 8#usize * i
  if «at» < i1
  then
    let i2 ← «at» / 8#usize
    let i3 ← Slice.index_usize bytes i2
    let i4 ← «at» % 8#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u8)
    if i6 = 1#u8
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done «at»)
  else ok (done «at»)

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Counters}::read]: loop 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.Counters.read_loop0_loop0
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.Usize := do
  loop
    (fun at1 => samples.Counters.read_loop0_loop0.body bytes at1)
    «at»

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Counters}::read]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.Counters.read_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec Std.U8)) (Option samples.Counters))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i ← «at» % 8#usize
    let filled : Bool ←
      if i = 0#usize
      then ok true
      else
        do
        let i1 ← «at» / 8#usize
        let i2 ← Slice.index_usize bytes i1
        let i3 ← «at» % 8#usize
        let i4 ← i2 >>> i3
        ok (i4 = 0#u8)
    let i1 ← core.num.Usize.div_ceil «at» 8#usize
    let i2 := Slice.len bytes
    if i1 = i2
    then if filled
         then ok (done (some out))
         else ok (done none)
    else ok (done none)
  | some _ =>
    let at1 ← samples.Counters.read_loop0_loop0 bytes «at»
    let i := Slice.len bytes
    let i1 ← 8#usize * i
    if at1 = i1
    then ok (done none)
    else
      let i2 ← at1 - «at»
      if i2 >= params.SHIFTS
      then ok (done none)
      else
        let i3 ← at1 - «at»
        let i4 ← lift (UScalar.cast .U8 i3)
        let out1 ← alloc.vec.Vec.push out i4
        let at2 ← at1 + 1#usize
        ok (cont (iter1, at2, out1))

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Counters}::read]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.Counters.read_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (Option samples.Counters)
  := do
  loop
    (fun (iter1, at1, out1) => samples.Counters.read_loop0.body bytes iter1 at1
      out1)
    (iter, «at», out)

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Counters}::read]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.Counters.read
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (Option samples.Counters)
  := do
  let i ← core.num.Usize.div_ceil count params.CHUNK
  let all ← params.COLUMNS * i
  let out := alloc.vec.Vec.with_capacity Std.U8 all
  samples.Counters.read_loop0 { start := 0#usize, «end» := all } bytes 0#usize
    out

/-- [glaze_lasting_samples::samples::shift]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.shift
  {M : Type} (wideModulusInst : wide.Modulus M) (counter : Std.U8) :
  Result moulin_mpc.ring.int192.I192
  := do
  let i ← core.num.Usize.ilog2 params.SHIFTS
  let i1 ← wideModulusInst.CELL
  let i2 ← moulin_mpc.ring.int192.I192.shr i1 i
  let i3 ← lift (UScalar.cast .Usize counter)
  let i4 ← params.STRIDE * i3
  let i5 ← i4 % params.SHIFTS
  let i6 ← lift (UScalar.cast .U64 i5)
  moulin_mpc.ring.int192.I192.mul_u64 i2 i6

/-- [glaze_lasting_samples::samples::moved]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.moved
  {M : Type} (wideModulusInst : wide.Modulus M)
  (rest : moulin_mpc.ring.int192.I192) («by» : moulin_mpc.ring.int192.I192) :
  Result (moulin_mpc.ring.int192.I192 × Std.U64)
  := do
  let sum ← moulin_mpc.ring.int192.I192.add rest «by»
  let i ← wideModulusInst.CELL
  let «over» ← moulin_mpc.ring.int192.I192.sub sum i
  let i1 ← moulin_mpc.ring.int192.I192.sign «over»
  let within ← core.hint.black_box i1
  let i2 ← moulin_mpc.ring.int192.I192.select within sum «over»
  let i3 ← lift (~~~ within)
  ok (i2, i3)

/-- [glaze_lasting_samples::samples::least]: loop body 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.least_loop0_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M)
  (rests : Slice moulin_mpc.ring.int192.I192)
  (margins : Slice moulin_mpc.ring.int192.I192)
  («by» : moulin_mpc.ring.int192.I192) (iter : core.ops.range.Range Std.Usize)
  (barred : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done barred)
  | some v =>
    let i ← Slice.index_usize rests v
    let («at», _) ← samples.moved wideModulusInst i «by»
    let i1 ← Slice.index_usize margins v
    let i2 ← moulin_mpc.ring.int192.I192.sub «at» i1
    let i3 ← moulin_mpc.ring.int192.I192.sign i2
    let i4 ← Slice.index_usize margins v
    let i5 ← moulin_mpc.ring.int192.I192.add «at» i4
    let i6 ← wideModulusInst.CELL
    let i7 ← moulin_mpc.ring.int192.I192.sub i5 i6
    let i8 ← moulin_mpc.ring.int192.I192.sign i7
    let i9 ← lift (~~~ i8)
    let i10 ← lift (i3 ||| i9)
    let barred1 ← lift (barred ||| i10)
    ok (cont (iter1, barred1))

/-- [glaze_lasting_samples::samples::least]: loop 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.least_loop0_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize)
  (rests : Slice moulin_mpc.ring.int192.I192)
  (margins : Slice moulin_mpc.ring.int192.I192)
  («by» : moulin_mpc.ring.int192.I192) (barred : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, barred1) => samples.least_loop0_loop0.body wideModulusInst
      rests margins «by» iter1 barred1)
    (iter, barred)

/-- [glaze_lasting_samples::samples::least]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.least_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M)
  (rests : Slice moulin_mpc.ring.int192.I192)
  (margins : Slice moulin_mpc.ring.int192.I192) (counter : Std.U8) :
  Result (ControlFlow Std.U8 Std.U8)
  := do
  let i ← lift (UScalar.cast .Usize counter)
  let i1 ← params.SHIFTS - 1#usize
  if i < i1
  then
    let «by» ← samples.shift wideModulusInst counter
    let i2 := Slice.len rests
    let barred ←
      samples.least_loop0_loop0 wideModulusInst
        { start := 0#usize, «end» := i2 } rests margins «by» 0#u64
    let i3 ← core.hint.black_box barred
    let i4 ← ct.open core.marker.CopyU64 i3
    if i4 = 0#u64
    then ok (done counter)
    else let counter1 ← counter + 1#u8
         ok (cont counter1)
  else ok (done counter)

/-- [glaze_lasting_samples::samples::least]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.least_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (rests : Slice moulin_mpc.ring.int192.I192)
  (margins : Slice moulin_mpc.ring.int192.I192) (counter : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun counter1 => samples.least_loop0.body wideModulusInst rests margins
      counter1)
    counter

/-- [glaze_lasting_samples::samples::least]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.samples.least
  {M : Type} (wideModulusInst : wide.Modulus M)
  (rests : Slice moulin_mpc.ring.int192.I192)
  (margins : Slice moulin_mpc.ring.int192.I192) :
  Result Std.U8
  := do
  samples.least_loop0 wideModulusInst rests margins 0#u8

/-- [glaze_lasting_samples::samples::column]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.column_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize)
  (numbers : Slice moulin_mpc.ring.int192.I192) (tags : Slice M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_mpc.ring.int192.I192) × (Slice M)) ((Slice
    moulin_mpc.ring.int192.I192) × (Slice M)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numbers, tags))
  | some v =>
    let i ← Slice.index_usize numbers v
    let i1 ← wide.reduce i
    let (t, i2) ← wideModulusInst.split i1
    let s ← Slice.update tags v t
    let s1 ← Slice.update numbers v i2
    ok (cont (iter1, s1, s))

/-- [glaze_lasting_samples::samples::column]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.column_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize)
  (numbers : Slice moulin_mpc.ring.int192.I192) (tags : Slice M) :
  Result ((Slice moulin_mpc.ring.int192.I192) × (Slice M))
  := do
  loop
    (fun (iter1, numbers1, tags1) => samples.column_loop0.body wideModulusInst
      iter1 numbers1 tags1)
    (iter, numbers, tags)

/-- [glaze_lasting_samples::samples::column]: loop body 2:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.column_loop1_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  («by» : moulin_mpc.ring.int192.I192) (iter : core.ops.range.Range Std.Usize)
  (tags : Slice M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice M)) (Slice M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some v =>
    let t ← Slice.index_usize tags v
    let i ← Slice.index_usize numbers v
    let (_, i1) ← samples.moved wideModulusInst i «by»
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← lift (UScalar.hcast .I64 i2)
    let t1 ← wideModulusInst.small i3
    let t2 ← wideModulusInst.coreopsarithAddInst.add t t1
    let s ← Slice.update tags v t2
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::samples::column]: loop 2:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.column_loop1_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize)
  (numbers : Slice moulin_mpc.ring.int192.I192) (tags : Slice M)
  («by» : moulin_mpc.ring.int192.I192) :
  Result (Slice M)
  := do
  loop
    (fun (iter1, tags1) => samples.column_loop1_loop0.body wideModulusInst
      numbers «by» iter1 tags1)
    (iter, tags)

/-- [glaze_lasting_samples::samples::column]: loop body 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.column_loop1.body
  {M : Type} (wideModulusInst : wide.Modulus M)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (margins : Slice moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize) (counters : alloc.vec.Vec Std.U8)
  (tags : Slice M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Slice M)) ((alloc.vec.Vec Std.U8) × (Slice M)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (counters, tags))
  | some x =>
    let i := Slice.len numbers
    let i1 ← x + 1#usize
    let i2 ← params.CHUNK * i1
    let «end» ←
      if i < i2
      then ok (Slice.len numbers)
      else do
           let i3 ← x + 1#usize
           params.CHUNK * i3
    let i3 ← params.CHUNK * x
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_mpc.ring.int192.I192) numbers { start := i3, «end» }
    let i4 ← params.CHUNK * x
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_mpc.ring.int192.I192) margins { start := i4, «end» }
    let counter ← samples.least wideModulusInst s s1
    let «by» ← samples.shift wideModulusInst counter
    let i5 ← params.CHUNK * x
    let tags1 ←
      samples.column_loop1_loop0 wideModulusInst { start := i5, «end» } numbers
        tags «by»
    let counters1 ← alloc.vec.Vec.push counters counter
    ok (cont (iter1, counters1, tags1))

/-- [glaze_lasting_samples::samples::column]: loop 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.column_loop1
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (margins : Slice moulin_mpc.ring.int192.I192)
  (counters : alloc.vec.Vec Std.U8) (tags : Slice M) :
  Result ((alloc.vec.Vec Std.U8) × (Slice M))
  := do
  loop
    (fun (iter1, counters1, tags1) => samples.column_loop1.body wideModulusInst
      numbers margins iter1 counters1 tags1)
    (iter, counters, tags)

/-- [glaze_lasting_samples::samples::column]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.column
  {M : Type} (wideModulusInst : wide.Modulus M)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (margins : Slice moulin_mpc.ring.int192.I192)
  (counters : alloc.vec.Vec Std.U8) (tags : Slice M) :
  Result ((Slice moulin_mpc.ring.int192.I192) × (alloc.vec.Vec Std.U8) × (Slice
    M))
  := do
  let i := Slice.len numbers
  let (numbers1, tags1) ←
    samples.column_loop0 wideModulusInst { start := 0#usize, «end» := i }
      numbers tags
  let i1 := Slice.len numbers1
  let i2 ← core.num.Usize.div_ceil i1 params.CHUNK
  let (counters1, tags2) ←
    samples.column_loop1 wideModulusInst { start := 0#usize, «end» := i2 }
      numbers1 margins counters tags1
  ok (numbers1, counters1, tags2)

/-- [glaze_lasting_samples::samples::margins]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.margins_loop.body
  (rests : Slice moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let i ← Slice.index_usize rests v
    let i1 ← moulin_mpc.ring.int192.I192.sign i
    let i2 ← core.hint.black_box i1
    let i3 ← Slice.index_usize rests v
    let i4 ← moulin_mpc.ring.int192.I192.negate i3
    let i5 ← Slice.index_usize rests v
    let size ← moulin_mpc.ring.int192.I192.select i2 i4 i5
    let i6 ← lift (IScalar.hcast .U64 params.LARGEST)
    let i7 ← moulin_mpc.ring.int192.I192.mul_u64 size i6
    let i8 ← moulin_mpc.ring.int192.I192.from_i64 params.MARGIN
    let i9 ← moulin_mpc.ring.int192.I192.add i7 i8
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 v
    let v2 := index_mut_back i9
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::samples::margins]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.margins_loop
  (iter : core.ops.range.Range Std.Usize)
  (rests : Slice moulin_mpc.ring.int192.I192)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, out1) => samples.margins_loop.body rests iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::samples::margins]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.margins
  (rests : Slice moulin_mpc.ring.int192.I192) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let i := Slice.len rests
  let v ←
    alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
      moulin_mpc.ring.int192.I192.ZERO i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len rests
  samples.margins_loop { start := 0#usize, «end» := i1 } rests out

/-- [glaze_lasting_samples::samples::rounded]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.rounded_loop.body
  {M : Type} (wideModulusInst : wide.Modulus M) (count : Std.Usize)
  (margins : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (iter : core.ops.range.Range Std.Usize)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (counters : alloc.vec.Vec Std.U8)
  (data : moulin_core.secret.Secret (alloc.vec.Vec M)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_mpc.ring.int192.I192) × (alloc.vec.Vec Std.U8) ×
    (moulin_core.secret.Secret (alloc.vec.Vec M))) ((Slice
    moulin_mpc.ring.int192.I192) × (alloc.vec.Vec Std.U8) ×
    (moulin_core.secret.Secret (alloc.vec.Vec M))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (numbers, counters, data))
  | some c =>
    let «at» ← c * count
    let i ← «at» + count
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_mpc.ring.int192.I192) numbers { start := «at», «end» := i }
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) margins
    let s1 := alloc.vec.Vec.deref v
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        wideModulusInst.zeroizeDefaultIsZeroesInst) data
    let i1 ← «at» + count
    let (s2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice M) v1
        { start := «at», «end» := i1 }
    let (s3, counters1, s4) ← samples.column wideModulusInst s s1 counters s2
    let v2 := index_mut_back1 s4
    let data1 := deref_mut_back v2
    let numbers1 := index_mut_back s3
    ok (cont (iter1, numbers1, counters1, data1))

/-- [glaze_lasting_samples::samples::rounded]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.rounded_loop
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize)
  (numbers : Slice moulin_mpc.ring.int192.I192) (count : Std.Usize)
  (margins : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (counters : alloc.vec.Vec Std.U8)
  (data : moulin_core.secret.Secret (alloc.vec.Vec M)) :
  Result ((Slice moulin_mpc.ring.int192.I192) × (alloc.vec.Vec Std.U8) ×
    (moulin_core.secret.Secret (alloc.vec.Vec M)))
  := do
  loop
    (fun (iter1, numbers1, counters1, data1) => samples.rounded_loop.body
      wideModulusInst count margins iter1 numbers1 counters1 data1)
    (iter, numbers, counters, data)

/-- [glaze_lasting_samples::samples::rounded]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.rounded
  {M : Type} (wideModulusInst : wide.Modulus M)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (rests : Slice moulin_mpc.ring.int192.I192) :
  Result ((samples.Counters × (samples.Table M)) × (Slice
    moulin_mpc.ring.int192.I192))
  := do
  let count := Slice.len rests
  let margins ← samples.margins rests
  let i ← core.num.Usize.div_ceil count params.CHUNK
  let i1 ← params.COLUMNS * i
  let counters := alloc.vec.Vec.with_capacity Std.U8 i1
  let t ← wideModulusInst.coredefaultDefaultInst.default
  let i2 ← params.COLUMNS * count
  let v ← alloc.vec.from_elem wideModulusInst.coremarkerCopyInst.cloneInst t i2
  let data ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      wideModulusInst.zeroizeDefaultIsZeroesInst) v
  let (numbers1, counters1, data1) ←
    samples.rounded_loop wideModulusInst
      { start := 0#usize, «end» := params.COLUMNS } numbers count margins
      counters data
  ok ((counters1, { count, data := data1 }), numbers1)

/-- [glaze_lasting_samples::samples::keyed]: loop body 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.keyed_loop0_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M) (digits : Slice Std.I32)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (samples1 : Slice moulin_mpc.ring.int192.I192) (count : Std.Usize)
  (chunks : Std.Usize) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (counters : samples.Counters)
  (data : moulin_core.secret.Secret (alloc.vec.Vec M))
  («by» : moulin_mpc.ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × samples.Counters ×
    (moulin_core.secret.Secret (alloc.vec.Vec M)) ×
    moulin_mpc.ring.int192.I192) (samples.Counters × (moulin_core.secret.Secret
    (alloc.vec.Vec M))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (counters, data))
  | some v =>
    let i ← v % params.CHUNK
    let (counters1, by1) ←
      if i = 0#usize
      then
        do
        let i1 ← chunks * c
        let i2 ← v / params.CHUNK
        let i3 ← i1 + i2
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            counters i3
        let by2 ← samples.shift wideModulusInst i4
        ok (counters, by2)
      else ok (counters, «by»)
    let i1 ← Slice.index_usize samples1 v
    let i2 ← samples.centre wideModulusInst i1
    let i3 ← Slice.index_usize digits c
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← moulin_mpc.ring.int192.I192.mul_i64 i2 i4
    let i6 ← c * count
    let i7 ← i6 + v
    let i8 ← Slice.index_usize numbers i7
    let number ← moulin_mpc.ring.int192.I192.sub i5 i8
    let i9 ← moulin_mpc.ring.int192.I192.add number by1
    let i10 ← wide.reduce i9
    let (t, _) ← wideModulusInst.split i10
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        wideModulusInst.zeroizeDefaultIsZeroesInst) data
    let i11 ← c * count
    let i12 ← i11 + v
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M) v1 i12
    let v2 := index_mut_back t
    let data1 := deref_mut_back v2
    ok (cont (iter1, counters1, data1, by1))

/-- [glaze_lasting_samples::samples::keyed]: loop 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.keyed_loop0_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.I32)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (samples1 : Slice moulin_mpc.ring.int192.I192) (counters : samples.Counters)
  (count : Std.Usize) (chunks : Std.Usize)
  (data : moulin_core.secret.Secret (alloc.vec.Vec M)) (c : Std.Usize)
  («by» : moulin_mpc.ring.int192.I192) :
  Result (samples.Counters × (moulin_core.secret.Secret (alloc.vec.Vec M)))
  := do
  loop
    (fun (iter1, counters1, data1, by1) => samples.keyed_loop0_loop0.body
      wideModulusInst digits numbers samples1 count chunks c iter1 counters1
      data1 by1)
    (iter, counters, data, «by»)

/-- [glaze_lasting_samples::samples::keyed]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.keyed_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M) (digits : Slice Std.I32)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (samples1 : Slice moulin_mpc.ring.int192.I192) (count : Std.Usize)
  (chunks : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (counters : samples.Counters)
  (data : moulin_core.secret.Secret (alloc.vec.Vec M)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × samples.Counters ×
    (moulin_core.secret.Secret (alloc.vec.Vec M))) (moulin_core.secret.Secret
    (alloc.vec.Vec M)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some c =>
    let (counters1, data1) ←
      samples.keyed_loop0_loop0 wideModulusInst
        { start := 0#usize, «end» := count } digits numbers samples1 counters
        count chunks data c moulin_mpc.ring.int192.I192.ZERO
    ok (cont (iter1, counters1, data1))

/-- [glaze_lasting_samples::samples::keyed]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.keyed_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.I32)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (samples1 : Slice moulin_mpc.ring.int192.I192) (counters : samples.Counters)
  (count : Std.Usize) (chunks : Std.Usize)
  (data : moulin_core.secret.Secret (alloc.vec.Vec M)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec M))
  := do
  loop
    (fun (iter1, counters1, data1) => samples.keyed_loop0.body wideModulusInst
      digits numbers samples1 count chunks iter1 counters1 data1)
    (iter, counters, data)

/-- [glaze_lasting_samples::samples::keyed]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.keyed
  {M : Type} (wideModulusInst : wide.Modulus M) (digits : Slice Std.I32)
  (numbers : Slice moulin_mpc.ring.int192.I192)
  (samples1 : Slice moulin_mpc.ring.int192.I192) (counters : samples.Counters)
  :
  Result (samples.Table M)
  := do
  let count := Slice.len samples1
  let chunks ← core.num.Usize.div_ceil count params.CHUNK
  let t ← wideModulusInst.coredefaultDefaultInst.default
  let i ← params.COLUMNS * count
  let v ← alloc.vec.from_elem wideModulusInst.coremarkerCopyInst.cloneInst t i
  let data ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      wideModulusInst.zeroizeDefaultIsZeroesInst) v
  let data1 ←
    samples.keyed_loop0 wideModulusInst
      { start := 0#usize, «end» := params.COLUMNS } digits numbers samples1
      counters count chunks data
  ok { count, data := data1 }

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Table<M>}::sums]: loop body 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.Table.sums_loop0_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M) (self : samples.Table M)
  (lanes : Slice (alloc.vec.Vec M)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec M)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec M))) ((samples.Table M) ×
    (moulin_core.secret.Secret (alloc.vec.Vec M))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some l =>
    let v ← Slice.index_usize lanes l
    let s := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        wideModulusInst.zeroizeDefaultIsZeroesInst) self.data
    let i ← c * self.count
    let i1 ← c + 1#usize
    let i2 ← i1 * self.count
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice M) v1
        { start := i, «end» := i2 }
    let t ← wideModulusInst.dot s s1
    let out1 ←
      moulin_core.secret.SecretVec.push
        wideModulusInst.zeroizeDefaultIsZeroesInst out t
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Table<M>}::sums]: loop 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.Table.sums_loop0_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize) (self : samples.Table M)
  (lanes : Slice (alloc.vec.Vec M))
  (out : moulin_core.secret.Secret (alloc.vec.Vec M)) (c : Std.Usize) :
  Result ((samples.Table M) × (moulin_core.secret.Secret (alloc.vec.Vec M)))
  := do
  loop
    (fun (iter1, out1) => samples.Table.sums_loop0_loop0.body wideModulusInst
      self lanes c iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Table<M>}::sums]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.Table.sums_loop0.body
  {M : Type} (wideModulusInst : wide.Modulus M)
  (lanes : Slice (alloc.vec.Vec M)) (iter : core.ops.range.Range Std.Usize)
  (self : samples.Table M) (out : moulin_core.secret.Secret (alloc.vec.Vec M))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (samples.Table M) ×
    (moulin_core.secret.Secret (alloc.vec.Vec M))) (moulin_core.secret.Secret
    (alloc.vec.Vec M)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i := Slice.len lanes
    let (self1, out1) ←
      samples.Table.sums_loop0_loop0 wideModulusInst
        { start := 0#usize, «end» := i } self lanes out c
    ok (cont (iter1, self1, out1))

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Table<M>}::sums]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.Table.sums_loop0
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize) (self : samples.Table M)
  (lanes : Slice (alloc.vec.Vec M))
  (out : moulin_core.secret.Secret (alloc.vec.Vec M)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec M))
  := do
  loop
    (fun (iter1, self1, out1) => samples.Table.sums_loop0.body wideModulusInst
      lanes iter1 self1 out1)
    (iter, self, out)

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Table<M>}::sums]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.Table.sums
  {M : Type} (wideModulusInst : wide.Modulus M) (self : samples.Table M)
  (lanes : Slice (alloc.vec.Vec M)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec M))
  := do
  let i := Slice.len lanes
  let i1 ← params.COLUMNS * i
  let v := alloc.vec.Vec.with_capacity M i1
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      wideModulusInst.zeroizeDefaultIsZeroesInst) v
  samples.Table.sums_loop0 wideModulusInst
    { start := 0#usize, «end» := params.COLUMNS } self lanes out

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Table<M>}::expected]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.Table.expected_loop.body
  {M : Type} (wideModulusInst : wide.Modulus M)
  (lanes : Slice (alloc.vec.Vec M)) (digits : Slice Std.I32) (opened : Slice M)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec M)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec M))) (moulin_core.secret.Secret
    (alloc.vec.Vec M)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        wideModulusInst.zeroizeDefaultIsZeroesInst) out
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M) v x
    let i := Slice.len lanes
    let i1 ← x / i
    let i2 ← Slice.index_usize digits i1
    let i3 ← lift (IScalar.cast .I64 i2)
    let t1 ← wideModulusInst.small i3
    let i4 := Slice.len lanes
    let i5 ← x % i4
    let t2 ← Slice.index_usize opened i5
    let t3 ← wideModulusInst.coreopsarithMulInst.mul t1 t2
    let t4 ← wideModulusInst.coreopsarithSubInst.sub t t3
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        wideModulusInst.zeroizeDefaultIsZeroesInst) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M) v1 x
    let v2 := index_mut_back t4
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Table<M>}::expected]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.Table.expected_loop
  {M : Type} (wideModulusInst : wide.Modulus M)
  (iter : core.ops.range.Range Std.Usize) (lanes : Slice (alloc.vec.Vec M))
  (digits : Slice Std.I32) (opened : Slice M)
  (out : moulin_core.secret.Secret (alloc.vec.Vec M)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec M))
  := do
  loop
    (fun (iter1, out1) => samples.Table.expected_loop.body wideModulusInst
      lanes digits opened iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::samples::{glaze_lasting_samples::samples::Table<M>}::expected]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.Table.expected
  {M : Type} (wideModulusInst : wide.Modulus M) (self : samples.Table M)
  (lanes : Slice (alloc.vec.Vec M)) (digits : Slice Std.I32) (opened : Slice M)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec M))
  := do
  let out ← samples.Table.sums wideModulusInst self lanes
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      wideModulusInst.zeroizeDefaultIsZeroesInst) out
  let i := alloc.vec.Vec.len v
  samples.Table.expected_loop wideModulusInst { start := 0#usize, «end» := i }
    lanes digits opened out

/-- [glaze_lasting_samples::samples::factors]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.factors_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : Array glaze_lasting.zq.Zq 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_lasting.zq.Zq 20#usize)) (Array glaze_lasting.zq.Zq 20#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c - 1#usize
    let z ← Array.index_usize out i
    let i1 ← 1#u64 <<< params.STEP
    let z1 ← glaze_lasting.zq.Zq.from_u64 i1
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z z1
    let a ← Array.update out c z2
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::samples::factors]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.factors_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : Array glaze_lasting.zq.Zq 20#usize) :
  Result (Array glaze_lasting.zq.Zq 20#usize)
  := do
  loop
    (fun (iter1, out1) => samples.factors_loop.body iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::samples::factors]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.factors : Result (Array glaze_lasting.zq.Zq 20#usize) := do
  let out := Array.repeat 20#usize glaze_lasting.zq.Zq.ONE
  samples.factors_loop { start := 1#usize, «end» := params.COLUMNS } out

/-- [glaze_lasting_samples::samples::join_q]: loop body 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.join_q_loop0_loop0.body
  (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (factors : Array glaze_lasting.zq.Zq 20#usize) (v : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : glaze_lasting.zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_lasting.zq.Sum)
    glaze_lasting.zq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← c * i
    let i2 ← i1 + v
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v1 i2
    let z1 ← Array.index_usize factors c
    let sum1 ← glaze_lasting.zq.Sum.add_product sum z z1
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::samples::join_q]: loop 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.join_q_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (factors : Array glaze_lasting.zq.Zq 20#usize) (v : Std.Usize)
  (sum : glaze_lasting.zq.Sum) :
  Result glaze_lasting.zq.Sum
  := do
  loop
    (fun (iter1, sum1) => samples.join_q_loop0_loop0.body i s factors v iter1
      sum1)
    (iter, sum)

/-- [glaze_lasting_samples::samples::join_q]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.join_q_loop0.body
  (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (factors : Array glaze_lasting.zq.Zq 20#usize)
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
  | some v =>
    let sum ←
      samples.join_q_loop0_loop0 { start := 0#usize, «end» := params.COLUMNS }
        i s factors v glaze_lasting.zq.Sum.ZERO
    let z ← glaze_lasting.zq.Sum.reduce sum
    let out1 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes out z
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::samples::join_q]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.join_q_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (factors : Array glaze_lasting.zq.Zq 20#usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, out1) => samples.join_q_loop0.body i s factors iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::samples::join_q]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.join_q
  (table : samples.Table glaze_lasting.zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let factors ← samples.factors
  let v := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq table.count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  samples.join_q_loop0 { start := 0#usize, «end» := table.count } table.count
    table.data factors out

/-- [glaze_lasting_samples::samples::join_k]: loop body 2:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.join_k_loop0_loop0_loop0.body
  (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (i1 : Std.Usize) (v : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i2 ← 4#usize * i1
    let i3 ← i2 + j
    let i4 ← i3 * i
    let i5 ← i4 + v
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i5
    let value ← moulin_core.field.Fp.value f
    let i6 ← lift (UScalar.cast .U128 value)
    let i7 ← lift (UScalar.cast .U32 j)
    let i8 ← params.STEP * i7
    let i9 ← i6 <<< i8
    let sum1 ← lift (core.num.U128.wrapping_add sum i9)
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::samples::join_k]: loop 2:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.join_k_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (i1 : Std.Usize) (v : Std.Usize) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => samples.join_k_loop0_loop0_loop0.body i s i1 v iter1
      sum1)
    (iter, sum)

/-- [glaze_lasting_samples::samples::join_k]: loop body 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.join_k_loop0_loop0.body
  (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec field.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let sum ←
      samples.join_k_loop0_loop0_loop0 { start := 0#usize, «end» := 4#usize } i
        s i1 v 0#u128
    let f ← moulin_core.field.Fp.reduce_wide sum
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        field.K.Insts.ZeroizeDefaultIsZeroes) out
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.K)
        v1 v
    let a ← Array.update k i1 f
    let v2 := index_mut_back a
    let s1 := deref_mut_back v2
    ok (cont (iter1, s1))

/-- [glaze_lasting_samples::samples::join_k]: loop 1:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.join_k_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (out : moulin_core.secret.Secret (alloc.vec.Vec field.K)) (i1 : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec field.K))
  := do
  loop
    (fun (iter1, out1) => samples.join_k_loop0_loop0.body i s i1 iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::samples::join_k]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.join_k_loop0.body
  (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec field.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let out1 ←
      samples.join_k_loop0_loop0 { start := 0#usize, «end» := i } i s out i1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::samples::join_k]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.join_k_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (out : moulin_core.secret.Secret (alloc.vec.Vec field.K)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec field.K))
  := do
  loop
    (fun (iter1, out1) => samples.join_k_loop0.body i s iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::samples::join_k]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.join_k
  (table : samples.Table moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec field.K))
  := do
  let v ←
    alloc.vec.from_elem field.K.Insts.CoreCloneClone field.K.ZERO table.count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) v
  let i ← params.COLUMNS / 4#usize
  samples.join_k_loop0 { start := 0#usize, «end» := i } table.count table.data
    out

/-- [glaze_lasting_samples::samples::digit_q]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.digit_q_loop.body
  (digits : Slice Std.I32) (factors : Array glaze_lasting.zq.Zq 20#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : glaze_lasting.zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_lasting.zq.Sum)
    glaze_lasting.zq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i ← Slice.index_usize digits c
    let i1 ← lift (IScalar.cast .I64 i)
    let z ← glaze_lasting.zq.Zq.from_i64 i1
    let z1 ← Array.index_usize factors c
    let sum1 ← glaze_lasting.zq.Sum.add_product sum z z1
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::samples::digit_q]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.digit_q_loop
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.I32)
  (factors : Array glaze_lasting.zq.Zq 20#usize) (sum : glaze_lasting.zq.Sum) :
  Result glaze_lasting.zq.Sum
  := do
  loop
    (fun (iter1, sum1) => samples.digit_q_loop.body digits factors iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_samples::samples::digit_q]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.digit_q (digits : Slice Std.I32) : Result glaze_lasting.zq.Zq := do
  let factors ← samples.factors
  let sum ←
    samples.digit_q_loop { start := 0#usize, «end» := params.COLUMNS } digits
      factors glaze_lasting.zq.Sum.ZERO
  glaze_lasting.zq.Sum.reduce sum

/-- [glaze_lasting_samples::samples::hash]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.hash
  (context : Slice Std.U8) (prover : Std.Usize) (verifier : Std.Usize)
  (message : Slice Std.U8) (sums : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8, 109#u8,
        112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 115#u8, 117#u8, 109#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.absorb_string x context
  let i ← lift (UScalar.cast .U8 prover)
  let i1 ← lift (UScalar.cast .U8 verifier)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  let x3 ← mldsa.keccak.Xof.absorb_string x2 message
  let x4 ← mldsa.keccak.Xof.absorb_string x3 sums
  mldsa.keccak.Xof.digest64 x4

/-- [glaze_lasting_samples::samples::differ]: loop body 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.samples.differ_loop.body
  (a : Array Std.U8 64#usize) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (off : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let off1 ← lift (off ||| i3)
    ok (cont (iter1, off1))

/-- [glaze_lasting_samples::samples::differ]: loop 0:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.samples.differ_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (b : Slice Std.U8) (off : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, off1) => samples.differ_loop.body a b iter1 off1)
    (iter, off)

/-- [glaze_lasting_samples::samples::differ]:
    Source: 'glaze/lasting-samples/src/samples.rs' -/
def _root_.glaze_lasting_samples.samples.differ
  (a : Array Std.U8 64#usize) (b : Slice Std.U8) : Result Std.U64 := do
  let i := Slice.len b
  if i != 64#usize
  then ok 1#u64
  else
    let off ←
      samples.differ_loop { start := 0#usize, «end» := 64#usize } a b 0#u8
    let i1 ← lift (UScalar.cast .U64 off)
    core.hint.black_box i1

end glaze_lasting_samples
