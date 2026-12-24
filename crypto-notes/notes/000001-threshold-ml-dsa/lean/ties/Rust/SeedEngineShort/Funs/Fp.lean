-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineShort.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::fp::DEGREE]
    Source: 'seed-engine/src/fp.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.fp.DEGREE : Std.Usize := 26#usize

/-- [seed_engine::fp::reduce]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.reduce (x : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← lift (core.num.U64.wrapping_mul i 2153793590#u64)
  let i2 ← i1 >>> 41#i32
  let i3 ← lift (UScalar.cast .U32 i2)
  let i4 ← lift (core.num.U32.wrapping_mul i3 fp.MOD)
  let i5 ← lift (core.num.U32.wrapping_sub x i4)
  fp.once i5

/-- [seed_engine::fp::reduce_word]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.reduce_word (x : Std.U64) : Result Std.U32 := do
  let i ← x >>> 32#i32
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← fp.reduce i1
  let i3 ← lift (core.num.U32.wrapping_mul i2 108#u32)
  let i4 ← lift (UScalar.cast .U32 x)
  let i5 ← fp.reduce i4
  let i6 ← lift (core.num.U32.wrapping_add i3 i5)
  fp.reduce i6

/-- [seed_engine::fp::mul]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.mul (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_mul a b)
  fp.reduce i

/-- [seed_engine::fp::inverse]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.inverse_loop.body
  (iter : core.ops.range.Range Std.I32) (out : Std.U32) (base : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U32 × Std.U32)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← fp.MOD - 2#u32
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u32)
    let out1 ← if i3 = 1#u32
               then fp.mul out base
               else ok out
    let base1 ← fp.mul base base
    ok (cont (iter1, out1, base1))

/-- [seed_engine::fp::inverse]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.inverse_loop
  (iter : core.ops.range.Range Std.I32) (out : Std.U32) (base : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1, base1) => fp.inverse_loop.body iter1 out1 base1)
    (iter, out, base)

/-- [seed_engine::fp::inverse]:
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.inverse (x : Std.U32) : Result Std.U32 := do
  fp.inverse_loop { start := 0#i32, «end» := 10#i32 } 1#u32 x

/-- [seed_engine::fp::phi_at]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.phi_at_loop.body
  (set : Std.U32) (j : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.U32) (above : Std.U32) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (above, below))
  | some u =>
    let i ← set >>> u
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 ← u + 1#u32
      let i3 ← lift (UScalar.cast .U32 j)
      let i4 ← i3 + 1#u32
      let i5 ← fp.sub i2 i4
      let above1 ← fp.mul above i5
      let i6 ← u + 1#u32
      let i7 ← lift (UScalar.cast .U32 s)
      let i8 ← i6 + i7
      let below1 ← fp.mul below i8
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [seed_engine::fp::phi_at]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.phi_at_loop
  (iter : core.ops.range.Range Std.U32) (set : Std.U32) (j : Std.Usize)
  (s : Std.Usize) (above : Std.U32) (below : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, above1, below1) => fp.phi_at_loop.body set j s iter1 above1
      below1)
    (iter, above, below)

/-- [seed_engine::fp::phi_at]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.phi_at
  (set : Std.U32) (j : Std.Usize) (s : Std.Usize) : Result Std.U32 := do
  let (above, below) ←
    fp.phi_at_loop { start := 0#u32, «end» := 32#u32 } set j s 1#u32 1#u32
  let i ← fp.inverse below
  fp.mul above i

/-- [seed_engine::fp::lagrange_at]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.lagrange_at
  (panel : Std.U32) (j : Std.Usize) (s : Std.Usize) : Result Std.U32 := do
  let i ← 1#u32 <<< j
  let i1 ← lift (~~~ i)
  let i2 ← lift (panel &&& i1)
  let i3 ← fp.phi_at i2 j s
  fp.inverse i3

/-- [seed_engine::fp::residues]: loop body 1:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.residues_loop0_loop0.body
  (bytes : Array Std.U8 272#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.Usize) ((Slice Std.U32) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 2#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Array.index_usize bytes i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← lift (i7 &&& 3#u32)
    let i9 ← i8 <<< 8#i32
    let x ← lift (i3 ||| i9)
    let s ← Slice.update out «at» x
    let i10 ← lift (core.num.U32.wrapping_sub x fp.MOD)
    let i11 ← i10 >>> 31#i32
    let i12 ← ct.open core.marker.CopyU32 i11
    let i13 ← lift (UScalar.cast .Usize i12)
    let at1 ← «at» + i13
    ok (cont (iter1, s, at1))

/-- [seed_engine::fp::residues]: loop 1:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.residues_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (bytes : Array Std.U8 272#usize) («at» : Std.Usize) :
  Result ((Slice Std.U32) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => fp.residues_loop0_loop0.body bytes iter1 out1
      at1)
    (iter, out, «at»)

/-- [seed_engine::fp::residues]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.residues_loop0.body
  (s : mldsa.keccak.Stream) (out : Slice Std.U32)
  (bytes : Array Std.U8 272#usize) («at» : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Slice Std.U32) × (Array Std.U8
    272#usize) × Std.Usize) (mldsa.keccak.Stream × (Slice Std.U32) × (Array
    Std.U8 272#usize)))
  := do
  let i := Slice.len out
  if «at» < i
  then
    let i1 := Slice.len out
    let i2 ← i1 - «at»
    let count ←
      if i2 < 136#usize
      then let i3 := Slice.len out
           i3 - «at»
      else ok 136#usize
    let i3 ← 2#usize * count
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
        { «end» := i3 }
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let bytes1 := index_mut_back s3
    let (out1, at1) ←
      fp.residues_loop0_loop0 { start := 0#usize, «end» := count } out bytes1
        «at»
    ok (cont (s2, out1, bytes1, at1))
  else ok (done (s, out, bytes))

/-- [seed_engine::fp::residues]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.residues_loop0
  (s : mldsa.keccak.Stream) (out : Slice Std.U32)
  (bytes : Array Std.U8 272#usize) («at» : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U32) × (Array Std.U8 272#usize))
  := do
  loop
    (fun (s1, out1, bytes1, at1) => fp.residues_loop0.body s1 out1 bytes1 at1)
    (s, out, bytes, «at»)

/-- [seed_engine::fp::residues]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.residues
  (s : mldsa.keccak.Stream) (out : Slice Std.U32) :
  Result (mldsa.keccak.Stream × (Slice Std.U32))
  := do
  let bytes := Array.repeat 272#usize 0#u8
  let (s1, out1, bytes1) ← fp.residues_loop0 s out bytes 0#usize
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (s1, out1)

/-- [seed_engine::fp::take]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.take_loop.body
  (out : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  («over» : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    ok (cont (iter1, «over» || (i1 >= fp.MOD)))

/-- [seed_engine::fp::take]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.take_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  («over» : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, over1) => fp.take_loop.body out iter1 over1)
    (iter, «over»)

/-- [seed_engine::fp::take]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.take
  (b : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let r ← wire.take_values b count 10#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let «over» ← fp.take_loop { start := 0#usize, «end» := count } val false
    if «over»
    then ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual

/-- [seed_engine::fp::{seed_engine::fp::P}::ZERO]
    Source: 'seed-engine/src/fp.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.fp.P.ZERO : fp.P := let a := Array.repeat 26#usize 0#u32
                                           a

/-- [seed_engine::fp::{impl core::clone::Clone for seed_engine::fp::P}::clone]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.Insts.CoreCloneClone.clone (self : fp.P) : Result fp.P := do
  ok self

/-- Trait implementation: [seed_engine::fp::{impl core::clone::Clone for seed_engine::fp::P}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.P.Insts.CoreCloneClone : core.clone.Clone fp.P := {
  clone := fp.P.Insts.CoreCloneClone.clone
}

/-- [seed_engine::fp::elements]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.elements_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P))
    (alloc.vec.Vec fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.P) out
        i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut p)
    let i1 ← fp.DEGREE * i
    let i2 ← i + 1#usize
    let i3 ← fp.DEGREE * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a := to_slice_mut_back s2
    let out1 := index_mut_back a
    ok (cont (iter1, out1))

/-- [seed_engine::fp::elements]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.elements_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : alloc.vec.Vec fp.P) :
  Result (alloc.vec.Vec fp.P)
  := do
  loop
    (fun (iter1, out1) => fp.elements_loop.body values iter1 out1)
    (iter, out)

/-- [seed_engine::fp::elements]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.elements (values : Slice Std.U32) : Result (alloc.vec.Vec fp.P) := do
  let i := Slice.len values
  let i1 ← i / fp.DEGREE
  let out ← alloc.vec.from_elem fp.P.Insts.CoreCloneClone fp.P.ZERO i1
  let i2 := alloc.vec.Vec.len out
  fp.elements_loop { start := 0#usize, «end» := i2 } values out

/-- Trait implementation: [seed_engine::fp::{impl core::marker::Copy for seed_engine::fp::P}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.P.Insts.CoreMarkerCopy : core.marker.Copy fp.P := {
  cloneInst := fp.P.Insts.CoreCloneClone
}

/-- [seed_engine::fp::{impl core::default::Default for seed_engine::fp::P}::default]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.Insts.CoreDefaultDefault.default : Result fp.P := do
  let a ← core.default.DefaultArray.default 26#usize core.default.DefaultU32
  ok a

/-- Trait implementation: [seed_engine::fp::{impl core::default::Default for seed_engine::fp::P}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.P.Insts.CoreDefaultDefault : core.default.Default fp.P := {
  default := fp.P.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::fp::{impl core::marker::StructuralPartialEq for seed_engine::fp::P}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.P.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  fp.P := {
}

/-- [seed_engine::fp::{impl core::cmp::PartialEq<seed_engine::fp::P> for seed_engine::fp::P}::eq]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.Insts.CoreCmpPartialEqP.eq
  (self : fp.P) (other : fp.P) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 self other

/-- Trait implementation: [seed_engine::fp::{impl core::cmp::PartialEq<seed_engine::fp::P> for seed_engine::fp::P}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.P.Insts.CoreCmpPartialEqP : core.cmp.PartialEq fp.P fp.P := {
  eq := fp.P.Insts.CoreCmpPartialEqP.eq
}

/-- [seed_engine::fp::{impl core::cmp::Eq for seed_engine::fp::P}::assert_fields_are_eq]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.Insts.CoreCmpEq.assert_fields_are_eq (self : fp.P) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::fp::{impl core::cmp::Eq for seed_engine::fp::P}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.P.Insts.CoreCmpEq : core.cmp.Eq fp.P := {
  partialEqInst := fp.P.Insts.CoreCmpPartialEqP
  assert_fields_are_eq := fp.P.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [seed_engine::fp::{impl zeroize::DefaultIsZeroes for seed_engine::fp::P}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.P.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes fp.P := {
  coremarkerCopyInst := fp.P.Insts.CoreMarkerCopy
  coredefaultDefaultInst := fp.P.Insts.CoreDefaultDefault
}

/-- [seed_engine::fp::TERMS]
    Source: 'seed-engine/src/fp.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.fp.TERMS : Std.Usize := 128#usize

/-- [seed_engine::fp::_]
    Source: 'seed-engine/src/fp.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.fp._ : Result Unit := do
  let i ← fp.TERMS * fp.DEGREE
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← i1 * 1023#u64
  let i3 ← i2 * 1023#u64
  let i4 ← 1#u64 <<< 32#i32
  massert (i3 < i4)

/-- [seed_engine::fp::MOST_ROOM]
    Source: 'seed-engine/src/fp.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.fp.MOST_ROOM : Std.Usize := 4000#usize

/-- [seed_engine::fp::ROOM]
    Source: 'seed-engine/src/fp.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.fp.ROOM : Std.Usize := fp.MOST_ROOM

/-- [seed_engine::fp::_#1]
    Source: 'seed-engine/src/fp.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.fp.__1 : Result Unit := do
  let i ← lift (UScalar.cast .U64 fp.MOST_ROOM)
  let i1 ← i * 1020#u64
  let i2 ← i1 * 1020#u64
  let i3 ← i2 + 1020#u64
  let i4 ← 1#u64 <<< 32#i32
  massert (i3 < i4)

/-- [seed_engine::fp::{impl core::clone::Clone for seed_engine::fp::Sum}::clone]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.Sum.Insts.CoreCloneClone.clone (self : fp.Sum) : Result fp.Sum := do
  ok self

/-- Trait implementation: [seed_engine::fp::{impl core::clone::Clone for seed_engine::fp::Sum}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.Sum.Insts.CoreCloneClone : core.clone.Clone fp.Sum := {
  clone := fp.Sum.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::fp::{impl core::marker::Copy for seed_engine::fp::Sum}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.Sum.Insts.CoreMarkerCopy : core.marker.Copy fp.Sum := {
  cloneInst := fp.Sum.Insts.CoreCloneClone
}

/-- [seed_engine::fp::{impl core::clone::Clone for seed_engine::fp::Padded}::clone]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.Padded.Insts.CoreCloneClone.clone
  (self : fp.Padded) : Result fp.Padded := do
  ok self

/-- Trait implementation: [seed_engine::fp::{impl core::clone::Clone for seed_engine::fp::Padded}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.Padded.Insts.CoreCloneClone : core.clone.Clone fp.Padded := {
  clone := fp.Padded.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::fp::{impl core::marker::Copy for seed_engine::fp::Padded}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.Padded.Insts.CoreMarkerCopy : core.marker.Copy fp.Padded := {
  cloneInst := fp.Padded.Insts.CoreCloneClone
}

/-- [seed_engine::fp::{impl core::default::Default for seed_engine::fp::Padded}::default]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.Padded.Insts.CoreDefaultDefault.default : Result fp.Padded := do
  let a := Array.repeat 40#usize 0#u32
  ok a

/-- Trait implementation: [seed_engine::fp::{impl core::default::Default for seed_engine::fp::Padded}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.Padded.Insts.CoreDefaultDefault : core.default.Default fp.Padded := {
  default := fp.Padded.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::fp::{impl zeroize::DefaultIsZeroes for seed_engine::fp::Padded}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.Padded.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes fp.Padded
  := {
  coremarkerCopyInst := fp.Padded.Insts.CoreMarkerCopy
  coredefaultDefaultInst := fp.Padded.Insts.CoreDefaultDefault
}

/-- [seed_engine::fp::{impl core::default::Default for seed_engine::fp::Sum}::default]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.Sum.Insts.CoreDefaultDefault.default : Result fp.Sum := do
  let a := Array.repeat 56#usize 0#u32
  ok a

/-- Trait implementation: [seed_engine::fp::{impl core::default::Default for seed_engine::fp::Sum}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.Sum.Insts.CoreDefaultDefault : core.default.Default fp.Sum := {
  default := fp.Sum.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::fp::{impl zeroize::DefaultIsZeroes for seed_engine::fp::Sum}]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.Sum.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes fp.Sum := {
  coremarkerCopyInst := fp.Sum.Insts.CoreMarkerCopy
  coredefaultDefaultInst := fp.Sum.Insts.CoreDefaultDefault
}

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_shifted]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.Sum.add_shifted_loop.body
  (a : Std.U32) (iter : core.ops.range.Range Std.Usize) (b : fp.P)
  («to» : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P × (Slice
    Std.U32)) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some k1 =>
    let i ← Slice.index_usize «to» k1
    let i1 ← lift (a &&& 1023#u32)
    let i2 ← Array.index_usize b k1
    let i3 ← lift (i2 &&& 1023#u32)
    let i4 ← lift (core.num.U32.wrapping_mul i1 i3)
    let i5 ← lift (core.num.U32.wrapping_add i i4)
    let s ← Slice.update «to» k1 i5
    ok (cont (iter1, b, s))

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_shifted]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.Sum.add_shifted_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.U32) (b : fp.P)
  («to» : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, b1, to1) => fp.Sum.add_shifted_loop.body a iter1 b1 to1)
    (iter, b, «to»)

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_shifted]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.Sum.add_shifted
  (self : fp.Sum) (a : Std.U32) (i : Std.Usize) (b : fp.P) :
  Result fp.Sum
  := do
  let i1 ← i + fp.DEGREE
  let («to», index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) self
      { start := i, «end» := i1 }
  let to1 ←
    fp.Sum.add_shifted_loop { start := 0#usize, «end» := fp.DEGREE } a b «to»
  let a1 := index_mut_back to1
  ok a1

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_run]: loop body 1:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.Sum.add_run_loop0_loop0.body
  (x : Std.U32) («from» : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i ← Array.index_usize sum l
    let i1 ← Slice.index_usize «from» l
    let i2 ← lift (i1 &&& 1023#u32)
    let i3 ← lift (core.num.U32.wrapping_mul x i2)
    let i4 ← lift (core.num.U32.wrapping_add i i3)
    let a ← Array.update sum l i4
    ok (cont (iter1, a))

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_run]: loop 1:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.Sum.add_run_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 8#usize)
  (x : Std.U32) («from» : Slice Std.U32) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, sum1) => fp.Sum.add_run_loop0_loop0.body x «from» iter1 sum1)
    (iter, sum)

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_run]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.Sum.add_run_loop0.body
  (V : Std.Usize) (iter : core.ops.range.Range Std.Usize) (a : fp.P)
  (b : fp.Padded) (sum : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P × fp.Padded ×
    (Array Std.U32 8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize a i
    let x ← lift (i1 &&& 1023#u32)
    let i2 ← 8#usize * V
    let i3 ← i2 + 7#usize
    let i4 ← i3 - i
    let i5 ← 8#usize * V
    let i6 ← i5 + 15#usize
    let i7 ← i6 - i
    let «from» ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) b
        { start := i4, «end» := i7 }
    let sum1 ←
      fp.Sum.add_run_loop0_loop0 { start := 0#usize, «end» := 8#usize } sum x
        «from»
    ok (cont (iter1, a, b, sum1))

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_run]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.Sum.add_run_loop0
  (V : Std.Usize) (iter : core.ops.range.Range Std.Usize) (a : fp.P)
  (b : fp.Padded) (sum : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, a1, b1, sum1) => fp.Sum.add_run_loop0.body V iter1 a1 b1 sum1)
    (iter, a, b, sum)

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_run]: loop body 2:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.Sum.add_run_loop1.body
  (V : Std.Usize) (sum : Array Std.U32 8#usize)
  (iter : core.ops.range.Range Std.Usize) (self : fp.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Sum) fp.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let i ← 8#usize * V
    let i1 ← i + l
    let i2 ← Array.index_usize self i1
    let i3 ← Array.index_usize sum l
    let i4 ← lift (core.num.U32.wrapping_add i2 i3)
    let i5 ← 8#usize * V
    let i6 ← i5 + l
    let a ← Array.update self i6 i4
    ok (cont (iter1, a))

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_run]: loop 2:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.Sum.add_run_loop1
  (V : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : fp.Sum)
  (sum : Array Std.U32 8#usize) :
  Result fp.Sum
  := do
  loop
    (fun (iter1, self1) => fp.Sum.add_run_loop1.body V sum iter1 self1)
    (iter, self)

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_run]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.Sum.add_run
  (V : Std.Usize) (FROM : Std.Usize) (TO : Std.Usize) (self : fp.Sum)
  (a : fp.P) (b : fp.Padded) :
  Result fp.Sum
  := do
  let sum := Array.repeat 8#usize 0#u32
  let sum1 ← fp.Sum.add_run_loop0 V { start := FROM, «end» := TO } a b sum
  fp.Sum.add_run_loop1 V { start := 0#usize, «end» := 8#usize } self sum1

/-- [seed_engine::fp::{seed_engine::fp::Sum}::add_product]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.Sum.add_product
  (self : fp.Sum) (a : fp.P) (b : fp.Padded) : Result fp.Sum := do
  let self1 ← fp.Sum.add_run 0#usize 0#usize 8#usize self a b
  let self2 ← fp.Sum.add_run 1#usize 0#usize 16#usize self1 a b
  let self3 ← fp.Sum.add_run 2#usize 0#usize 24#usize self2 a b
  let self4 ← fp.Sum.add_run 3#usize 0#usize 26#usize self3 a b
  let self5 ← fp.Sum.add_run 4#usize 7#usize 26#usize self4 a b
  let self6 ← fp.Sum.add_run 5#usize 15#usize 26#usize self5 a b
  fp.Sum.add_run 6#usize 23#usize 26#usize self6 a b

/-- [seed_engine::fp::add_low]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.add_low_loop.body
  (w : Array Std.U32 53#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 26#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    26#usize)) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let i2 ← i + 1#usize
    let i3 ← Array.index_usize w i2
    let i4 ← lift (core.num.U32.wrapping_add i1 i3)
    let i5 ← fp.reduce i4
    let a ← Array.update out i i5
    ok (cont (iter1, a))

/-- [seed_engine::fp::add_low]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.add_low_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 26#usize)
  (w : Array Std.U32 53#usize) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, out1) => fp.add_low_loop.body w iter1 out1)
    (iter, out)

/-- [seed_engine::fp::add_low]:
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.add_low
  (out : Array Std.U32 26#usize) (w : Array Std.U32 53#usize) :
  Result (Array Std.U32 26#usize)
  := do
  fp.add_low_loop { start := 0#usize, «end» := fp.DEGREE } out w

/-- [seed_engine::fp::high]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.high_loop.body
  (w : Array Std.U32 53#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 26#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    26#usize)) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← fp.DEGREE + 1#usize
    let i2 ← i1 + i
    let i3 ← Array.index_usize w i2
    let i4 ← lift (core.num.U32.wrapping_mul i3 9#u32)
    let i5 ← fp.DEGREE + i
    let i6 ← Array.index_usize w i5
    let i7 ← lift (core.num.U32.wrapping_add i4 i6)
    let a ← Array.update out i i7
    ok (cont (iter1, a))

/-- [seed_engine::fp::high]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.high_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 53#usize)
  (out : Array Std.U32 26#usize) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, out1) => fp.high_loop.body w iter1 out1)
    (iter, out)

/-- [seed_engine::fp::high]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.high
  (w : Array Std.U32 53#usize) : Result (Array Std.U32 26#usize) := do
  let out := Array.repeat 26#usize 0#u32
  fp.high_loop { start := 0#usize, «end» := fp.DEGREE } w out

/-- [seed_engine::fp::reduced]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.reduced_loop.body
  (sum : Array Std.U32 56#usize) (iter : core.ops.range.Range Std.Usize)
  (w : Array Std.U32 53#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    53#usize)) (Array Std.U32 53#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let i1 ← Array.index_usize sum i
    let i2 ← fp.reduce i1
    let i3 ← i + 1#usize
    let a ← Array.update w i3 i2
    ok (cont (iter1, a))

/-- [seed_engine::fp::reduced]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 56#usize)
  (w : Array Std.U32 53#usize) :
  Result (Array Std.U32 53#usize)
  := do
  loop
    (fun (iter1, w1) => fp.reduced_loop.body sum iter1 w1)
    (iter, w)

/-- [seed_engine::fp::reduced]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.reduced
  (sum : Array Std.U32 56#usize) : Result (Array Std.U32 53#usize) := do
  let w := Array.repeat 53#usize 0#u32
  let i ← 2#usize * fp.DEGREE
  fp.reduced_loop { start := 0#usize, «end» := i } sum w

/-- [seed_engine::fp::{seed_engine::fp::Sum}::reduce]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.Sum.reduce (self : fp.Sum) : Result fp.P := do
  let w ← fp.reduced self
  let top ← Array.index_usize w fp.DEGREE
  let w1 ← Array.update w fp.DEGREE 0#u32
  let out ← fp.high w1
  let w2 ← Array.update w1 fp.DEGREE top
  let out1 ← fp.add_low out w2
  ok out1

/-- [seed_engine::fp::{seed_engine::fp::P}::embed]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.embed (a : Std.U32) : Result fp.P := do
  let a1 := fp.P.ZERO
  let a2 ← Array.update a1 0#usize a
  ok a2

/-- [seed_engine::fp::{seed_engine::fp::P}::plus]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.plus_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fp.P) (b : fp.P)
  (out : Array Std.U32 26#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P × fp.P × (Array
    Std.U32 26#usize)) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize b i
    let i3 ← fp.add i1 i2
    let a ← Array.update out i i3
    ok (cont (iter1, self, b, a))

/-- [seed_engine::fp::{seed_engine::fp::P}::plus]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.plus_loop
  (iter : core.ops.range.Range Std.Usize) (self : fp.P) (b : fp.P)
  (out : Array Std.U32 26#usize) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, self1, b1, out1) => fp.P.plus_loop.body iter1 self1 b1 out1)
    (iter, self, b, out)

/-- [seed_engine::fp::{seed_engine::fp::P}::plus]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.plus (self : fp.P) (b : fp.P) : Result fp.P := do
  let out := Array.repeat 26#usize 0#u32
  let out1 ← fp.P.plus_loop { start := 0#usize, «end» := fp.DEGREE } self b out
  ok out1

/-- [seed_engine::fp::{seed_engine::fp::P}::minus]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.minus_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fp.P) (b : fp.P)
  (out : Array Std.U32 26#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P × fp.P × (Array
    Std.U32 26#usize)) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize b i
    let i3 ← fp.sub i1 i2
    let a ← Array.update out i i3
    ok (cont (iter1, self, b, a))

/-- [seed_engine::fp::{seed_engine::fp::P}::minus]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.minus_loop
  (iter : core.ops.range.Range Std.Usize) (self : fp.P) (b : fp.P)
  (out : Array Std.U32 26#usize) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, self1, b1, out1) => fp.P.minus_loop.body iter1 self1 b1 out1)
    (iter, self, b, out)

/-- [seed_engine::fp::{seed_engine::fp::P}::minus]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.minus (self : fp.P) (b : fp.P) : Result fp.P := do
  let out := Array.repeat 26#usize 0#u32
  let out1 ←
    fp.P.minus_loop { start := 0#usize, «end» := fp.DEGREE } self b out
  ok out1

/-- [seed_engine::fp::{seed_engine::fp::P}::scale]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.scale_loop.body
  (a : Std.U32) (iter : core.ops.range.Range Std.Usize) (self : fp.P)
  (out : Array Std.U32 26#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P × (Array Std.U32
    26#usize)) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← fp.mul i1 a
    let a1 ← Array.update out i i2
    ok (cont (iter1, self, a1))

/-- [seed_engine::fp::{seed_engine::fp::P}::scale]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.scale_loop
  (iter : core.ops.range.Range Std.Usize) (self : fp.P) (a : Std.U32)
  (out : Array Std.U32 26#usize) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, self1, out1) => fp.P.scale_loop.body a iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::fp::{seed_engine::fp::P}::scale]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.scale (self : fp.P) (a : Std.U32) : Result fp.P := do
  let out := Array.repeat 26#usize 0#u32
  let out1 ←
    fp.P.scale_loop { start := 0#usize, «end» := fp.DEGREE } self a out
  ok out1

/-- [seed_engine::fp::{seed_engine::fp::P}::padded]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.padded (self : fp.P) : Result fp.Padded := do
  let out ← fp.Padded.Insts.CoreDefaultDefault.default
  let i ← 7#usize + fp.DEGREE
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) out
      { start := 7#usize, «end» := i }
  let s1 ← lift (Array.to_slice self)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
  let a := index_mut_back s2
  ok a

/-- [seed_engine::fp::{seed_engine::fp::P}::times]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.times (self : fp.P) (b : fp.P) : Result fp.P := do
  let sum ← fp.Sum.Insts.CoreDefaultDefault.default
  let p ← fp.P.padded b
  let sum1 ← fp.Sum.add_product sum self p
  fp.Sum.reduce sum1

/-- [seed_engine::fp::{seed_engine::fp::P}::dot]: loop body 1:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.dot_loop0_loop0.body
  (b : Slice fp.P) (run1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (right : Array fp.Padded 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fp.Padded
    16#usize)) (Array fp.Padded 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done right)
  | some i =>
    let i1 ← 16#usize * run1
    let i2 ← i1 + i
    let p ← Slice.index_usize b i2
    let p1 ← fp.P.padded p
    let a ← Array.update right i p1
    ok (cont (iter1, a))

/-- [seed_engine::fp::{seed_engine::fp::P}::dot]: loop 1:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.dot_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice fp.P)
  (right : Array fp.Padded 16#usize) (run1 : Std.Usize) :
  Result (Array fp.Padded 16#usize)
  := do
  loop
    (fun (iter1, right1) => fp.P.dot_loop0_loop0.body b run1 iter1 right1)
    (iter, right)

/-- [seed_engine::fp::{seed_engine::fp::P}::dot]: loop body 2:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.dot_loop0_loop1.body
  (a : Slice fp.P) (right : Array fp.Padded 16#usize) (run1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : fp.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Sum) fp.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← 16#usize * run1
    let i2 ← i1 + i
    let p ← Slice.index_usize a i2
    let p1 ← Array.index_usize right i
    let sum1 ← fp.Sum.add_product sum p p1
    ok (cont (iter1, sum1))

/-- [seed_engine::fp::{seed_engine::fp::P}::dot]: loop 2:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.dot_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Slice fp.P) (sum : fp.Sum)
  (right : Array fp.Padded 16#usize) (run1 : Std.Usize) :
  Result fp.Sum
  := do
  loop
    (fun (iter1, sum1) => fp.P.dot_loop0_loop1.body a right run1 iter1 sum1)
    (iter, sum)

/-- [seed_engine::fp::{seed_engine::fp::P}::dot]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.dot_loop0.body
  (a : Slice fp.P) (b : Slice fp.P) (iter : core.ops.range.Range Std.Usize)
  (out : fp.P) (sum : fp.Sum) (right : Array fp.Padded 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P × fp.Sum ×
    (Array fp.Padded 16#usize)) (fp.P × fp.Sum × (Array fp.Padded 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sum, right))
  | some run1 =>
    let i := Slice.len a
    let i1 ← 16#usize * run1
    let i2 ← i - i1
    let here ←
      if i2 < 16#usize
      then do
           let i3 := Slice.len a
           let i4 ← 16#usize * run1
           i3 - i4
      else ok 16#usize
    let right1 ←
      fp.P.dot_loop0_loop0 { start := 0#usize, «end» := here } b right run1
    let sum1 ←
      fp.P.dot_loop0_loop1 { start := 0#usize, «end» := here } a sum right1
        run1
    let i3 ← run1 + 1#usize
    let i4 ← fp.TERMS / 16#usize
    let i5 ← i3 % i4
    if i5 = 0#usize
    then
      let p ← fp.Sum.reduce sum1
      let out1 ← fp.P.plus out p
      let sum2 ← fp.Sum.Insts.CoreDefaultDefault.default
      ok (cont (iter1, out1, sum2, right1))
    else ok (cont (iter1, out, sum1, right1))

/-- [seed_engine::fp::{seed_engine::fp::P}::dot]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.dot_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice fp.P) (b : Slice fp.P)
  (out : fp.P) (sum : fp.Sum) (right : Array fp.Padded 16#usize) :
  Result (fp.P × fp.Sum × (Array fp.Padded 16#usize))
  := do
  loop
    (fun (iter1, out1, sum1, right1) => fp.P.dot_loop0.body a b iter1 out1 sum1
      right1)
    (iter, out, sum, right)

/-- [seed_engine::fp::{seed_engine::fp::P}::dot]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.dot (a : Slice fp.P) (b : Slice fp.P) : Result fp.P := do
  let sum ← fp.Sum.Insts.CoreDefaultDefault.default
  let p ← fp.Padded.Insts.CoreDefaultDefault.default
  let right := Array.repeat 16#usize p
  let i := Slice.len a
  let i1 ← core.num.Usize.div_ceil i 16#usize
  let (out, sum1, right1) ←
    fp.P.dot_loop0 { start := 0#usize, «end» := i1 } a b fp.P.ZERO sum right
  let i2 := Slice.len a
  let i3 ← if i2 < 16#usize
           then ok (Slice.len a)
           else ok 16#usize
  let (s, _) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice fp.Padded)) right1
      { «end» := i3 }
  let _ ←
    Slice.Insts.ZeroizeZeroize.zeroize fp.Padded.Insts.ZeroizeDefaultIsZeroes s
  let p1 ← fp.Sum.reduce sum1
  fp.P.plus out p1

/-- [seed_engine::fp::{seed_engine::fp::P}::draw]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.draw
  (s : mldsa.keccak.Stream) : Result (fp.P × mldsa.keccak.Stream) := do
  let a := fp.P.ZERO
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let (s2, s3) ← fp.residues s s1
  let a1 := to_slice_mut_back s3
  ok (a1, s2)

/-- [seed_engine::fp::{seed_engine::fp::P}::is_node]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.is_node (self : fp.P) : Result Bool := do
  let i ← Array.index_usize self 0#usize
  if i < 15#u32
  then
    let i1 ← Array.index_usize self 0#usize
    let p ← fp.P.embed i1
    fp.P.Insts.CoreCmpPartialEqP.eq self p
  else ok false

/-- [seed_engine::fp::{seed_engine::fp::P}::basis]: loop body 1:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.basis_loop0_loop0.body
  («at» : fp.P) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (above : fp.P) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P × Std.U32) (fp.P
    × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some m =>
    if m != i
    then
      let i1 ← lift (UScalar.cast .U32 m)
      let p ← fp.P.embed i1
      let p1 ← fp.P.minus «at» p
      let above1 ← fp.P.times above p1
      let i2 ← lift (UScalar.cast .U32 i)
      let i3 ← lift (UScalar.cast .U32 m)
      let i4 ← fp.sub i2 i3
      let below1 ← fp.mul below i4
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [seed_engine::fp::{seed_engine::fp::P}::basis]: loop 1:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.basis_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : fp.P) (i : Std.Usize)
  (above : fp.P) (below : Std.U32) :
  Result (fp.P × Std.U32)
  := do
  loop
    (fun (iter1, above1, below1) => fp.P.basis_loop0_loop0.body «at» i iter1
      above1 below1)
    (iter, above, below)

/-- [seed_engine::fp::{seed_engine::fp::P}::basis]: loop body 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fp.P.basis_loop0.body
  (n : Std.Usize) («at» : fp.P) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P))
    (alloc.vec.Vec fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let above ← fp.P.embed 1#u32
    let (above1, below) ←
      fp.P.basis_loop0_loop0 { start := 0#usize, «end» := n } «at» i above
        1#u32
    let i1 ← fp.inverse below
    let p ← fp.P.scale above1 i1
    let out1 ← alloc.vec.Vec.push out p
    ok (cont (iter1, out1))

/-- [seed_engine::fp::{seed_engine::fp::P}::basis]: loop 0:
    Source: 'seed-engine/src/fp.rs' -/
@[rust_loop]
def _root_.seed_engine.fp.P.basis_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) («at» : fp.P)
  (out : alloc.vec.Vec fp.P) :
  Result (alloc.vec.Vec fp.P)
  := do
  loop
    (fun (iter1, out1) => fp.P.basis_loop0.body n «at» iter1 out1)
    (iter, out)

/-- [seed_engine::fp::{seed_engine::fp::P}::basis]:
    Source: 'seed-engine/src/fp.rs' -/
def _root_.seed_engine.fp.P.basis
  (n : Std.Usize) («at» : fp.P) : Result (alloc.vec.Vec fp.P) := do
  let out := alloc.vec.Vec.with_capacity fp.P n
  fp.P.basis_loop0 { start := 0#usize, «end» := n } n «at» out

end seed_engine
