-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hadamard
import Rust.MoulinMajorityFull.Funs.PackedLayout
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::units::LIFT]
    Source: 'moulin/majority-full/src/packed/units.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.packed.units.LIFT : Result Std.I64 := do
  let i ← field.P
  let i1 ← i <<< 8#i32
  ok (UScalar.hcast .I64 i1)

/-- [moulin_majority_full::packed::units::unit_width]:
    Source: 'moulin/majority-full/src/packed/units.rs' -/
def _root_.moulin_majority_full.packed.units.unit_width (k : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil hadamard.SYLVESTER k

/-- [moulin_majority_full::packed::units::mix_units]: loop body 1:
    Source: 'moulin/majority-full/src/packed/units.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.units.mix_units_loop0_loop0.body
  (k : Std.Usize) (x : Slice field.Fp) (c : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (row : secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec Std.I64))) (secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some p =>
    let i ← c * k
    let i1 ← i * u
    let i2 ← i1 + p
    let i3 ← packed.layout.unit_place k i2
    let f ← Slice.index_usize x i3
    let i4 ← field.Fp.centred f
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) row
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        p
    let v1 := index_mut_back i4
    let row1 := deref_mut_back v1
    ok (cont (iter1, row1))

/-- [moulin_majority_full::packed::units::mix_units]: loop 1:
    Source: 'moulin/majority-full/src/packed/units.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.units.mix_units_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (x : Slice field.Fp)
  (c : Std.Usize) (row : secret.Secret (alloc.vec.Vec Std.I64)) (u : Std.Usize)
  :
  Result (secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, row1) => packed.units.mix_units_loop0_loop0.body k x c u iter1
      row1)
    (iter, row)

/-- [moulin_majority_full::packed::units::mix_units]: loop body 2:
    Source: 'moulin/majority-full/src/packed/units.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.units.mix_units_loop0_loop1.body
  (k : Std.Usize) (factor : field.Fp) (c : Std.Usize)
  (row : secret.Secret (alloc.vec.Vec Std.I64)) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some p =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) row
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v p
    let i1 ← packed.units.LIFT
    let i2 ← lift (core.num.I64.wrapping_add i i1)
    let i3 ← lift (IScalar.hcast .U64 i2)
    let f ← field.Fp.reduce i3
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f factor
    let i4 ← c * k
    let i5 ← i4 * u
    let i6 ← i5 + p
    let i7 ← packed.layout.unit_place k i6
    let s ← Slice.update x i7 f1
    ok (cont (iter1, s))

/-- [moulin_majority_full::packed::units::mix_units]: loop 2:
    Source: 'moulin/majority-full/src/packed/units.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.units.mix_units_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (x : Slice field.Fp)
  (factor : field.Fp) (c : Std.Usize)
  (row : secret.Secret (alloc.vec.Vec Std.I64)) (u : Std.Usize) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1) => packed.units.mix_units_loop0_loop1.body k factor c row
      u iter1 x1)
    (iter, x)

/-- [moulin_majority_full::packed::units::mix_units]: loop body 0:
    Source: 'moulin/majority-full/src/packed/units.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.units.mix_units_loop0.body
  (k : Std.Usize) (factor : field.Fp) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp)
  (row : secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp) ×
    (secret.Secret (alloc.vec.Vec Std.I64))) (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some u =>
    let row1 ←
      packed.units.mix_units_loop0_loop0
        { start := 0#usize, «end» := hadamard.SYLVESTER } k x c row u
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) row1
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← hadamard.sylvester s
    let v1 := deref_mut_back1 s1
    let row2 := deref_mut_back v1
    let x1 ←
      packed.units.mix_units_loop0_loop1
        { start := 0#usize, «end» := hadamard.SYLVESTER } k x factor c row2 u
    ok (cont (iter1, x1, row2))

/-- [moulin_majority_full::packed::units::mix_units]: loop 0:
    Source: 'moulin/majority-full/src/packed/units.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.units.mix_units_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (x : Slice field.Fp)
  (factor : field.Fp) (c : Std.Usize)
  (row : secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1, row1) => packed.units.mix_units_loop0.body k factor c
      iter1 x1 row1)
    (iter, x, row)

/-- [moulin_majority_full::packed::units::mix_units]:
    Source: 'moulin/majority-full/src/packed/units.rs' -/
def _root_.moulin_majority_full.packed.units.mix_units
  (k : Std.Usize) (x : Slice field.Fp) (factor : field.Fp) :
  Result (Slice field.Fp)
  := do
  let c ← packed.units.unit_width k
  massert (k >= 2#usize)
  let i := Slice.len x
  let i1 ← c * k
  let i2 ← i % i1
  massert (i2 = 0#usize)
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 hadamard.SYLVESTER
  let row ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  let i3 := Slice.len x
  let i4 ← c * k
  let i5 ← i3 / i4
  packed.units.mix_units_loop0 { start := 0#usize, «end» := i5 } k x factor c
    row

/-- [moulin_majority_full::packed::units::OVER_256]
    Source: 'moulin/majority-full/src/packed/units.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.packed.units.OVER_256 : Result field.Fp := do
  let i ← field.P
  let i1 ← i - 1#u64
  let i2 ← lift (UScalar.cast .U64 hadamard.SYLVESTER)
  let i3 ← i1 / i2
  let i4 ← field.P
  let i5 ← i4 - i3
  field.Fp.residue i5

end moulin_majority_full
