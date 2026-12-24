-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.Layout
import Rust.MoulinLines.Funs.Profile
import Rust.MoulinLines.Funs.Signs
import Rust.MoulinLines.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::sums::add]: loop body 0:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.sums.add_loop.body
  (points : Slice moulin_core.field.Fp) (shift : Std.Usize)
  (bits : Slice Std.U8) (kinds : Slice Std.Usize) (weights : Slice Std.U64)
  (q : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums1 : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums1)
  | some c =>
    let z ← c + shift
    let z1 ← if z < q
             then ok z
             else z - q
    let f ← Slice.index_usize points z1
    let value ← moulin_core.field.Fp.value f
    let i ← signs.bit bits 0#usize c
    let negate ← lift (core.num.U64.wrapping_sub 0#u64 i)
    let i1 ← moulin_core.field.P
    let i2 ← lift (core.num.U64.wrapping_sub i1 value)
    let i3 ← lift (value ^^^ i2)
    let i4 ← lift (negate &&& i3)
    let signed ← lift (value ^^^ i4)
    let i5 ← Slice.index_usize sums1 c
    let i6 ← Slice.index_usize kinds c
    let i7 ← Slice.index_usize weights i6
    let i8 ← lift (core.num.U64.wrapping_mul i7 signed)
    let i9 ← lift (core.num.U64.wrapping_add i5 i8)
    let s ← Slice.update sums1 c i9
    ok (cont (iter1, s))

/-- [moulin_lines::sums::add]: loop 0:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop]
def _root_.moulin_lines.sums.add_loop
  (iter : core.ops.range.Range Std.Usize) (sums1 : Slice Std.U64)
  (points : Slice moulin_core.field.Fp) (shift : Std.Usize)
  (bits : Slice Std.U8) (kinds : Slice Std.Usize) (weights : Slice Std.U64)
  (q : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums2) => sums.add_loop.body points shift bits kinds weights q
      iter1 sums2)
    (iter, sums1)

/-- [moulin_lines::sums::add]:
    Source: 'moulin/lines/src/sums.rs' -/
def _root_.moulin_lines.sums.add
  (sums1 : Slice Std.U64) (points : Slice moulin_core.field.Fp)
  (shift : Std.Usize) (bits : Slice Std.U8) (kinds : Slice Std.Usize)
  (weights : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let q := Slice.len points
  sums.add_loop { start := 0#usize, «end» := q } sums1 points shift bits kinds
    weights q

/-- [moulin_lines::sums::sums]: loop body 0:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.sums.sums_loop.body
  (profile1 : profile.Profile) (q : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) («public» : Slice Std.U8)
  (signs1 : Slice moulin_core.field.Fp) (weights : Slice Std.U64)
  (kinds : Slice Std.Usize) (a3 : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i8 ← a3 * k
    let i9 ← b + i8
    let i10 ← i9 % profile1.prime
    let start ←
      layout.Profile.point
        {
          prime := q,
          levels := i,
          directions := i1,
          mixed := i2,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i3,
          own_long := i4,
          attempts := i5,
          variance := i6,
          noise := i7
        } k i10 0#usize
    let row ←
      signs.Profile.row
        {
          prime := q,
          levels := i,
          directions := i1,
          mixed := i2,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i3,
          own_long := i4,
          attempts := i5,
          variance := i6,
          noise := i7
        } a3 k b
    let i11 ← start + profile1.prime
    let points ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) signs1 { start, «end» := i11 }
    let i12 ←
      signs.Profile.row_bytes
        {
          prime := q,
          levels := i,
          directions := i1,
          mixed := i2,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i3,
          own_long := i4,
          attempts := i5,
          variance := i6,
          noise := i7
        }
    let i13 ← row + i12
    let bits ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) «public» { start := row, «end» := i13 }
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) out
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i14 ← a3 * a3
    let i15 ← i14 * k
    let i16 ← i15 % profile1.prime
    let i17 ← profile.KINDS + 1#usize
    let i18 ← i17 * k
    let i19 ← profile.KINDS + 1#usize
    let i20 ← k + 1#usize
    let i21 ← i19 * i20
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) weights { start := i18, «end» := i21 }
    let s2 ← sums.add s points i16 bits kinds s1
    let v1 := deref_mut_back1 s2
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [moulin_lines::sums::sums]: loop 0:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop]
def _root_.moulin_lines.sums.sums_loop
  (profile1 : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (q : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) («public» : Slice Std.U8)
  (signs1 : Slice moulin_core.field.Fp) (weights : Slice Std.U64)
  (kinds : Slice Std.Usize) (a3 : Std.Usize) (b : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => sums.sums_loop.body profile1 q i i1 i2 a a1 a2 i3 i4
      i5 i6 i7 «public» signs1 weights kinds a3 b iter1 out1)
    (iter, out)

/-- [moulin_lines::sums::sums]:
    Source: 'moulin/lines/src/sums.rs' -/
def _root_.moulin_lines.sums.sums
  (profile1 : profile.Profile) («public» : Slice Std.U8)
  (signs1 : Slice moulin_core.field.Fp) (weights : Slice Std.U64)
  (kinds : Slice Std.Usize) (a : Std.Usize) (b : Std.Usize)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 profile1.prime
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  sums.sums_loop profile1 { start := «from», «end» := «to» } profile1.prime
    profile1.levels profile1.directions profile1.mixed profile1.counts
    profile1.weights profile1.lengths profile1.own_short profile1.own_long
    profile1.attempts profile1.variance profile1.noise «public» signs1 weights
    kinds a b out

/-- [moulin_lines::sums::factors]: loop body 2:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.sums.factors_loop0_loop0_loop0.body
  (q : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) (a3 : Std.Usize)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kinds : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kinds)
  | some c =>
    let i8 ← q * b
    let i9 ← i8 + c
    let i10 ←
      layout.Profile.kind
        {
          prime := q,
          levels := i,
          directions := i1,
          mixed := i2,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i3,
          own_long := i4,
          attempts := i5,
          variance := i6,
          noise := i7
        } a3 i9
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        kinds c
    let kinds1 := index_mut_back i10
    ok (cont (iter1, kinds1))

/-- [moulin_lines::sums::factors]: loop 2:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop]
def _root_.moulin_lines.sums.factors_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (q : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64)
  (kinds : alloc.vec.Vec Std.Usize) (a3 : Std.Usize) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, kinds1) => sums.factors_loop0_loop0_loop0.body q i i1 i2 a a1
      a2 i3 i4 i5 i6 i7 a3 b iter1 kinds1)
    (iter, kinds)

/-- [moulin_lines::sums::factors]: loop body 3:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.sums.factors_loop0_loop0_loop1.body
  (q : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64)
  (signs1 : Slice moulin_core.field.Fp) (scale : moulin_core.field.Fp)
  (kinds : alloc.vec.Vec Std.Usize) (a3 : Std.Usize) (b : Std.Usize)
  (near : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (far : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (short : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (long : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (short, long))
  | some c =>
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        kinds c
    if i8 < profile.KINDS
    then
      let i9 ← q * b
      let i10 ← i9 + c
      let l ←
        layout.Profile.place
          {
            prime := q,
            levels := i,
            directions := i1,
            mixed := i2,
            counts := a,
            weights := a1,
            lengths := a2,
            own_short := i3,
            own_long := i4,
            attempts := i5,
            variance := i6,
            noise := i7
          } a3 i10
      let i11 ←
        layout.Profile.points
          {
            prime := q,
            levels := i,
            directions := i1,
            mixed := i2,
            counts := a,
            weights := a1,
            lengths := a2,
            own_short := i3,
            own_long := i4,
            attempts := i5,
            variance := i6,
            noise := i7
          }
      let i12 ← i11 + l
      let f ← Slice.index_usize signs1 i12
      let i13 ← moulin_core.field.Fp.value f
      let first ← lift (core.num.U64.wrapping_mul i3 i13)
      let i14 ←
        layout.Profile.second
          {
            prime := q,
            levels := i,
            directions := i1,
            mixed := i2,
            counts := a,
            weights := a1,
            lengths := a2,
            own_short := i3,
            own_long := i4,
            attempts := i5,
            variance := i6,
            noise := i7
          }
      let i15 ← i14 + l
      let f1 ← Slice.index_usize signs1 i15
      let i16 ← moulin_core.field.Fp.value f1
      let second ← lift (core.num.U64.wrapping_mul i4 i16)
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) near
      let i17 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v c
      let i18 ← lift (core.num.U64.wrapping_add first i17)
      let f2 ← moulin_core.field.Fp.reduce i18
      let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul scale f2
      let (v1, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) short
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v1 l
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) far
      let i19 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2
          c
      let i20 ← lift (core.num.U64.wrapping_add second i19)
      let f4 ← moulin_core.field.Fp.reduce i20
      let (v3, deref_mut_back1) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) long
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v3 l
      let v4 := index_mut_back1 f4
      let long1 := deref_mut_back1 v4
      let v5 := index_mut_back f3
      let short1 := deref_mut_back v5
      ok (cont (iter1, short1, long1))
    else ok (cont (iter1, short, long))

/-- [moulin_lines::sums::factors]: loop 3:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop]
def _root_.moulin_lines.sums.factors_loop0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (q : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64)
  (signs1 : Slice moulin_core.field.Fp) (scale : moulin_core.field.Fp)
  (short : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (long : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (kinds : alloc.vec.Vec Std.Usize) (a3 : Std.Usize) (b : Std.Usize)
  (near : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (far : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, short1, long1) => sums.factors_loop0_loop0_loop1.body q i i1
      i2 a a1 a2 i3 i4 i5 i6 i7 signs1 scale kinds a3 b near far iter1 short1
      long1)
    (iter, short, long)

/-- [moulin_lines::sums::factors]: loop body 1:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.sums.factors_loop0_loop0.body
  (q : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) («public» : Slice Std.U8)
  (signs1 : Slice moulin_core.field.Fp) (weights : alloc.vec.Vec Std.U64)
  (scale : moulin_core.field.Fp) (a3 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (short : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (long : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (kinds : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec Std.Usize)) ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (short, long, kinds))
  | some b =>
    let kinds1 ←
      sums.factors_loop0_loop0_loop0 { start := 0#usize, «end» := q } q i i1 i2
        a a1 a2 i3 i4 i5 i6 i7 kinds a3 b
    let s := alloc.vec.Vec.deref weights
    let s1 := alloc.vec.Vec.deref kinds1
    let near ←
      sums.sums
        {
          prime := q,
          levels := i,
          directions := i1,
          mixed := i2,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i3,
          own_long := i4,
          attempts := i5,
          variance := i6,
          noise := i7
        } «public» signs1 s s1 a3 b 0#usize profile.SHORT
    let s2 := alloc.vec.Vec.deref weights
    let s3 := alloc.vec.Vec.deref kinds1
    let far ←
      sums.sums
        {
          prime := q,
          levels := i,
          directions := i1,
          mixed := i2,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i3,
          own_long := i4,
          attempts := i5,
          variance := i6,
          noise := i7
        } «public» signs1 s2 s3 a3 b profile.SHORT i
    let (short1, long1) ←
      sums.factors_loop0_loop0_loop1 { start := 0#usize, «end» := q } q i i1 i2
        a a1 a2 i3 i4 i5 i6 i7 signs1 scale short long kinds1 a3 b near far
    ok (cont (iter1, short1, long1, kinds1))

/-- [moulin_lines::sums::factors]: loop 1:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop]
def _root_.moulin_lines.sums.factors_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (q : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) («public» : Slice Std.U8)
  (signs1 : Slice moulin_core.field.Fp) (weights : alloc.vec.Vec Std.U64)
  (scale : moulin_core.field.Fp)
  (short : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (long : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (kinds : alloc.vec.Vec Std.Usize) (a3 : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, short1, long1, kinds1) => sums.factors_loop0_loop0.body q i i1
      i2 a a1 a2 i3 i4 i5 i6 i7 «public» signs1 weights scale a3 iter1 short1
      long1 kinds1)
    (iter, short, long, kinds)

/-- [moulin_lines::sums::factors]: loop body 0:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.sums.factors_loop0.body
  (q : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) («public» : Slice Std.U8)
  (signs1 : Slice moulin_core.field.Fp) (weights : alloc.vec.Vec Std.U64)
  (scale : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (short : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (long : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (kinds : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec Std.Usize)) ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (short, long))
  | some a3 =>
    let (short1, long1, kinds1) ←
      sums.factors_loop0_loop0 { start := 0#usize, «end» := q } q i i1 i2 a a1
        a2 i3 i4 i5 i6 i7 «public» signs1 weights scale short long kinds a3
    ok (cont (iter1, short1, long1, kinds1))

/-- [moulin_lines::sums::factors]: loop 0:
    Source: 'moulin/lines/src/sums.rs' -/
@[rust_loop]
def _root_.moulin_lines.sums.factors_loop0
  (iter : core.ops.range.Range Std.Usize) (q : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i3 : Std.U64) (i4 : Std.U64)
  (i5 : Std.Usize) (i6 : Std.U64) (i7 : Std.U64) («public» : Slice Std.U8)
  (signs1 : Slice moulin_core.field.Fp) (weights : alloc.vec.Vec Std.U64)
  (scale : moulin_core.field.Fp)
  (short : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (long : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (kinds : alloc.vec.Vec Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, short1, long1, kinds1) => sums.factors_loop0.body q i i1 i2 a
      a1 a2 i3 i4 i5 i6 i7 «public» signs1 weights scale iter1 short1 long1
      kinds1)
    (iter, short, long, kinds)

/-- [moulin_lines::sums::factors]:
    Source: 'moulin/lines/src/sums.rs' -/
def _root_.moulin_lines.sums.factors
  (profile1 : profile.Profile) («public» : Slice Std.U8)
  (signs1 : Slice moulin_core.field.Fp) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let i := Slice.len «public»
  let i1 ← signs.Profile.public_bytes profile1
  massert (i = i1)
  let i2 := Slice.len signs1
  let i3 ← layout.Profile.outer profile1
  massert (i2 >= i3)
  let weights ← layout.Profile.level_weights profile1
  let f ← moulin_core.field.Fp.reduce profile.DIVISOR
  let scale ← moulin_core.field.Fp.inv f
  let i4 ← layout.Profile.lines profile1
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i4
  let short ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i5 ← layout.Profile.lines profile1
  let v1 ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i5
  let long ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let kinds ← alloc.vec.from_elem core.clone.CloneUsize 0#usize profile1.prime
  sums.factors_loop0 { start := 0#usize, «end» := profile1.directions }
    profile1.prime profile1.levels profile1.directions profile1.mixed
    profile1.counts profile1.weights profile1.lengths profile1.own_short
    profile1.own_long profile1.attempts profile1.variance profile1.noise
    «public» signs1 weights scale short long kinds

end moulin_lines
