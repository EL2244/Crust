-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLasting.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLasting.Ext
import Rust.GlazeLasting.Funs.Zq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::zq::four::LANES]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.zq.four.LANES : Std.Usize := 4#usize

/-- [glaze_lasting::zq::four::MOST]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.zq.four.MOST : Std.Usize := 64#usize

/-- [glaze_lasting::zq::four::BITS]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.zq.four.BITS : Std.U32 := 27#u32

/-- [glaze_lasting::zq::four::LOW]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.zq.four.LOW : Result Std.U64 := do let i ← 1#u64 <<< zq.four.BITS
                                                            i - 1#u64

/-- [glaze_lasting::zq::four::OVER]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.zq.four.OVER : Result Std.U64 := 8#u64 * zq.FOLD

/-- [glaze_lasting::zq::four::MULTIPLE]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.zq.four.MULTIPLE : Result (Array Std.U32 5#usize) := do
  let i ← 1#u32 <<< 28#i32
  let i1 ← lift (UScalar.cast .U32 zq.FOLD)
  let i2 ← 16#u32 * i1
  let i3 ← i - i2
  let i4 ← 1#u32 <<< 28#i32
  let i5 ← i4 - 2#u32
  let i6 ← 1#u32 <<< 28#i32
  let i7 ← i6 - 2#u32
  let i8 ← 1#u32 <<< 28#i32
  let i9 ← i8 - 2#u32
  let i10 ← 1#u32 <<< 28#i32
  let i11 ← i10 - 2#u32
  ok (Array.make 5#usize [ i3, i5, i7, i9, i11 ])

/-- [glaze_lasting::zq::four::{impl core::clone::Clone for glaze_lasting::zq::four::Four}::clone]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Four.Insts.CoreCloneClone.clone
  (self : zq.four.Four) : Result zq.four.Four := do
  ok self

/-- Trait implementation: [glaze_lasting::zq::four::{impl core::clone::Clone for glaze_lasting::zq::four::Four}]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.four.Four.Insts.CoreCloneClone : core.clone.Clone zq.four.Four := {
  clone := zq.four.Four.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::zq::four::{impl core::marker::Copy for glaze_lasting::zq::four::Four}]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.four.Four.Insts.CoreMarkerCopy : core.marker.Copy zq.four.Four := {
  cloneInst := zq.four.Four.Insts.CoreCloneClone
}

/-- [glaze_lasting::zq::four::{impl core::default::Default for glaze_lasting::zq::four::Four}::default]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Four.Insts.CoreDefaultDefault.default : Result zq.four.Four := do
  let a ←
    core.default.DefaultArray.default 5#usize (core.default.DefaultArray
      4#usize core.default.DefaultU32)
  ok a

/-- Trait implementation: [glaze_lasting::zq::four::{impl core::default::Default for glaze_lasting::zq::four::Four}]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.four.Four.Insts.CoreDefaultDefault : core.default.Default zq.four.Four
  := {
  default := zq.four.Four.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [glaze_lasting::zq::four::{impl zeroize::DefaultIsZeroes for glaze_lasting::zq::four::Four}]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.four.Four.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  zq.four.Four := {
  coremarkerCopyInst := zq.four.Four.Insts.CoreMarkerCopy
  coredefaultDefaultInst := zq.four.Four.Insts.CoreDefaultDefault
}

/-- [glaze_lasting::zq::four::{impl core::clone::Clone for glaze_lasting::zq::four::Sums}::clone]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Sums.Insts.CoreCloneClone.clone
  (self : zq.four.Sums) : Result zq.four.Sums := do
  ok self

/-- Trait implementation: [glaze_lasting::zq::four::{impl core::clone::Clone for glaze_lasting::zq::four::Sums}]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.four.Sums.Insts.CoreCloneClone : core.clone.Clone zq.four.Sums := {
  clone := zq.four.Sums.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::zq::four::{impl core::marker::Copy for glaze_lasting::zq::four::Sums}]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.four.Sums.Insts.CoreMarkerCopy : core.marker.Copy zq.four.Sums := {
  cloneInst := zq.four.Sums.Insts.CoreCloneClone
}

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::ZERO]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.zq.four.Four.ZERO : zq.four.Four :=
  let a := Array.repeat 4#usize 0#u32
  let a1 := Array.repeat 5#usize a
  a1

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::of]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.of_loop.body
  (x : Array zq.Zq 4#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 4#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    4#usize) 5#usize)) (Array (Array Std.U32 4#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some lane =>
    let z ← Array.index_usize x lane
    let i ← Array.index_usize z 0#usize
    let i1 ← zq.four.LOW
    let i2 ← lift (i &&& i1)
    let (a, index_mut_back) ← Array.index_mut_usize out 0#usize
    let i3 ← lift (UScalar.cast .U32 i2)
    let a1 ← Array.update a lane i3
    let i4 ← Array.index_usize z 0#usize
    let i5 ← i4 >>> 27#i32
    let i6 ← Array.index_usize z 1#usize
    let i7 ← i6 <<< 17#i32
    let i8 ← lift (i5 ||| i7)
    let i9 ← zq.four.LOW
    let i10 ← lift (i8 &&& i9)
    let out1 := index_mut_back a1
    let (a2, index_mut_back1) ← Array.index_mut_usize out1 1#usize
    let i11 ← lift (UScalar.cast .U32 i10)
    let a3 ← Array.update a2 lane i11
    let i12 ← Array.index_usize z 1#usize
    let i13 ← i12 >>> 10#i32
    let i14 ← zq.four.LOW
    let i15 ← lift (i13 &&& i14)
    let out2 := index_mut_back1 a3
    let (a4, index_mut_back2) ← Array.index_mut_usize out2 2#usize
    let i16 ← lift (UScalar.cast .U32 i15)
    let a5 ← Array.update a4 lane i16
    let i17 ← Array.index_usize z 1#usize
    let i18 ← i17 >>> 37#i32
    let i19 ← Array.index_usize z 2#usize
    let i20 ← i19 <<< 7#i32
    let i21 ← lift (i18 ||| i20)
    let i22 ← zq.four.LOW
    let i23 ← lift (i21 &&& i22)
    let out3 := index_mut_back2 a5
    let (a6, index_mut_back3) ← Array.index_mut_usize out3 3#usize
    let i24 ← lift (UScalar.cast .U32 i23)
    let a7 ← Array.update a6 lane i24
    let i25 ← Array.index_usize z 2#usize
    let i26 ← i25 >>> 20#i32
    let out4 := index_mut_back3 a7
    let (a8, index_mut_back4) ← Array.index_mut_usize out4 4#usize
    let i27 ← lift (UScalar.cast .U32 i26)
    let a9 ← Array.update a8 lane i27
    let a10 := index_mut_back4 a9
    ok (cont (iter1, a10))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::of]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.of_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array zq.Zq 4#usize)
  (out : Array (Array Std.U32 4#usize) 5#usize) :
  Result (Array (Array Std.U32 4#usize) 5#usize)
  := do
  loop
    (fun (iter1, out1) => zq.four.Four.of_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::of]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Four.of (x : Array zq.Zq 4#usize) : Result zq.four.Four := do
  let a := Array.repeat 4#usize 0#u32
  let out := Array.repeat 5#usize a
  let out1 ←
    zq.four.Four.of_loop { start := 0#usize, «end» := zq.four.LANES } x out
  ok out1

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::at]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Four.at
  (x : Slice zq.Zq) (first : Std.Usize) : Result zq.four.Four := do
  let four := Array.repeat 4#usize zq.Zq.ZERO
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut four)
  let i ← first + zq.four.LANES
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      zq.Zq) x { start := first, «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice zq.Zq.Insts.CoreMarkerCopy s s1
  let four1 := to_slice_mut_back s2
  zq.four.Four.of four1

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::gather]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.gather_loop.body
  (x : Slice zq.Zq) (first : Std.Usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (four : Array zq.Zq 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    4#usize)) (Array zq.Zq 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some lane =>
    let i ← step * lane
    let i1 ← first + i
    let i2 := Slice.len x
    if i1 < i2
    then
      let i3 ← step * lane
      let i4 ← first + i3
      let z ← Slice.index_usize x i4
      let a ← Array.update four lane z
      ok (cont (iter1, a))
    else ok (cont (iter1, four))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::gather]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.gather_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq) (first : Std.Usize)
  (step : Std.Usize) (four : Array zq.Zq 4#usize) :
  Result (Array zq.Zq 4#usize)
  := do
  loop
    (fun (iter1, four1) => zq.four.Four.gather_loop.body x first step iter1
      four1)
    (iter, four)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::gather]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Four.gather
  (x : Slice zq.Zq) (first : Std.Usize) (step : Std.Usize) :
  Result zq.four.Four
  := do
  let four := Array.repeat 4#usize zq.Zq.ZERO
  let four1 ←
    zq.four.Four.gather_loop { start := 0#usize, «end» := zq.four.LANES } x
      first step four
  zq.four.Four.of four1

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::residues]: loop body 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.residues_loop0_loop0.body
  (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : zq.four.Four) (s : Array Std.U64 5#usize) (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Four × (Array
    Std.U64 5#usize) × Std.U64) (zq.four.Four × (Array Std.U64 5#usize) ×
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, s, carry))
  | some i =>
    let a ← Array.index_usize self i
    let i1 ← Array.index_usize a lane
    let i2 ← lift (UScalar.cast .U64 i1)
    let sum ← lift (core.num.U64.wrapping_add i2 carry)
    let i3 ← zq.four.LOW
    let i4 ← lift (sum &&& i3)
    let carry1 ← sum >>> zq.four.BITS
    let a1 ← Array.update s i i4
    ok (cont (iter1, self, a1, carry1))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::residues]: loop 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.residues_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Four)
  (lane : Std.Usize) (s : Array Std.U64 5#usize) (carry : Std.U64) :
  Result (zq.four.Four × (Array Std.U64 5#usize) × Std.U64)
  := do
  loop
    (fun (iter1, self1, s1, carry1) => zq.four.Four.residues_loop0_loop0.body
      lane iter1 self1 s1 carry1)
    (iter, self, s, carry)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::residues]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.residues_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Four)
  (x : Array (Array Std.U64 4#usize) 3#usize)
  (y : Array (Array Std.U64 4#usize) 3#usize) («over» : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Four × (Array
    (Array Std.U64 4#usize) 3#usize) × (Array (Array Std.U64 4#usize) 3#usize)
    × (Array Std.U64 4#usize)) ((Array (Array Std.U64 4#usize) 3#usize) ×
    (Array (Array Std.U64 4#usize) 3#usize) × (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, «over»))
  | some lane =>
    let s := Array.repeat 5#usize 0#u64
    let (self1, s1, carry) ←
      zq.four.Four.residues_loop0_loop0 { start := 0#usize, «end» := 5#usize }
        self lane s 0#u64
    let i ← Array.index_usize s1 4#usize
    let i1 ← i >>> 24#i32
    let i2 ← carry <<< 3#i32
    let i3 ← lift (i1 ||| i2)
    let i4 ← lift (UScalar.cast .U32 i3)
    let top ← lift (UScalar.cast .U64 i4)
    let i5 ← Array.index_usize s1 0#usize
    let i6 ← Array.index_usize s1 1#usize
    let i7 ← lift (i6 &&& 131071#u64)
    let i8 ← i7 <<< 27#i32
    let i9 ← lift (i5 ||| i8)
    let i10 ← lift (core.num.U64.wrapping_mul top zq.FOLD)
    let a ← lift (core.num.U64.wrapping_add i9 i10)
    let i11 ← Array.index_usize s1 1#usize
    let i12 ← i11 >>> 17#i32
    let i13 ← Array.index_usize s1 2#usize
    let i14 ← i13 <<< 10#i32
    let i15 ← lift (i12 ||| i14)
    let i16 ← Array.index_usize s1 3#usize
    let i17 ← lift (i16 &&& 127#u64)
    let i18 ← i17 <<< 37#i32
    let i19 ← lift (i15 ||| i18)
    let i20 ← a >>> 44#i32
    let b ← lift (core.num.U64.wrapping_add i19 i20)
    let i21 ← Array.index_usize s1 3#usize
    let i22 ← i21 >>> 7#i32
    let i23 ← Array.index_usize s1 4#usize
    let i24 ← lift (i23 &&& 16777215#u64)
    let i25 ← i24 <<< 20#i32
    let i26 ← lift (i22 ||| i25)
    let i27 ← b >>> 44#i32
    let c ← lift (core.num.U64.wrapping_add i26 i27)
    let i28 ← zq.LOW
    let i29 ← lift (a &&& i28)
    let i30 ← zq.LOW
    let i31 ← lift (b &&& i30)
    let (a1, index_mut_back) ← Array.index_mut_usize x 0#usize
    let a2 ← Array.update a1 lane i29
    let x1 := index_mut_back a2
    let (a3, index_mut_back1) ← Array.index_mut_usize x1 1#usize
    let a4 ← Array.update a3 lane i31
    let x2 := index_mut_back1 a4
    let (a5, index_mut_back2) ← Array.index_mut_usize x2 2#usize
    let a6 ← Array.update a5 lane c
    let x3 := index_mut_back2 a6
    let a7 ← Array.index_usize x3 0#usize
    let i32 ← Array.index_usize a7 lane
    let a8 ← lift (core.num.U64.wrapping_add i32 zq.FOLD)
    let a9 ← Array.index_usize x3 1#usize
    let i33 ← Array.index_usize a9 lane
    let i34 ← a8 >>> 44#i32
    let b1 ← lift (core.num.U64.wrapping_add i33 i34)
    let i35 ← b1 >>> 44#i32
    let c1 ← lift (core.num.U64.wrapping_add c i35)
    let i36 ← zq.LOW
    let i37 ← lift (a8 &&& i36)
    let i38 ← zq.LOW
    let i39 ← lift (b1 &&& i38)
    let i40 ← zq.LOW
    let i41 ← lift (c1 &&& i40)
    let (a10, index_mut_back3) ← Array.index_mut_usize y 0#usize
    let a11 ← Array.update a10 lane i37
    let y1 := index_mut_back3 a11
    let (a12, index_mut_back4) ← Array.index_mut_usize y1 1#usize
    let a13 ← Array.update a12 lane i39
    let y2 := index_mut_back4 a13
    let (a14, index_mut_back5) ← Array.index_mut_usize y2 2#usize
    let a15 ← Array.update a14 lane i41
    let i42 ← c1 >>> 44#i32
    let i43 ← core.num.U64.wrapping_neg i42
    let a16 ← Array.update «over» lane i43
    let a17 := index_mut_back5 a15
    ok (cont (iter1, self1, x3, a17, a16))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::residues]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.residues_loop0
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Four)
  (x : Array (Array Std.U64 4#usize) 3#usize)
  (y : Array (Array Std.U64 4#usize) 3#usize) («over» : Array Std.U64 4#usize) :
  Result ((Array (Array Std.U64 4#usize) 3#usize) × (Array (Array Std.U64
    4#usize) 3#usize) × (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, self1, x1, y1, over1) => zq.four.Four.residues_loop0.body
      iter1 self1 x1 y1 over1)
    (iter, self, x, y, «over»)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::residues]: loop body 3:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.residues_loop1_loop0.body
  (x : Array (Array Std.U64 4#usize) 3#usize)
  (y : Array (Array Std.U64 4#usize) 3#usize) («over» : Array Std.U64 4#usize)
  (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array zq.Zq 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    4#usize)) (Array zq.Zq 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize x i
    let i1 ← Array.index_usize a lane
    let i2 ← Array.index_usize «over» lane
    let a1 ← Array.index_usize x i
    let i3 ← Array.index_usize a1 lane
    let a2 ← Array.index_usize y i
    let i4 ← Array.index_usize a2 lane
    let i5 ← lift (i3 ^^^ i4)
    let i6 ← lift (i2 &&& i5)
    let (z, index_mut_back) ← Array.index_mut_usize out lane
    let i7 ← lift (i1 ^^^ i6)
    let a3 ← Array.update z i i7
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::residues]: loop 3:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.residues_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U64 4#usize) 3#usize)
  (y : Array (Array Std.U64 4#usize) 3#usize) («over» : Array Std.U64 4#usize)
  (out : Array zq.Zq 4#usize) (lane : Std.Usize) :
  Result (Array zq.Zq 4#usize)
  := do
  loop
    (fun (iter1, out1) => zq.four.Four.residues_loop1_loop0.body x y «over» lane
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::residues]: loop body 2:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.residues_loop1.body
  (x : Array (Array Std.U64 4#usize) 3#usize)
  (y : Array (Array Std.U64 4#usize) 3#usize) («over» : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array zq.Zq 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    4#usize)) (Array zq.Zq 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some lane =>
    let out1 ←
      zq.four.Four.residues_loop1_loop0 { start := 0#usize, «end» := 3#usize }
        x y «over» out lane
    ok (cont (iter1, out1))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::residues]: loop 2:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.residues_loop1
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U64 4#usize) 3#usize)
  (y : Array (Array Std.U64 4#usize) 3#usize) («over» : Array Std.U64 4#usize)
  (out : Array zq.Zq 4#usize) :
  Result (Array zq.Zq 4#usize)
  := do
  loop
    (fun (iter1, out1) => zq.four.Four.residues_loop1.body x y «over» iter1 out1)
    (iter, out)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::residues]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Four.residues
  (self : zq.four.Four) : Result (Array zq.Zq 4#usize) := do
  let a := Array.repeat 4#usize 0#u64
  let x := Array.repeat 3#usize a
  let a1 := Array.repeat 4#usize 0#u64
  let y := Array.repeat 3#usize a1
  let «over» := Array.repeat 4#usize 0#u64
  let (x1, y1, over1) ←
    zq.four.Four.residues_loop0 { start := 0#usize, «end» := zq.four.LANES }
      self x y «over»
  let over2 ← core.hint.black_box over1
  let out := Array.repeat 4#usize zq.Zq.ZERO
  zq.four.Four.residues_loop1 { start := 0#usize, «end» := zq.four.LANES } x1
    y1 over2 out

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::scatter]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.scatter_loop.body
  (first : Std.Usize) (step : Std.Usize) (four : Array zq.Zq 4#usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.Zq)) (Slice
    zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some lane =>
    let i ← step * lane
    let i1 ← first + i
    let i2 := Slice.len x
    if i1 < i2
    then
      let z ← Array.index_usize four lane
      let i3 ← step * lane
      let i4 ← first + i3
      let s ← Slice.update x i4 z
      ok (cont (iter1, s))
    else ok (cont (iter1, x))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::scatter]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.scatter_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq) (first : Std.Usize)
  (step : Std.Usize) (four : Array zq.Zq 4#usize) :
  Result (Slice zq.Zq)
  := do
  loop
    (fun (iter1, x1) => zq.four.Four.scatter_loop.body first step four iter1
      x1)
    (iter, x)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::scatter]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Four.scatter
  (self : zq.four.Four) (x : Slice zq.Zq) (first : Std.Usize)
  (step : Std.Usize) :
  Result (Slice zq.Zq)
  := do
  let four ← zq.four.Four.residues self
  zq.four.Four.scatter_loop { start := 0#usize, «end» := zq.four.LANES } x
    first step four

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::twice]: loop body 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.twice_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 4#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    4#usize) 5#usize)) (Array (Array Std.U32 4#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some lane =>
    let a ← Array.index_usize out i
    let i1 ← Array.index_usize a lane
    let i2 ← i1 <<< 1#i32
    let (a1, index_mut_back) ← Array.index_mut_usize out i
    let a2 ← Array.update a1 lane i2
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::twice]: loop 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.twice_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 4#usize) 5#usize) (i : Std.Usize) :
  Result (Array (Array Std.U32 4#usize) 5#usize)
  := do
  loop
    (fun (iter1, out1) => zq.four.Four.twice_loop0_loop0.body i iter1 out1)
    (iter, out)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::twice]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.twice_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 4#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    4#usize) 5#usize)) (Array (Array Std.U32 4#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      zq.four.Four.twice_loop0_loop0
        { start := 0#usize, «end» := zq.four.LANES } out i
    ok (cont (iter1, out1))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::twice]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.twice_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 4#usize) 5#usize) :
  Result (Array (Array Std.U32 4#usize) 5#usize)
  := do
  loop
    (fun (iter1, out1) => zq.four.Four.twice_loop0.body iter1 out1)
    (iter, out)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::twice]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Four.twice (self : zq.four.Four) : Result zq.four.Four := do
  let out ←
    zq.four.Four.twice_loop0 { start := 0#usize, «end» := 5#usize } self
  ok out

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::reduce]: loop body 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Sums.reduce_loop0_loop0.body
  (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : zq.four.Sums) (s : Array Std.U64 10#usize) (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Sums × (Array
    Std.U64 10#usize) × Std.U64) (zq.four.Sums × (Array Std.U64 10#usize) ×
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, s, carry))
  | some i =>
    let a ← Array.index_usize self i
    let i1 ← Array.index_usize a lane
    let x ← lift (core.num.U64.wrapping_add i1 carry)
    let i2 ← zq.four.LOW
    let i3 ← lift (x &&& i2)
    let carry1 ← x >>> zq.four.BITS
    let a1 ← Array.update s i i3
    ok (cont (iter1, self, a1, carry1))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::reduce]: loop 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Sums.reduce_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (lane : Std.Usize) (s : Array Std.U64 10#usize) (carry : Std.U64) :
  Result (zq.four.Sums × (Array Std.U64 10#usize) × Std.U64)
  := do
  loop
    (fun (iter1, self1, s1, carry1) => zq.four.Sums.reduce_loop0_loop0.body
      lane iter1 self1 s1 carry1)
    (iter, self, s, carry)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::reduce]: loop body 2:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Sums.reduce_loop0_loop1.body
  (iter : core.ops.range.Range Std.Usize) (s : Array Std.U64 10#usize)
  (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    10#usize) × Std.U64) ((Array Std.U64 10#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, carry))
  | some i =>
    let i1 ← Array.index_usize s i
    let i2 ← i + 5#usize
    let i3 ← Array.index_usize s i2
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← zq.four.OVER
    let i7 ← lift (core.num.U64.wrapping_mul i5 i6)
    let i8 ← lift (core.num.U64.wrapping_add i1 i7)
    let x ← lift (core.num.U64.wrapping_add i8 carry)
    let i9 ← zq.four.LOW
    let i10 ← lift (x &&& i9)
    let carry1 ← x >>> zq.four.BITS
    let a ← Array.update s i i10
    ok (cont (iter1, a, carry1))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::reduce]: loop 2:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Sums.reduce_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (s : Array Std.U64 10#usize)
  (carry : Std.U64) :
  Result ((Array Std.U64 10#usize) × Std.U64)
  := do
  loop
    (fun (iter1, s1, carry1) => zq.four.Sums.reduce_loop0_loop1.body iter1 s1
      carry1)
    (iter, s, carry)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::reduce]: loop body 3:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Sums.reduce_loop0_loop2.body
  (lane : Std.Usize) (s : Array Std.U64 10#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 4#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    4#usize) 5#usize)) (Array (Array Std.U32 4#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize s i
    let (a, index_mut_back) ← Array.index_mut_usize out i
    let i2 ← lift (UScalar.cast .U32 i1)
    let a1 ← Array.update a lane i2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::reduce]: loop 3:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Sums.reduce_loop0_loop2
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 4#usize) 5#usize) (lane : Std.Usize)
  (s : Array Std.U64 10#usize) :
  Result (Array (Array Std.U32 4#usize) 5#usize)
  := do
  loop
    (fun (iter1, out1) => zq.four.Sums.reduce_loop0_loop2.body lane s iter1
      out1)
    (iter, out)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::reduce]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Sums.reduce_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (out : Array (Array Std.U32 4#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Sums × (Array
    (Array Std.U32 4#usize) 5#usize)) (Array (Array Std.U32 4#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some lane =>
    let s := Array.repeat 10#usize 0#u64
    let (self1, s1, carry) ←
      zq.four.Sums.reduce_loop0_loop0 { start := 0#usize, «end» := 9#usize }
        self lane s 0#u64
    let i ← zq.four.LOW
    let i1 ← lift (carry &&& i)
    let a ← Array.update s1 9#usize i1
    let i2 ← carry >>> zq.four.BITS
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← zq.four.OVER
    let top ← lift (core.num.U64.wrapping_mul i4 i5)
    let i6 ← lift (UScalar.cast .U32 top)
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← zq.four.OVER
    let carry1 ← lift (core.num.U64.wrapping_mul i7 i8)
    let (s2, carry2) ←
      zq.four.Sums.reduce_loop0_loop1 { start := 0#usize, «end» := 5#usize } a
        carry1
    let i9 ← Array.index_usize s2 0#usize
    let i10 ← lift (UScalar.cast .U32 carry2)
    let i11 ← lift (UScalar.cast .U64 i10)
    let i12 ← zq.four.OVER
    let i13 ← lift (core.num.U64.wrapping_mul i11 i12)
    let x ← lift (core.num.U64.wrapping_add i9 i13)
    let i14 ← zq.four.LOW
    let i15 ← lift (x &&& i14)
    let (a1, index_mut_back) ← Array.index_mut_usize out 0#usize
    let i16 ← lift (UScalar.cast .U32 i15)
    let a2 ← Array.update a1 lane i16
    let i17 ← Array.index_usize s2 1#usize
    let i18 ← x >>> zq.four.BITS
    let i19 ← lift (core.num.U64.wrapping_add i17 i18)
    let out1 := index_mut_back a2
    let (a3, index_mut_back1) ← Array.index_mut_usize out1 1#usize
    let i20 ← lift (UScalar.cast .U32 i19)
    let a4 ← Array.update a3 lane i20
    let a5 := index_mut_back1 a4
    let out2 ←
      zq.four.Sums.reduce_loop0_loop2 { start := 2#usize, «end» := 5#usize } a5
        lane s2
    ok (cont (iter1, self1, out2))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::reduce]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Sums.reduce_loop0
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (out : Array (Array Std.U32 4#usize) 5#usize) :
  Result (Array (Array Std.U32 4#usize) 5#usize)
  := do
  loop
    (fun (iter1, self1, out1) => zq.four.Sums.reduce_loop0.body iter1 self1
      out1)
    (iter, self, out)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::reduce]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Sums.reduce (self : zq.four.Sums) : Result zq.four.Four := do
  let a := Array.repeat 4#usize 0#u32
  let out := Array.repeat 5#usize a
  let out1 ←
    zq.four.Sums.reduce_loop0 { start := 0#usize, «end» := zq.four.LANES } self
      out
  ok out1

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_product]: loop body 2:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Sums.add_product_loop0_loop0_loop0.body
  (i : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : zq.four.Sums) (a : zq.four.Four) (b : zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Sums ×
    zq.four.Four × zq.four.Four) (zq.four.Sums × zq.four.Four × zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, a, b))
  | some lane =>
    let a1 ← Array.index_usize a i
    let i1 ← Array.index_usize a1 lane
    let i2 ← lift (UScalar.cast .U64 i1)
    let a2 ← Array.index_usize b j
    let i3 ← Array.index_usize a2 lane
    let i4 ← lift (UScalar.cast .U64 i3)
    let term ← lift (core.num.U64.wrapping_mul i2 i4)
    let i5 ← i + j
    let a3 ← Array.index_usize self i5
    let i6 ← Array.index_usize a3 lane
    let i7 ← lift (core.num.U64.wrapping_add i6 term)
    let i8 ← i + j
    let (a4, index_mut_back) ← Array.index_mut_usize self i8
    let a5 ← Array.update a4 lane i7
    let a6 := index_mut_back a5
    ok (cont (iter1, a6, a, b))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_product]: loop 2:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Sums.add_product_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (a : zq.four.Four) (b : zq.four.Four) (i : Std.Usize) (j : Std.Usize) :
  Result (zq.four.Sums × zq.four.Four × zq.four.Four)
  := do
  loop
    (fun (iter1, self1, a1, b1) =>
      zq.four.Sums.add_product_loop0_loop0_loop0.body i j iter1 self1 a1 b1)
    (iter, self, a, b)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_product]: loop body 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Sums.add_product_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (a : zq.four.Four) (b : zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Sums ×
    zq.four.Four × zq.four.Four) (zq.four.Sums × zq.four.Four × zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, a, b))
  | some j =>
    let (self1, a1, b1) ←
      zq.four.Sums.add_product_loop0_loop0_loop0
        { start := 0#usize, «end» := zq.four.LANES } self a b i j
    ok (cont (iter1, self1, a1, b1))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_product]: loop 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Sums.add_product_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (a : zq.four.Four) (b : zq.four.Four) (i : Std.Usize) :
  Result (zq.four.Sums × zq.four.Four × zq.four.Four)
  := do
  loop
    (fun (iter1, self1, a1, b1) => zq.four.Sums.add_product_loop0_loop0.body i
      iter1 self1 a1 b1)
    (iter, self, a, b)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_product]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Sums.add_product_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (a : zq.four.Four) (b : zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Sums ×
    zq.four.Four × zq.four.Four) zq.four.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (self1, a1, b1) ←
      zq.four.Sums.add_product_loop0_loop0
        { start := 0#usize, «end» := 5#usize } self a b i
    ok (cont (iter1, self1, a1, b1))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_product]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Sums.add_product_loop0
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (a : zq.four.Four) (b : zq.four.Four) :
  Result zq.four.Sums
  := do
  loop
    (fun (iter1, self1, a1, b1) => zq.four.Sums.add_product_loop0.body iter1
      self1 a1 b1)
    (iter, self, a, b)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_product]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.four.Sums.add_product
  (self : zq.four.Sums) (a : zq.four.Four) (b : zq.four.Four) :
  Result zq.four.Sums
  := do
  zq.four.Sums.add_product_loop0 { start := 0#usize, «end» := 5#usize } self a
    b

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::ZERO]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.zq.four.Sums.ZERO : zq.four.Sums :=
  let a := Array.repeat 4#usize 0#u64
  let a1 := Array.repeat 9#usize a
  a1

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::times]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Four.times
  (self : zq.four.Four) («by» : zq.four.Four) : Result zq.four.Four := do
  let sums ← zq.four.Sums.add_product zq.four.Sums.ZERO self «by»
  zq.four.Sums.reduce sums

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::both]: loop body 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.both_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (t : zq.four.Four)
  (sum : Array (Array Std.U32 4#usize) 5#usize)
  (less : Array (Array Std.U32 4#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Four × (Array
    (Array Std.U32 4#usize) 5#usize) × (Array (Array Std.U32 4#usize) 5#usize))
    (zq.four.Four × (Array (Array Std.U32 4#usize) 5#usize) × (Array (Array
    Std.U32 4#usize) 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, sum, less))
  | some lane =>
    let a ← Array.index_usize sum i
    let i1 ← Array.index_usize a lane
    let a1 ← Array.index_usize t i
    let i2 ← Array.index_usize a1 lane
    let i3 ← lift (core.num.U32.wrapping_add i1 i2)
    let (a2, index_mut_back) ← Array.index_mut_usize sum i
    let a3 ← Array.update a2 lane i3
    let a4 ← Array.index_usize less i
    let i4 ← Array.index_usize a4 lane
    let a5 ← zq.four.MULTIPLE
    let i5 ← Array.index_usize a5 i
    let i6 ← lift (core.num.U32.wrapping_add i4 i5)
    let a6 ← Array.index_usize t i
    let i7 ← Array.index_usize a6 lane
    let i8 ← lift (core.num.U32.wrapping_sub i6 i7)
    let (a7, index_mut_back1) ← Array.index_mut_usize less i
    let a8 ← Array.update a7 lane i8
    let a9 := index_mut_back1 a8
    let a10 := index_mut_back a3
    ok (cont (iter1, t, a10, a9))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::both]: loop 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.both_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (t : zq.four.Four)
  (sum : Array (Array Std.U32 4#usize) 5#usize)
  (less : Array (Array Std.U32 4#usize) 5#usize) (i : Std.Usize) :
  Result (zq.four.Four × (Array (Array Std.U32 4#usize) 5#usize) × (Array
    (Array Std.U32 4#usize) 5#usize))
  := do
  loop
    (fun (iter1, t1, sum1, less1) => zq.four.Four.both_loop0_loop0.body i iter1
      t1 sum1 less1)
    (iter, t, sum, less)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::both]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Four.both_loop0.body
  (iter : core.ops.range.Range Std.Usize) (t : zq.four.Four)
  (sum : Array (Array Std.U32 4#usize) 5#usize)
  (less : Array (Array Std.U32 4#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Four × (Array
    (Array Std.U32 4#usize) 5#usize) × (Array (Array Std.U32 4#usize) 5#usize))
    ((Array (Array Std.U32 4#usize) 5#usize) × (Array (Array Std.U32 4#usize)
    5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, less))
  | some i =>
    let (t1, sum1, less1) ←
      zq.four.Four.both_loop0_loop0
        { start := 0#usize, «end» := zq.four.LANES } t sum less i
    ok (cont (iter1, t1, sum1, less1))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::both]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Four.both_loop0
  (iter : core.ops.range.Range Std.Usize) (t : zq.four.Four)
  (sum : Array (Array Std.U32 4#usize) 5#usize)
  (less : Array (Array Std.U32 4#usize) 5#usize) :
  Result ((Array (Array Std.U32 4#usize) 5#usize) × (Array (Array Std.U32
    4#usize) 5#usize))
  := do
  loop
    (fun (iter1, t1, sum1, less1) => zq.four.Four.both_loop0.body iter1 t1 sum1
      less1)
    (iter, t, sum, less)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Four}::both]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.Four.both
  (self : zq.four.Four) (t : zq.four.Four) :
  Result (zq.four.Four × zq.four.Four)
  := do
  let (sum, less) ←
    zq.four.Four.both_loop0 { start := 0#usize, «end» := 5#usize } t self self
  ok (sum, less)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_small]: loop body 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Sums.add_small_loop0_loop0.body
  (k : Std.U64) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : zq.four.Sums) (a : zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Sums ×
    zq.four.Four) (zq.four.Sums × zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, a))
  | some lane =>
    let a1 ← Array.index_usize a i
    let i1 ← Array.index_usize a1 lane
    let x ← lift (UScalar.cast .U64 i1)
    let a2 ← Array.index_usize self i
    let i2 ← Array.index_usize a2 lane
    let i3 ← zq.four.LOW
    let i4 ← lift (k &&& i3)
    let i5 ← lift (core.num.U64.wrapping_mul x i4)
    let i6 ← lift (core.num.U64.wrapping_add i2 i5)
    let (a3, index_mut_back) ← Array.index_mut_usize self i
    let a4 ← Array.update a3 lane i6
    let i7 ← i + 1#usize
    let a5 := index_mut_back a4
    let a6 ← Array.index_usize a5 i7
    let i8 ← Array.index_usize a6 lane
    let i9 ← k >>> zq.four.BITS
    let i10 ← zq.four.LOW
    let i11 ← lift (i9 &&& i10)
    let i12 ← lift (core.num.U64.wrapping_mul x i11)
    let i13 ← lift (core.num.U64.wrapping_add i8 i12)
    let i14 ← i + 1#usize
    let (a7, index_mut_back1) ← Array.index_mut_usize a5 i14
    let a8 ← Array.update a7 lane i13
    let a9 := index_mut_back1 a8
    ok (cont (iter1, a9, a))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_small]: loop 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Sums.add_small_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (a : zq.four.Four) (k : Std.U64) (i : Std.Usize) :
  Result (zq.four.Sums × zq.four.Four)
  := do
  loop
    (fun (iter1, self1, a1) => zq.four.Sums.add_small_loop0_loop0.body k i
      iter1 self1 a1)
    (iter, self, a)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_small]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.Sums.add_small_loop0.body
  (k : Std.U64) (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (a : zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Sums ×
    zq.four.Four) zq.four.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (self1, a1) ←
      zq.four.Sums.add_small_loop0_loop0
        { start := 0#usize, «end» := zq.four.LANES } self a k i
    ok (cont (iter1, self1, a1))

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_small]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.Sums.add_small_loop0
  (iter : core.ops.range.Range Std.Usize) (self : zq.four.Sums)
  (a : zq.four.Four) (k : Std.U64) :
  Result zq.four.Sums
  := do
  loop
    (fun (iter1, self1, a1) => zq.four.Sums.add_small_loop0.body k iter1 self1
      a1)
    (iter, self, a)

/-- [glaze_lasting::zq::four::{glaze_lasting::zq::four::Sums}::add_small]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.four.Sums.add_small
  (self : zq.four.Sums) (a : zq.four.Four) (k : Std.U64) :
  Result zq.four.Sums
  := do
  zq.four.Sums.add_small_loop0 { start := 0#usize, «end» := 5#usize } self a k

/-- [glaze_lasting::zq::four::group]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.group_loop0.body
  (x : Slice zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : Slice zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.four.Four))
    (Slice zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← zq.four.LANES * g
    let f ← zq.four.Four.at x i
    let s ← Slice.update out g f
    ok (cont (iter1, s))

/-- [glaze_lasting::zq::four::group]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.group_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (out : Slice zq.four.Four) :
  Result (Slice zq.four.Four)
  := do
  loop
    (fun (iter1, out1) => zq.four.group_loop0.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting::zq::four::group]: loop body 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.group_loop1.body
  (x : Slice zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : Slice zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.four.Four))
    (Slice zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← zq.four.LANES * g
    let f ← zq.four.Four.gather x i 1#usize
    let s ← Slice.update out g f
    ok (cont (iter1, s))

/-- [glaze_lasting::zq::four::group]: loop 1:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.group_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Slice zq.Zq)
  (out : Slice zq.four.Four) :
  Result (Slice zq.four.Four)
  := do
  loop
    (fun (iter1, out1) => zq.four.group_loop1.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting::zq::four::group]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.group
  (x : Slice zq.Zq) (out : Slice zq.four.Four) :
  Result (Slice zq.four.Four)
  := do
  let i := Slice.len x
  let whole ← i / zq.four.LANES
  let out1 ← zq.four.group_loop0 { start := 0#usize, «end» := whole } x out
  let i1 := Slice.len out1
  zq.four.group_loop1 { start := whole, «end» := i1 } x out1

/-- [glaze_lasting::zq::four::products]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.products_loop.body
  (a : Slice zq.four.Four) (b : Slice zq.four.Four)
  (iter : core.ops.range.Range Std.Usize) (sums : zq.four.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Sums)
    zq.four.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let f ← Slice.index_usize a i
    let f1 ← Slice.index_usize b i
    let sums1 ← zq.four.Sums.add_product sums f f1
    ok (cont (iter1, sums1))

/-- [glaze_lasting::zq::four::products]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.products_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice zq.four.Four)
  (sums : zq.four.Sums) (b : Slice zq.four.Four) :
  Result zq.four.Sums
  := do
  loop
    (fun (iter1, sums1) => zq.four.products_loop.body a b iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::zq::four::products]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.products
  (a : Slice zq.four.Four) (b : Slice zq.four.Four) : Result zq.four.Four := do
  let i := Slice.len a
  let b1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      zq.four.Four) b { «end» := i }
  let i1 := Slice.len a
  let sums ←
    zq.four.products_loop { start := 0#usize, «end» := i1 } a zq.four.Sums.ZERO
      b1
  zq.four.Sums.reduce sums

/-- [glaze_lasting::zq::four::dot]: loop body 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.four.dot_loop.body
  (a : Slice zq.four.Four) (b : Slice zq.four.Four)
  (iter : core.ops.range.Range Std.Usize) (out : zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Zq) zq.Zq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some run =>
    let «from» ← zq.four.MOST * run
    let i := Slice.len a
    let i1 ← i - «from»
    let «to» ←
      if i1 < zq.four.MOST
      then ok (Slice.len a)
      else «from» + zq.four.MOST
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        zq.four.Four) a { start := «from», «end» := «to» }
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        zq.four.Four) b { start := «from», «end» := «to» }
    let f ← zq.four.products s s1
    let four ← zq.four.Four.residues f
    let z ← Array.index_usize four 0#usize
    let z1 ← Array.index_usize four 1#usize
    let z2 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z z1
    let z3 ← Array.index_usize four 2#usize
    let z4 ← Array.index_usize four 3#usize
    let z5 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z3 z4
    let z6 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z2 z5
    let out1 ← zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign out z6
    ok (cont (iter1, out1))

/-- [glaze_lasting::zq::four::dot]: loop 0:
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.four.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice zq.four.Four)
  (b : Slice zq.four.Four) (out : zq.Zq) :
  Result zq.Zq
  := do
  loop
    (fun (iter1, out1) => zq.four.dot_loop.body a b iter1 out1)
    (iter, out)

/-- [glaze_lasting::zq::four::dot]:
    Source: 'glaze/lasting/src/zq/four.rs' -/
def _root_.glaze_lasting.zq.four.dot
  (a : Slice zq.four.Four) (b : Slice zq.four.Four) : Result zq.Zq := do
  let i := Slice.len a
  let i1 ← core.num.Usize.div_ceil i zq.four.MOST
  zq.four.dot_loop { start := 0#usize, «end» := i1 } a b zq.Zq.ZERO

end glaze_lasting
