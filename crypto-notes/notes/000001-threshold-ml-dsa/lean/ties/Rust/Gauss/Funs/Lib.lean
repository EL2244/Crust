-- Written by code/translate.sh from the crate gauss. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gauss.Types
import Rust.Gauss.Models
import Rust.Gauss.Funs.Sampler
import Rust.Gauss.Funs.Width
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gauss

variable [X : Ext]

/-- [gauss::{gauss::Shape}::new]:
    Source: 'common/gauss/src/lib.rs' -/
def _root_.gauss.Shape.new
  (one : (Std.U64 × Std.U64)) (two : (Std.U64 × Std.U64)) (l : Std.Usize)
  (k : Std.Usize) :
  Result Shape
  := do
  let (i, i1) := one
  let one1 ← width.Width.new i i1
  let (i2, i3) := two
  let two1 ← width.Width.new i2 i3
  let i4 ← l + k
  let lanes ← 4#usize * i4
  massert (44#usize <= lanes)
  massert (lanes <= 60#usize)
  massert (two1.levels <= 10#usize)
  let i5 ← 48#usize * lanes
  let i6 ← i5 + 177#usize
  let i7 ← l * one1.bits
  let i8 ← k * two1.bits
  let i9 ← i7 + i8
  let i10 ← 4#usize * i9
  let i11 ← i6 + i10
  let i12 ← lanes / 8#usize
  let i13 ← 1088#usize * i12
  massert (i11 <= i13)
  ok { one := one1, two := two1, l, k }

/-- [gauss::{gauss::Shape}::blocks]:
    Source: 'common/gauss/src/lib.rs' -/
def _root_.gauss.Shape.blocks (self : Shape) : Result Std.Usize := do
  let i ← self.l + self.k
  let i1 ← i / 2#usize
  64#usize * i1

/-- [gauss::{gauss::Shape}::sample]:
    Source: 'common/gauss/src/lib.rs' -/
def _root_.gauss.Shape.sample
  (self : Shape) (blocks : Slice (Array Std.U8 136#usize))
  (one : Slice (Array Std.I32 256#usize))
  (two : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)) × (Slice (Array Std.I32
    256#usize)))
  := do
  let i := Slice.len blocks
  let i1 ← Shape.blocks self
  massert (i = i1)
  let i2 := Slice.len one
  massert (i2 = self.l)
  let i3 := Slice.len two
  massert (i3 = self.k)
  let (b, one1, two1) ← sampler.sample self.one self.two blocks one two
  ok (¬ b, one1, two1)

/-- [gauss::alias_table]:
    Source: 'common/gauss/src/lib.rs' -/
def alias_table
  (num : Std.U64) (den : Std.U64) : Result (Array Std.U128 256#usize) := do
  width.alias_table num den

/-- [gauss::{gauss::Planes}::new]:
    Source: 'common/gauss/src/lib.rs' -/
def _root_.gauss.Planes.new
  (variance : (Std.U64 × Std.U64)) (l : Std.Usize) : Result Planes := do
  let (i, i1) := variance
  let one ← width.Width.new i i1
  let ri ← core.ops.range.RangeInclusive.new 1#usize 15#usize
  let b ←
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri l
  massert b
  let i2 ← 48#usize * 4#usize
  let i3 ← i2 * l
  let i4 ← i3 + 177#usize
  let i5 ← 4#usize * l
  let i6 ← i5 * one.bits
  let i7 ← i4 + i6
  massert (i7 <= sampler.PLANES)
  ok { one, l }

/-- [gauss::{gauss::Planes}::words]:
    Source: 'common/gauss/src/lib.rs' -/
def _root_.gauss.Planes.words (self : Planes) : Result Std.Usize := do
  let i ← 48#usize * 4#usize
  let i1 ← i * self.l
  let i2 ← i1 + 177#usize
  let i3 ← 4#usize * self.l
  let i4 ← i3 * self.one.bits
  i2 + i4

/-- [gauss::{gauss::Planes}::sample]:
    Source: 'common/gauss/src/lib.rs' -/
def _root_.gauss.Planes.sample
  (self : Planes) (planes : Slice Std.U64)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let i := Slice.len planes
  let i1 ← Planes.words self
  massert (i >= i1)
  let i2 := Slice.len out
  massert (i2 = self.l)
  let i3 ← Planes.words self
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) planes { «end» := i3 }
  let (b, out1) ← sampler.sample_planes self.one s out
  ok (¬ b, out1)

end gauss
