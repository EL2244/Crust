-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
import Rust.FrazilLarge.Funs.Profile
import Rust.FrazilLarge.Funs.View
import Rust.FrazilLarge.Funs.ZeroizeSrcLib
import Rust.MoulinCore.Models.Hash
import Rust.Std.Extra.Isqrt
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::commit::OVER]
    Source: 'frazil-large/src/commit.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.commit.OVER : Result Std.U128 := do
  let i ← 1#u128 <<< 64#i32
  let i1 ← lift (UScalar.cast .U128 mldsa.ring.Q)
  let i2 ← i / i1
  i2 + 1#u128

/-- [frazil_large::commit::square]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.square (i : Std.Usize) : Result Std.U128 := do
  let a ← moulin_core.gauss.WEIGHTS
  let i1 ← Array.index_usize a i
  let i2 ← lift (UScalar.cast .U128 i1)
  let a1 ← moulin_core.gauss.WEIGHTS
  let i3 ← Array.index_usize a1 i
  let i4 ← lift (UScalar.cast .U128 i3)
  i2 * i4

/-- [frazil_large::commit::chain]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.chain_loop.body
  (least : Std.U128) (draws : Std.Usize) (sum : Std.U128) :
  Result (ControlFlow (Std.Usize × Std.U128) (Std.Usize × Std.U128))
  := do
  let i ← commit.square draws
  let i1 ← sum + i
  if i1 < least
  then
    let i2 ← commit.square draws
    let sum1 ← sum + i2
    let draws1 ← draws + 1#usize
    ok (cont (draws1, sum1))
  else ok (done (draws, sum))

/-- [frazil_large::commit::chain]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.chain_loop
  (least : Std.U128) (draws : Std.Usize) (sum : Std.U128) :
  Result (Std.Usize × Std.U128)
  := do
  loop
    (fun (draws1, sum1) => commit.chain_loop.body least draws1 sum1)
    (draws, sum)

/-- [frazil_large::commit::chain]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.chain
  (least : Std.U128) : Result moulin_core.gauss.widths.Gaussian := do
  let (draws, sum) ← commit.chain_loop least 0#usize 0#u128
  let i ← least - sum
  let i1 ← i - 1#u128
  let i2 ← core.num.U128.isqrt i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← i3 + 1#u64
  moulin_core.gauss.Gaussian.plus draws i4

/-- [frazil_large::commit::noise]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.noise
  (part : Std.Usize) (h : Std.Usize) :
  Result moulin_core.gauss.widths.Gaussian
  := do
  let hidden ←
    Array.index_usize (Array.make 2#usize [ 260#u128, 170#u128 ]) part
  let i ← Array.index_usize (Array.make 2#usize [ 516#u128, 86#u128 ]) part
  let i1 ← lift (UScalar.cast .U128 mldsa.ring.Q)
  let step ← i * i1
  let i2 ← 3200#u128 * 1183#u128
  let i3 ← i2 * 1183#u128
  let i4 ← 100#u128 * 1200#u128
  let i5 ← i4 * 1200#u128
  let smooth ← Array.index_usize (Array.make 2#usize [ i3, i5 ]) part
  let i6 ← hidden * step
  let i7 ← i6 * step
  let i8 ← smooth <<< 34#i32
  let i9 ← i7 + i8
  let i10 ← lift (UScalar.cast .U128 h)
  let i11 ← 17424#u128 * i10
  let i12 ← core.num.U128.div_ceil i9 i11
  commit.chain i12

/-- [frazil_large::commit::places]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.places_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize)
  (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (part : Std.Usize) (attempt : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i6 ← attempt + k
    let b4 ←
      profile.Profile.sends
        {
          t := i,
          terms := { n := i1, f := i2, slots := i3, base := i4, numbers := a },
          panels := a1,
          digits := i5,
          chain := b,
          groups := b1,
          absent := b2,
          few := b3
        } part i6 j
    if b4
    then
      let (_, i7) ←
        profile.Profile.piece
          {
            t := i,
            terms :=
              { n := i1, f := i2, slots := i3, base := i4, numbers := a },
            panels := a1,
            digits := i5,
            chain := b,
            groups := b1,
            absent := b2,
            few := b3
          } part k
      let (i8, _) ←
        profile.Profile.piece
          {
            t := i,
            terms :=
              { n := i1, f := i2, slots := i3, base := i4, numbers := a },
            panels := a1,
            digits := i5,
            chain := b,
            groups := b1,
            absent := b2,
            few := b3
          } part k
      let i9 ← i7 - i8
      let sum1 ← sum + i9
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [frazil_large::commit::places]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.places_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (part : Std.Usize)
  (attempt : Std.Usize) (j : Std.Usize) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => commit.places_loop.body i i1 i2 i3 i4 a a1 i5 b b1 b2
      b3 part attempt j iter1 sum1)
    (iter, sum)

/-- [frazil_large::commit::places]:
    Source: 'frazil-large/src/commit.rs' -/
@[reducible]
def _root_.frazil_large.commit.places
  (p : profile.Profile) (part : Std.Usize) (attempt : Std.Usize)
  (j : Std.Usize) :
  Result Std.Usize
  := do
  commit.places_loop { start := 0#usize, «end» := p.terms.n } p.t p.terms.n
    p.terms.f p.terms.slots p.terms.base p.terms.numbers p.panels p.digits
    p.chain p.groups p.absent p.few part attempt j 0#usize

/-- [frazil_large::commit::sent_bytes]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.sent_bytes
  (p : profile.Profile) (attempt : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← commit.places p 0#usize attempt j
  let i1 ← seed_engine.wire.bytes i 23#usize
  let i2 ← commit.places p 1#usize attempt j
  let i3 ← seed_engine.wire.bytes i2 p.digits
  i1 + i3

/-- [frazil_large::commit::{frazil_large::commit::Weights}::new]: loop body 1:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.Weights.new_loop0_loop0.body
  (p : profile.Profile) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (panel : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done panel)
  | some i =>
    let i1 ← first + i
    let i2 ← i1 % p.terms.n
    let panel1 ← alloc.vec.Vec.push panel i2
    ok (cont (iter1, panel1))

/-- [frazil_large::commit::{frazil_large::commit::Weights}::new]: loop 1:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.Weights.new_loop0_loop0
  (p : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (first : Std.Usize) (panel : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, panel1) => commit.Weights.new_loop0_loop0.body p first iter1
      panel1)
    (iter, panel)

/-- [frazil_large::commit::{frazil_large::commit::Weights}::new]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.Weights.new_loop0.body
  (p : profile.Profile) (i : Std.Usize) (n : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (a1 : Array Std.Usize 2#usize) (i4 : Std.Usize) (b : Bool) (b1 : Bool)
  (b2 : Bool) (b3 : Bool) (part : Std.Usize) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U64 8#usize))) × (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U64 8#usize)))) ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U64
    8#usize))) × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some first =>
    let i5 ← Array.index_usize a1 part
    let panel := alloc.vec.Vec.with_capacity Std.Usize i5
    let sends ←
      profile.Profile.sends
        {
          t := i,
          terms := { n, f := i1, slots := i2, base := i3, numbers := a },
          panels := a1,
          digits := i4,
          chain := b,
          groups := b1,
          absent := b2,
          few := b3
        } part first me
    let i6 ← if sends
             then Array.index_usize a1 part
             else ok 0#usize
    let panel1 ←
      commit.Weights.new_loop0_loop0 p { start := 0#usize, «end» := i6 } first
        panel
    let s := alloc.vec.Vec.deref panel1
    if sends
    then
      let v2 ←
        view.weights large_engine.base.Small.Insts.Large_engineBaseBaseU32
          {
            t := i,
            terms := { n, f := i1, slots := i2, base := i3, numbers := a },
            panels := a1,
            digits := i4,
            chain := b,
            groups := b1,
            absent := b2,
            few := b3
          } s me i2
      let v3 ← alloc.vec.Vec.push v v2
      let s1 := alloc.vec.Vec.deref panel1
      let i7 ←
        profile.Profile.turns
          {
            t := i,
            terms := { n, f := i1, slots := i2, base := i3, numbers := a },
            panels := a1,
            digits := i4,
            chain := b,
            groups := b1,
            absent := b2,
            few := b3
          }
      let v4 ←
        view.weights large_engine.base.Q.Insts.Large_engineBaseBaseU32
          {
            t := i,
            terms := { n, f := i1, slots := i2, base := i3, numbers := a },
            panels := a1,
            digits := i4,
            chain := b,
            groups := b1,
            absent := b2,
            few := b3
          } s1 me i7
      let v5 ← alloc.vec.Vec.push v1 v4
      ok (cont (iter1, v3, v5))
    else
      let v2 ←
        view.weights large_engine.base.Small.Insts.Large_engineBaseBaseU32
          {
            t := i,
            terms := { n, f := i1, slots := i2, base := i3, numbers := a },
            panels := a1,
            digits := i4,
            chain := b,
            groups := b1,
            absent := b2,
            few := b3
          } s me 0#usize
      let v3 ← alloc.vec.Vec.push v v2
      let s1 := alloc.vec.Vec.deref panel1
      let v4 ←
        view.weights large_engine.base.Q.Insts.Large_engineBaseBaseU32
          {
            t := i,
            terms := { n, f := i1, slots := i2, base := i3, numbers := a },
            panels := a1,
            digits := i4,
            chain := b,
            groups := b1,
            absent := b2,
            few := b3
          } s1 me 0#usize
      let v5 ← alloc.vec.Vec.push v1 v4
      ok (cont (iter1, v3, v5))

/-- [frazil_large::commit::{frazil_large::commit::Weights}::new]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.Weights.new_loop0
  (p : profile.Profile) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (n : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (part : Std.Usize)
  (me : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize))) ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize))))
  := do
  loop
    (fun (iter1, v2, v3) => commit.Weights.new_loop0.body p i n i1 i2 i3 a a1
      i4 b b1 b2 b3 part me iter1 v2 v3)
    (iter, v, v1)

/-- [frazil_large::commit::{frazil_large::commit::Weights}::new]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.Weights.new
  (p : profile.Profile) (part : Std.Usize) (me : Std.Usize) :
  Result commit.Weights
  := do
  let (v, v1) ←
    commit.Weights.new_loop0 p { start := 0#usize, «end» := p.terms.n } 
      p.t p.terms.n p.terms.f p.terms.slots p.terms.base p.terms.numbers
      p.panels p.digits p.chain p.groups p.absent p.few part me
      (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U64 8#usize)))
      (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U64 8#usize)))
  ok { ring := v, residues := v1 }

/-- [frazil_large::commit::reader]: loop body 1:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.reader_loop0_loop0.body
  (lane : Std.Usize) (column : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let a ← Array.index_usize large_engine.points.OUT lane
    let i ← Array.index_usize a c
    let i1 ← Array.index_usize column c
    let i2 ← large_engine.base.Small.Insts.Large_engineBaseBaseU32.mul i i1
    let sum1 ← large_engine.base.Small.Insts.Large_engineBaseBaseU32.add sum i2
    ok (cont (iter1, sum1))

/-- [frazil_large::commit::reader]: loop 1:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.reader_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (lane : Std.Usize)
  (column : Array Std.U64 8#usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => commit.reader_loop0_loop0.body lane column iter1
      sum1)
    (iter, sum)

/-- [frazil_large::commit::reader]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.reader_loop0.body
  (lane : Std.Usize) (scale : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 8#usize) (column : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize) × (Array Std.U64 8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let sum ←
      commit.reader_loop0_loop0 { start := 0#usize, «end» := 8#usize } lane
        column 0#u64
    let i ← large_engine.base.Small.Insts.Large_engineBaseBaseU32.mul sum scale
    let i1 ← lift (UScalar.cast .U32 i)
    let column1 ←
      large_engine.points.double
        large_engine.base.Small.Insts.Large_engineBaseBaseU32 column
    let a ← Array.update out d i1
    ok (cont (iter1, a, column1))

/-- [frazil_large::commit::reader]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.reader_loop0
  (iter : core.ops.range.Range Std.Usize) (lane : Std.Usize) (scale : Std.U64)
  (out : Array Std.U32 8#usize) (column : Array Std.U64 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1, column1) => commit.reader_loop0.body lane scale iter1
      out1 column1)
    (iter, out, column)

/-- [frazil_large::commit::reader]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.reader
  (weight : Array Std.U64 8#usize) (lane : Std.Usize) (scale : Std.U64) :
  Result (Array Std.U32 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u32
  commit.reader_loop0 { start := 0#usize, «end» := 8#usize } lane scale out
    weight

/-- [frazil_large::commit::masked]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.masked_loop.body
  («by» : Slice (Array Std.U64 8#usize)) (row : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let a ← Slice.index_usize «by» s
    let i ← Array.index_usize a 0#usize
    let i1 := Slice.len «by»
    let i2 ← i1 - 1#usize
    let i3 ← i2 - s
    let i4 ← Slice.index_usize row i3
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← lift (core.num.U64.wrapping_mul i i5)
    let sum1 ← lift (core.num.U64.wrapping_add sum i6)
    ok (cont (iter1, sum1))

/-- [frazil_large::commit::masked]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.masked_loop
  (iter : core.ops.range.Range Std.Usize)
  («by» : Slice (Array Std.U64 8#usize)) (row : Slice Std.U32) (sum : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => commit.masked_loop.body «by» row iter1 sum1)
    (iter, sum)

/-- [frazil_large::commit::masked]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.masked
  (p : profile.Profile) (part : Std.Usize)
  («by» : Slice (Array Std.U64 8#usize)) (wire : Slice Std.U32) (i : Std.Usize)
  :
  Result Std.U32
  := do
  if part = 0#usize
  then
    let i1 ← profile.Profile.turns p
    let i2 ← i % i1
    let a ← Slice.index_usize «by» i2
    let i3 ← Array.index_usize a 0#usize
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← profile.Profile.turns p
    let i6 ← i / i5
    let i7 ← Slice.index_usize wire i6
    let i8 ← mldsa.ring.mul i4 i7
    mldsa.ring.sub 0#u32 i8
  else
    let i1 ← i / 256#usize
    let i2 ← 512#usize * i1
    let i3 ← i2 + 256#usize
    let i4 ← i % 256#usize
    let i5 ← i3 + i4
    let i6 ← i5 + 1#usize
    let i7 := Slice.len «by»
    let i8 ← i6 - i7
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) wire
        { start := i8 }
    let i9 := Slice.len «by»
    let row ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s
        { «end» := i9 }
    let i10 := Slice.len «by»
    let sum ←
      commit.masked_loop { start := 0#usize, «end» := i10 } «by» row 0#u64
    seed_engine.fq.reduce_word sum

/-- [frazil_large::commit::rounded]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.rounded (a : Std.U32) (e : Std.I64) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 a)
  let i1 ← large_engine.base.mask 17#usize
  let i2 ← lift (i &&& i1)
  let i3 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i4 ← lift (core.num.U64.wrapping_mul i2 i3)
  let centre ← lift (UScalar.hcast .I64 i4)
  let i5 ← lift (core.num.I64.wrapping_add centre e)
  let i6 ← 1#i64 <<< 16#i32
  let i7 ← lift (core.num.I64.wrapping_add i5 i6)
  let i8 ← i7 >>> 17#i32
  mldsa.ring.reduce_signed i8

/-- [frazil_large::commit::read]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.read_loop.body
  (x : large_engine.base.Planes large_engine.base.Small Std.U32)
  (wire : Std.Usize) («by» : Array Std.U32 8#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some d =>
    let s ←
      large_engine.base.Planes.plane
        large_engine.base.Small.Insts.Large_engineBaseBaseU32 x d
    let i ← Slice.index_usize s wire
    let i1 ← Array.index_usize «by» d
    let i2 ← lift (core.num.U32.wrapping_mul i i1)
    let a1 ← lift (core.num.U32.wrapping_add a i2)
    ok (cont (iter1, a1))

/-- [frazil_large::commit::read]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.read_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : large_engine.base.Planes large_engine.base.Small Std.U32)
  (wire : Std.Usize) («by» : Array Std.U32 8#usize) (a : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, a1) => commit.read_loop.body x wire «by» iter1 a1)
    (iter, a)

/-- [frazil_large::commit::read]:
    Source: 'frazil-large/src/commit.rs' -/
@[reducible]
def _root_.frazil_large.commit.read
  (x : large_engine.base.Planes large_engine.base.Small Std.U32)
  (wire : Std.Usize) («by» : Array Std.U32 8#usize) :
  Result Std.U32
  := do
  commit.read_loop { start := 0#usize, «end» := 8#usize } x wire «by» 0#u32

/-- [frazil_large::commit::piece]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.piece_loop0.body
  (nonces : items.Nonces) (p : profile.Profile) (attempt : Std.Usize)
  (part : Std.Usize) (start : Std.Usize) (weights : commit.Weights)
  (iter : core.ops.range.Range Std.Usize)
  («by» : alloc.vec.Vec (Array Std.U32 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 8#usize))) (commit.Weights × (alloc.vec.Vec (Array Std.U32
    8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (weights, «by»))
  | some v =>
    let i ← profile.Profile.values p
    let i1 ← attempt % i
    let i2 ← i1 * nonces.fold
    let value ← i2 + v
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U64 8#usize))) weights.ring start
    let i3 ← value / 4#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) v1 i3
    let i4 ← value % 4#usize
    let i5 ← Array.index_usize profile.SCALES part
    let a1 ← commit.reader a i4 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 8#usize)) «by» v
    let by1 := index_mut_back a1
    ok (cont (iter1, by1))

/-- [frazil_large::commit::piece]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.piece_loop0
  (nonces : items.Nonces) (iter : core.ops.range.Range Std.Usize)
  (p : profile.Profile) (attempt : Std.Usize) (part : Std.Usize)
  (start : Std.Usize) (weights : commit.Weights)
  («by» : alloc.vec.Vec (Array Std.U32 8#usize)) :
  Result (commit.Weights × (alloc.vec.Vec (Array Std.U32 8#usize)))
  := do
  loop
    (fun (iter1, by1) => commit.piece_loop0.body nonces p attempt part start
      weights iter1 by1)
    (iter, «by»)

/-- [frazil_large::commit::piece]: loop body 1:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.piece_loop1.body
  (p : profile.Profile) (part : Std.Usize) (start : Std.Usize)
  (p1 : large_engine.base.Planes large_engine.base.Small Std.U32)
  (weights : commit.Weights) (wire : Slice Std.U32) (drawn : Slice Std.I64)
  (lane : Std.Usize) (run : Std.Usize)
  («by» : alloc.vec.Vec (Array Std.U32 8#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i1 * run
    let i3 ← lane + i2
    let i4 ← i % run
    let i5 ← i3 + i4
    let i6 ← i % 256#usize
    let i7 ← i6 / run
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        8#usize)) «by» i7
    let a1 ← commit.read p1 i5 a
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U64 8#usize))) weights.residues start
    let s := alloc.vec.Vec.deref v
    let term ← commit.masked p part s wire i
    let i8 := alloc.vec.Vec.len out
    let i9 ← Slice.index_usize drawn i8
    let i10 ← commit.rounded a1 i9
    let i11 ← mldsa.ring.add i10 term
    let out1 ← alloc.vec.Vec.push out i11
    ok (cont (iter1, out1))

/-- [frazil_large::commit::piece]: loop 1:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.piece_loop1
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (part : Std.Usize) (start : Std.Usize) (out : alloc.vec.Vec Std.U32)
  (p1 : large_engine.base.Planes large_engine.base.Small Std.U32)
  (weights : commit.Weights) (wire : Slice Std.U32) (drawn : Slice Std.I64)
  (lane : Std.Usize) (run : Std.Usize)
  («by» : alloc.vec.Vec (Array Std.U32 8#usize)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => commit.piece_loop1.body p part start p1 weights wire
      drawn lane run «by» iter1 out1)
    (iter, out)

/-- [frazil_large::commit::piece]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.piece
  (p : profile.Profile) (t : (items.Nonces × Std.Usize × Std.Usize))
  (p1 : (Std.Usize × Std.Usize))
  (t1 : (commit.Weights × (Slice Std.U32) × (Slice Std.I64)))
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let (nonces, attempt, part) := t
  let (weights, wire, drawn) := t1
  let (k, start) := p1
  let («from», «to») ← profile.Profile.piece p part k
  let i ← profile.Profile.values p
  let i1 ← attempt / i
  let i2 ← profile.BOTH * i1
  let i3 ← Array.index_usize profile.PLACES 0#usize
  let i4 ← part * i3
  let i5 ← i2 + i4
  let lane ← i5 / nonces.fold
  let run ← 256#usize / nonces.fold
  let a := Array.repeat 8#usize 0#u32
  let «by» ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU32) a
      nonces.fold
  let (weights1, by1) ←
    commit.piece_loop0 nonces { start := 0#usize, «end» := nonces.fold } p
      attempt part start weights «by»
  commit.piece_loop1 { start := «from», «end» := «to» } p part start out
    nonces.x weights1 wire drawn lane run by1

/-- [frazil_large::commit::cover]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.cover_loop.body
  (add : Bool) (pad : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      if add
      then
        do
        let i2 ← Slice.index_usize x i
        let i3 ← Slice.index_usize pad i
        mldsa.ring.add i2 i3
      else
        do
        let i2 ← Slice.index_usize x i
        let i3 ← Slice.index_usize pad i
        mldsa.ring.sub i2 i3
    let s ← Slice.update x i i1
    ok (cont (iter1, s))

/-- [frazil_large::commit::cover]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.cover_loop
  (iter : core.ops.range.Range Std.Usize) (add : Bool) (pad : Slice Std.U32)
  (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => commit.cover_loop.body add pad iter1 x1)
    (iter, x)

/-- [frazil_large::commit::cover]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.cover
  (s : mldsa.keccak.Stream) (add : Bool) (pad : Slice Std.U32)
  (x : Slice Std.U32) :
  Result (mldsa.keccak.Stream × (Slice Std.U32) × (Slice Std.U32))
  := do
  let (s1, pad1) ← seed_engine.hash.residues s pad
  let i := Slice.len x
  let x1 ← commit.cover_loop { start := 0#usize, «end» := i } add pad1 x
  ok (s1, pad1, x1)

/-- [frazil_large::commit::cover_all]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.cover_all_loop.body
  (me : Std.Usize) (part : Std.Usize) (start : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (iter : core.ops.range.Range Std.Usize) (pads : Slice mldsa.keccak.Stream)
  (pad : Slice Std.U32) (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    mldsa.keccak.Stream) × (Slice Std.U32) × (Slice Std.U32)) ((Slice
    mldsa.keccak.Stream) × (Slice Std.U32) × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, pad, x))
  | some l =>
    if l != me
    then
      let b4 ←
        profile.Profile.sends
          {
            t := i,
            terms :=
              { n := i1, f := i2, slots := i3, base := i4, numbers := a },
            panels := a1,
            digits := i5,
            chain := b,
            groups := b1,
            absent := b2,
            few := b3
          } part start l
      if b4
      then
        let (s, index_mut_back) ← Slice.index_mut_usize pads l
        let (s1, pad1, x1) ← commit.cover s (me < l) pad x
        let s2 := index_mut_back s1
        ok (cont (iter1, s2, pad1, x1))
      else ok (cont (iter1, pads, pad, x))
    else ok (cont (iter1, pads, pad, x))

/-- [frazil_large::commit::cover_all]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.cover_all_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (part : Std.Usize)
  (start : Std.Usize) (pads : Slice mldsa.keccak.Stream) (pad : Slice Std.U32)
  (x : Slice Std.U32) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (a : Array Std.U8 256#usize)
  (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool)
  (b2 : Bool) (b3 : Bool) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (Slice Std.U32))
  := do
  loop
    (fun (iter1, pads1, pad1, x1) => commit.cover_all_loop.body me part start i
      i1 i2 i3 i4 a a1 i5 b b1 b2 b3 iter1 pads1 pad1 x1)
    (iter, pads, pad, x)

/-- [frazil_large::commit::cover_all]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.cover_all
  (p : (profile.Profile × Std.Usize)) (p1 : (Std.Usize × Std.Usize))
  (pads : Slice mldsa.keccak.Stream) (pad : Slice Std.U32) (x : Slice Std.U32)
  :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (Slice Std.U32))
  := do
  let (p2, me) := p
  let (part, start) := p1
  commit.cover_all_loop { start := 0#usize, «end» := p2.terms.n } me part start
    pads pad x p2.t p2.terms.n p2.terms.f p2.terms.slots p2.terms.base
    p2.terms.numbers p2.panels p2.digits p2.chain p2.groups p2.absent 
    p2.few

/-- [frazil_large::commit::padded]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.padded
  (p : (profile.Profile × Std.Usize))
  (t : (items.Nonces × Std.Usize × Std.Usize × Std.Usize))
  (values : (commit.Weights × (Slice Std.U32) × (Slice Std.I64)))
  (pads : Slice mldsa.keccak.Stream) (pad : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec
    Std.U32))
  := do
  let (p1, me) := p
  let (nonces, attempt, part, k) := t
  let i ← attempt + k
  let start ← i % p1.terms.n
  let «at» := alloc.vec.Vec.len out
  let b ← profile.Profile.sends p1 part start me
  if b
  then
    let out1 ← commit.piece p1 (nonces, attempt, part) (k, start) values out
    let i1 := alloc.vec.Vec.len out1
    let len ← i1 - «at»
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) pad
        { «end» := len }
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) out1 { start := «at» }
    let (pads1, s2, s3) ← commit.cover_all p (part, start) pads s s1
    let pad1 := index_mut_back s2
    let out2 := index_mut_back1 s3
    ok (pads1, pad1, out2)
  else ok (pads, pad, out)

/-- [frazil_large::commit::pieces]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.pieces_loop.body
  (me : Std.Usize) (attempt : Std.Usize) (part : Std.Usize)
  (w : commit.Weights) (s : Slice Std.U32) (s1 : Slice Std.I64) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (nonces : items.Nonces)
  (iter : core.ops.range.Range Std.Usize) (pads : Slice mldsa.keccak.Stream)
  (pad : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec Std.U32)) ((Slice
    mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, pad, out))
  | some k =>
    let (pads1, pad1, out1) ←
      commit.padded
        ({
           t := i,
           terms := { n := i1, f := i2, slots := i3, base := i4, numbers := a },
           panels := a1,
           digits := i5,
           chain := b,
           groups := b1,
           absent := b2,
           few := b3
         }, me) (nonces, attempt, part, k) (w, s, s1) pads pad out
    ok (cont (iter1, pads1, pad1, out1))

/-- [frazil_large::commit::pieces]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.pieces_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (attempt : Std.Usize) (part : Std.Usize) (w : commit.Weights)
  (s : Slice Std.U32) (s1 : Slice Std.I64) (pads : Slice mldsa.keccak.Stream)
  (pad : Slice Std.U32) (out : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (nonces : items.Nonces) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec
    Std.U32))
  := do
  loop
    (fun (iter1, pads1, pad1, out1) => commit.pieces_loop.body me attempt part
      w s s1 i i1 i2 i3 i4 a a1 i5 b b1 b2 b3 nonces iter1 pads1 pad1 out1)
    (iter, pads, pad, out)

/-- [frazil_large::commit::pieces]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.pieces
  (p : (profile.Profile × Std.Usize))
  (t : (items.Nonces × Std.Usize × Std.Usize))
  (values : (commit.Weights × (Slice Std.U32) × (Slice Std.I64)))
  (pads : Slice mldsa.keccak.Stream) (pad : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec
    Std.U32))
  := do
  let (p1, me) := p
  let (nonces, attempt, part) := t
  let (w, s, s1) := values
  commit.pieces_loop { start := 0#usize, «end» := p1.terms.n } me attempt part
    w s s1 pads pad out p1.t p1.terms.n p1.terms.f p1.terms.slots p1.terms.base
    p1.terms.numbers p1.panels p1.digits p1.chain p1.groups p1.absent 
    p1.few nonces

/-- [frazil_large::commit::terms]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.terms
  (p : (profile.Profile × Std.Usize))
  (t : (items.Nonces × Std.Usize × Std.Usize))
  (p1 : (commit.Weights × (Slice Std.U32))) (seed : Array Std.U8 64#usize)
  (pads : Slice mldsa.keccak.Stream) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (Slice
    mldsa.keccak.Stream))
  := do
  let (p2, me) := p
  let (_, attempt, part) := t
  let (weights, wire) := p1
  let i ← lift (UScalar.cast .U64 part)
  let first ← 4#u64 * i
  let count ← commit.places p2 part attempt me
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← moulin_core.hash.seeded s s1 first
  let s3 ← lift (Array.to_slice seed)
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i1 ← first + 1#u64
  let s5 ← moulin_core.hash.seeded s3 s4 i1
  let s6 ← lift (Array.to_slice seed)
  let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i2 ← first + 2#u64
  let s8 ← moulin_core.hash.seeded s6 s7 i2
  let s9 ← lift (Array.to_slice seed)
  let s10 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i3 ← first + 3#u64
  let s11 ← moulin_core.hash.seeded s9 s10 i3
  let i4 ← Array.index_usize p2.panels part
  let i5 ← i4 - p2.terms.f
  let g ← commit.noise part i5
  let drawn ←
    moulin_core.gauss.sample (Array.make 4#usize [ s2, s5, s8, s11 ]) g count
  let v := alloc.vec.Vec.with_capacity Std.U32 count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i6 ← Array.index_usize profile.PLACES 1#usize
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i6
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) drawn
  let s12 := alloc.vec.Vec.deref v2
  let (v3, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s13, _) ← lift (alloc.vec.Vec.deref_mut v3)
  let (v4, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) out
  let (pads1, _, v5) ← commit.pieces p t (weights, wire, s12) pads s13 v4
  let out1 := deref_mut_back v5
  ok (out1, pads1)

/-- [frazil_large::commit::tops]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.tops_loop.body
  (digits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< digits
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← commit.OVER
    let i6 ← lift (core.num.U128.wrapping_mul i4 i5)
    let i7 ← i6 >>> 64#i32
    let i8 ← lift (UScalar.cast .U32 i7)
    let s ← Slice.update x i i8
    ok (cont (iter1, s))

/-- [frazil_large::commit::tops]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.tops_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (digits : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => commit.tops_loop.body digits iter1 x1)
    (iter, x)

/-- [frazil_large::commit::tops]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.tops
  (x : Slice Std.U32) (digits : Std.Usize) : Result (Slice Std.U32) := do
  let i := Slice.len x
  commit.tops_loop { start := 0#usize, «end» := i } x digits

/-- [frazil_large::commit::streams]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.streams_loop.body
  (share : key.Share) (g : key.Group) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (layer : Slice (Array Std.U8 32#usize)) (digest : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Stream)) (alloc.vec.Vec mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i4 =>
    let l ←
      large_engine.points.Terms.number
        { n := i, f := i1, slots := i2, base := i3, numbers := a } i4
    let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize share.me l
    let i6 ← lift (UScalar.cast .U8 i5)
    let i7 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize share.me l
    let i8 ← lift (UScalar.cast .U8 i7)
    let a1 ← Slice.index_usize layer l
    let s ← lift (Array.to_slice g.kid)
    let s1 ← lift (Array.to_slice digest)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ i6, i8 ]))
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let s4 ← seed_engine.hash.prf a1 (Rust.toStr "frazil-large/commit") s3
    let out1 ← alloc.vec.Vec.push out s4
    ok (cont (iter1, out1))

/-- [frazil_large::commit::streams]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.streams_loop
  (share : key.Share) (iter : core.ops.range.Range Std.Usize) (g : key.Group)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (layer : Slice (Array Std.U8 32#usize))
  (digest : Array Std.U8 64#usize) (out : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (alloc.vec.Vec mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, out1) => commit.streams_loop.body share g i i1 i2 i3 a layer
      digest iter1 out1)
    (iter, out)

/-- [frazil_large::commit::streams]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.streams
  (share : key.Share) (p : profile.Profile)
  (layer : Slice (Array Std.U8 32#usize)) (digest : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec mldsa.keccak.Stream)
  := do
  let out := alloc.vec.Vec.with_capacity mldsa.keccak.Stream p.terms.n
  commit.streams_loop share { start := 0#usize, «end» := p.terms.n }
    share.group p.terms.n p.terms.f p.terms.slots p.terms.base p.terms.numbers
    layer digest out

/-- [frazil_large::commit::image]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.image_loop0.body
  (step : Std.Usize) (mu : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (spread : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spread)
  | some i =>
    let i1 ← Slice.index_usize mu i
    let i2 ← step * i
    let i3 ← i2 / 256#usize
    let i4 ← step * i
    let i5 ← i4 % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize spread i3
    let a1 ← Array.update a i5 i1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [frazil_large::commit::image]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.image_loop0
  (iter : core.ops.range.Range Std.Usize) (step : Std.Usize)
  (mu : Slice Std.U32) (spread : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, spread1) => commit.image_loop0.body step mu iter1 spread1)
    (iter, spread)

/-- [frazil_large::commit::image]: loop body 1:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.image_loop1.body
  (product : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (twice : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done twice)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i % 256#usize
    let a ← Array.index_usize product i1
    let x ← Array.index_usize a i2
    let i3 ← i / 256#usize
    let i4 ← 512#usize * i3
    let i5 ← i % 256#usize
    let «at» ← i4 + i5
    let i6 ← mldsa.ring.sub 0#u32 x
    let twice1 ← Slice.update twice «at» i6
    let i7 ← «at» + 256#usize
    let s ← Slice.update twice1 i7 x
    ok (cont (iter1, s))

/-- [frazil_large::commit::image]: loop 1:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.image_loop1
  (iter : core.ops.range.Range Std.Usize) (twice : Slice Std.U32)
  (product : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, twice1) => commit.image_loop1.body product iter1 twice1)
    (iter, twice)

/-- [frazil_large::commit::image]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.image
  (group : key.Group) (step : Std.Usize) (mu : Slice Std.U32)
  (twice : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let a := Array.repeat 256#usize 0#u32
  let spread := Array.repeat 5#usize a
  let a1 := Array.repeat 256#usize 0#u32
  let product := Array.repeat 6#usize a1
  let i := Slice.len mu
  let spread1 ←
    commit.image_loop0 { start := 0#usize, «end» := i } step mu spread
  let s ← lift (Array.to_slice spread1)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut product)
  let s2 ← mldsa.ring.Matrix.times group.a s s1
  let i1 ← Array.index_usize profile.PLACES 1#usize
  let product1 := to_slice_mut_back s2
  let twice1 ←
    commit.image_loop1 { start := 0#usize, «end» := i1 } twice product1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) spread1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) product1
  ok twice1

/-- [frazil_large::commit::both]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.both
  (t : (key.Share × profile.Profile × Std.Usize))
  (p : (items.Nonces × Std.Usize))
  (p1 : ((Array commit.Weights 2#usize) × (Array Std.U8 64#usize)))
  (pads : Slice mldsa.keccak.Stream) (twice : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec
    Std.U8))
  := do
  let (share, p2, rank) := t
  let (nonces, a) := p
  let (weights, seed) := p1
  let i ← profile.Profile.bundles p2
  let i1 ← i * a
  let i2 ← profile.Profile.bundles p2
  let i3 ← a + 1#usize
  let i4 ← i2 * i3
  let mu ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
      nonces.mu.data { start := i1, «end» := i4 }
  let i5 ← profile.Profile.turns p2
  let twice1 ← commit.image share.group i5 mu twice
  let w ← Array.index_usize weights 0#usize
  let (wide, pads1) ←
    commit.terms (p2, rank) (nonces, a, 0#usize) (w, mu) seed pads
  let w1 ← Array.index_usize weights 1#usize
  let (narrow, pads2) ←
    commit.terms (p2, rank) (nonces, a, 1#usize) (w1, twice1) seed pads1
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← commit.tops s p2.digits
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) wide
  let s2 := alloc.vec.Vec.deref v1
  ct.open_slice core.marker.CopyU32 s2
  let v2 := deref_mut_back1 s1
  let narrow1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow1
  let s3 := alloc.vec.Vec.deref v3
  ct.open_slice core.marker.CopyU32 s3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) wide
  let s4 := alloc.vec.Vec.deref v4
  let out1 ← seed_engine.wire.put_values out s4 23#usize
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow1
  let s5 := alloc.vec.Vec.deref v5
  let out2 ← seed_engine.wire.put_values out1 s5 p2.digits
  ok (pads2, twice1, out2)

/-- [frazil_large::commit::seed]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.seed
  (share : key.Share) (fresh : Array Std.U8 48#usize)
  (digest : Array Std.U8 64#usize) (a : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice fresh)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
  let i ← lift (UScalar.cast .U8 share.me)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s3 ← lift (Array.to_slice digest)
  let i1 ← lift (UScalar.cast .U16 a)
  let a1 ← lift (core.num.U16.to_le_bytes i1)
  let s4 ← lift (Array.to_slice a1)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  let a2 ← seed_engine.hash.digest (Rust.toStr "frazil-large/noise") s5
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2

/-- [frazil_large::commit::all]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.all_loop.body
  (rank : Std.Usize) (share : key.Share) (p : profile.Profile)
  (digest : Array Std.U8 64#usize) (nonces : items.Nonces)
  (weights : Array commit.Weights 2#usize) (fresh : Array Std.U8 48#usize)
  (iter : core.ops.range.Range Std.Usize) (pads : Slice mldsa.keccak.Stream)
  (twice : Slice Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec Std.U8)) ((Slice
    mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, twice, out))
  | some a =>
    let seed ← commit.seed share fresh digest a
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) seed
    let (pads1, twice1, out1) ←
      commit.both (share, p, rank) (nonces, a) (weights, a1) pads twice out
    ok (cont (iter1, pads1, twice1, out1))

/-- [frazil_large::commit::all]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.all_loop
  (iter : core.ops.range.Range Std.Usize) (rank : Std.Usize)
  (pads : Slice mldsa.keccak.Stream) (twice : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) (share : key.Share) (p : profile.Profile)
  (digest : Array Std.U8 64#usize) (nonces : items.Nonces)
  (weights : Array commit.Weights 2#usize) (fresh : Array Std.U8 48#usize) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, pads1, twice1, out1) => commit.all_loop.body rank share p
      digest nonces weights fresh iter1 pads1 twice1 out1)
    (iter, pads, twice, out)

/-- [frazil_large::commit::all]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.all
  (t : (key.Share × profile.Profile × Std.Usize))
  (t1 : ((Array Std.U8 64#usize) × items.Nonces × Std.Usize))
  (p : ((Array commit.Weights 2#usize) × (Array Std.U8 48#usize)))
  (pads : Slice mldsa.keccak.Stream) (twice : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec
    Std.U8))
  := do
  let (share, p1, rank) := t
  let (digest, nonces, count) := t1
  let (weights, fresh) := p
  commit.all_loop { start := 0#usize, «end» := count } rank pads twice out
    share p1 digest nonces weights fresh

/-- [frazil_large::commit::send]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.send
  (p : (key.Share × profile.Profile)) (layer : Slice (Array Std.U8 32#usize))
  (t : ((Array Std.U8 64#usize) × items.Nonces × Std.Usize))
  (fresh : Array Std.U8 48#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (share, p1) := p
  let (digest, _, _) := t
  let o ← profile.Profile.rank p1 share.me
  match o with
  | none => ok out
  | some rank =>
    let pads ← commit.streams share p1 layer digest
    let w ← commit.Weights.new p1 0#usize rank
    let w1 ← commit.Weights.new p1 1#usize rank
    let i ← Array.index_usize profile.PLACES 1#usize
    let i1 ← 2#usize * i
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
    let twice ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let (s, _) ← lift (alloc.vec.Vec.deref_mut pads)
    let (v1, _) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) twice
    let (s1, _) ← lift (alloc.vec.Vec.deref_mut v1)
    let (_, _, out1) ←
      commit.all (share, p1, rank) t (Array.make 2#usize [ w, w1 ], fresh) s s1
        out
    ok out1

/-- [frazil_large::commit::add_run]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.add_run_loop.body
  (values : Slice Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← «at» + i
    let i3 ← Slice.index_usize values i2
    let i4 ← mldsa.ring.add i1 i3
    let s ← Slice.update sums i i4
    ok (cont (iter1, s))

/-- [frazil_large::commit::add_run]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.add_run_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32)
  (values : Slice Std.U32) («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1) => commit.add_run_loop.body values «at» iter1 sums1)
    (iter, sums)

/-- [frazil_large::commit::add_run]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.add_run
  (sums : Slice Std.U32) (values : Slice Std.U32) («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len sums
  commit.add_run_loop { start := 0#usize, «end» := i } sums values «at»

/-- [frazil_large::commit::spread]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.spread_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize)
  (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (part : Std.Usize) (attempt : Std.Usize) (j : Std.Usize)
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U32) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.Usize) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let i6 ← attempt + k
    let b4 ←
      profile.Profile.sends
        {
          t := i,
          terms := { n := i1, f := i2, slots := i3, base := i4, numbers := a },
          panels := a1,
          digits := i5,
          chain := b,
          groups := b1,
          absent := b2,
          few := b3
        } part i6 j
    if b4
    then
      let («from», «to») ←
        profile.Profile.piece
          {
            t := i,
            terms :=
              { n := i1, f := i2, slots := i3, base := i4, numbers := a },
            panels := a1,
            digits := i5,
            chain := b,
            groups := b1,
            absent := b2,
            few := b3
          } part k
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) sums
          { start := «from», «end» := «to» }
      let s1 ← commit.add_run s values «at»
      let i7 ← «to» - «from»
      let at1 ← «at» + i7
      let sums1 := index_mut_back s1
      ok (cont (iter1, sums1, at1))
    else ok (cont (iter1, sums, «at»))

/-- [frazil_large::commit::spread]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.spread_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (part : Std.Usize)
  (attempt : Std.Usize) (j : Std.Usize) (values : Slice Std.U32)
  (sums : Slice Std.U32) («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1, at1) => commit.spread_loop.body i i1 i2 i3 i4 a a1 i5 b
      b1 b2 b3 part attempt j values iter1 sums1 at1)
    (iter, sums, «at»)

/-- [frazil_large::commit::spread]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.spread
  (p : profile.Profile) (t : (Std.Usize × Std.Usize × Std.Usize))
  (values : Slice Std.U32) (sums : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (part, attempt, j) := t
  commit.spread_loop { start := 0#usize, «end» := p.terms.n } p.t p.terms.n
    p.terms.f p.terms.slots p.terms.base p.terms.numbers p.panels p.digits
    p.chain p.groups p.absent p.few part attempt j values sums 0#usize

/-- [frazil_large::commit::take]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.take
  (p : profile.Profile) (p1 : (Std.Usize × Std.Usize)) (b : Slice Std.U8)
  (e : Slice Std.U32) (digits : Slice Std.U32) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32) ×
    (Slice Std.U32))
  := do
  let (attempt, j) := p1
  let i ← commit.places p 0#usize attempt j
  let i1 ← commit.places p 1#usize attempt j
  let i2 := Slice.len b
  let i3 ← commit.sent_bytes p attempt j
  if i2 != i3
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, e, digits)
  else
    let i4 ← Array.index_usize (Array.make 2#usize [ i, i1 ]) 0#usize
    let i5 ← seed_engine.wire.bytes i4 23#usize
    let (first, second) ← core.slice.Slice.split_at b i5
    let i6 ← Array.index_usize (Array.make 2#usize [ i, i1 ]) 0#usize
    let r ← seed_engine.wire.take_residues first i6
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i7 ← Array.index_usize (Array.make 2#usize [ i, i1 ]) 1#usize
      let r1 ← seed_engine.wire.take_values second i7 p.digits
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v ← Array.index_usize (Array.make 2#usize [ val, val1 ]) 0#usize
        let s := alloc.vec.Vec.deref v
        let e1 ← commit.spread p (0#usize, attempt, j) s e
        let v1 ← Array.index_usize (Array.make 2#usize [ val, val1 ]) 1#usize
        let s1 := alloc.vec.Vec.deref v1
        let digits1 ← commit.spread p (1#usize, attempt, j) s1 digits
        ok (core.result.Result.Ok (), e1, digits1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, e, digits)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, e, digits)

/-- [frazil_large::commit::middle]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.middle_loop.body
  (p : profile.Profile) (digits : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let i1 ← Slice.index_usize digits i
    let i2 ← 1#u32 <<< p.digits
    let i3 ← i2 - 1#u32
    let i4 ← lift (i1 &&& i3)
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← 2#u64 * i5
    let i7 ← Array.index_usize p.panels 1#usize
    let i8 ← lift (UScalar.cast .U64 i7)
    let twice ← i6 + i8
    let i9 ← Slice.index_usize w i
    let i10 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let i11 ← i10 * twice
    let i12 ← 1#u64 <<< p.digits
    let i13 ← i11 + i12
    let i14 ← p.digits + 1#usize
    let i15 ← i13 >>> i14
    let i16 ← mldsa.ring.reduce i15
    let i17 ← mldsa.ring.add i9 i16
    let s ← Slice.update w i i17
    ok (cont (iter1, s))

/-- [frazil_large::commit::middle]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.middle_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (digits : Slice Std.U32) (w : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, w1) => commit.middle_loop.body p digits iter1 w1)
    (iter, w)

/-- [frazil_large::commit::middle]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.middle
  (p : profile.Profile) (digits : Slice Std.U32) (w : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len w
  commit.middle_loop { start := 0#usize, «end» := i } p digits w

/-- [frazil_large::commit::add]: loop body 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_large.commit.add_loop.body
  (attempt : Std.Usize) (parts : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (iter : core.ops.range.Range Std.Usize) (e : alloc.vec.Vec Std.U32)
  (digits : alloc.vec.Vec Std.U32)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (core.result.Result Unit
    seed_engine.Abort)) ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, digits, result))
  | some j =>
    let b4 ← core.result.Result.is_ok result
    if b4
    then
      let v ← Slice.index_usize parts j
      let s := alloc.vec.Vec.deref v
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut e)
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut digits)
      let (result1, s3, s4) ←
        commit.take
          {
            t := i,
            terms :=
              { n := i1, f := i2, slots := i3, base := i4, numbers := a },
            panels := a1,
            digits := i5,
            chain := b,
            groups := b1,
            absent := b2,
            few := b3
          } (attempt, j) s s1 s2
      let digits1 := deref_mut_back1 s4
      let e1 := deref_mut_back s3
      ok (cont (iter1, e1, digits1, result1))
    else ok (cont (iter1, e, digits, result))

/-- [frazil_large::commit::add]: loop 0:
    Source: 'frazil-large/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_large.commit.add_loop
  (iter : core.ops.range.Range Std.Usize) (attempt : Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (e : alloc.vec.Vec Std.U32)
  (digits : alloc.vec.Vec Std.U32)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) ×
    (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, e1, digits1, result1) => commit.add_loop.body attempt parts i
      i1 i2 i3 i4 a a1 i5 b b1 b2 b3 iter1 e1 digits1 result1)
    (iter, e, digits, result)

/-- [frazil_large::commit::add]:
    Source: 'frazil-large/src/commit.rs' -/
def _root_.frazil_large.commit.add
  (p : (key.Group × profile.Profile)) (attempt : Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U16)) seed_engine.Abort)
  := do
  let (group, p1) := p
  let i ← Array.index_usize profile.PLACES 0#usize
  let e ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 ← Array.index_usize profile.PLACES 1#usize
  let digits ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let (e1, digits1, result) ←
    commit.add_loop { start := 0#usize, «end» := p1.terms.n } attempt parts
      p1.t p1.terms.n p1.terms.f p1.terms.slots p1.terms.base p1.terms.numbers
      p1.panels p1.digits p1.chain p1.groups p1.absent p1.few e digits
      (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref e1
    let w ← view.times group s
    let s1 := alloc.vec.Vec.deref digits1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
    let s3 ← commit.middle p1 s1 s2
    let w1 := deref_mut_back s3
    let s4 := alloc.vec.Vec.deref w1
    let v ← view.phases s4
    ok (core.result.Result.Ok (e1, v))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U16))
      (core.convert.FromSame seed_engine.Abort) residual

end frazil_large
