-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.View
import Rust.Frazil.Funs.ZeroizeSrcLib
import Rust.MoulinCore.Models.Hash
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.Isqrt
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::commit::levers::DIGITS]
    Source: 'frazil/src/commit/levers.rs' -/
@[global_simps, irreducible] def _root_.frazil.commit.levers.DIGITS : Std.Usize := 8#usize

/-- [frazil::commit::OVER]
    Source: 'frazil/src/commit.rs' -/
@[global_simps, irreducible]
def _root_.frazil.commit.OVER : Result Std.U128 := do
  let i ← 1#u128 <<< 64#i32
  let i1 ← lift (UScalar.cast .U128 mldsa.ring.Q)
  let i2 ← i / i1
  i2 + 1#u128

/-- [frazil::commit::tops]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.tops_loop.body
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

/-- [frazil::commit::tops]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.tops_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (digits : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => commit.tops_loop.body digits iter1 x1)
    (iter, x)

/-- [frazil::commit::tops]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.tops
  (x : Slice Std.U32) (digits : Std.Usize) : Result (Slice Std.U32) := do
  let i := Slice.len x
  commit.tops_loop { start := 0#usize, «end» := i } x digits

/-- [frazil::commit::levers::put]:
    Source: 'frazil/src/commit/levers.rs' -/
def _root_.frazil.commit.levers.put
  (wide : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (narrow : Slice Std.U32)
  (digits : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) wide
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← commit.tops s commit.levers.DIGITS
  let v1 := deref_mut_back1 s1
  let wide1 := deref_mut_back v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) wide1
  let s2 := alloc.vec.Vec.deref v2
  ct.open_slice core.marker.CopyU32 s2
  ct.open_slice core.marker.CopyU32 narrow
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) wide1
  let s3 := alloc.vec.Vec.deref v3
  let out1 ← seed_engine.wire.put_values out s3 commit.levers.DIGITS
  seed_engine.wire.put_values out1 narrow digits

/-- [frazil::commit::add_run]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.add_run_loop.body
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

/-- [frazil::commit::add_run]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.add_run_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32)
  (values : Slice Std.U32) («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1) => commit.add_run_loop.body values «at» iter1 sums1)
    (iter, sums)

/-- [frazil::commit::add_run]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.add_run
  (sums : Slice Std.U32) (values : Slice Std.U32) («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len sums
  commit.add_run_loop { start := 0#usize, «end» := i } sums values «at»

/-- [frazil::commit::spread]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.spread_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (part : Std.Usize) (attempt : Std.Usize)
  (j : Std.Usize) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.Usize) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let i10 ←
      profile.Profile.panel
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } part attempt k
    let i11 ← i10 >>> j
    let i12 ← lift (i11 &&& 1#u32)
    if i12 = 1#u32
    then
      let («from», «to») ←
        profile.Profile.piece
          {
            form := f,
            t := i,
            n := i1,
            f := i2,
            slots := i3,
            panels := a,
            digits := i4,
            row := r,
            last := i5,
            level := i6,
            late := b,
            seeds := s,
            cheaters := i7,
            signers := i8,
            firm := b1,
            guards := g,
            levers := i9
          } part k
      let (s1, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) sums
          { start := «from», «end» := «to» }
      let s2 ← commit.add_run s1 values «at»
      let i13 ← «to» - «from»
      let at1 ← «at» + i13
      let sums1 := index_mut_back s2
      ok (cont (iter1, sums1, at1))
    else ok (cont (iter1, sums, «at»))

/-- [frazil::commit::spread]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.spread_loop
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (part : Std.Usize) (attempt : Std.Usize) (j : Std.Usize)
  (values : Slice Std.U32) (sums : Slice Std.U32) («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1, at1) => commit.spread_loop.body f i i1 i2 i3 a i4 r i5
      i6 b s i7 i8 b1 g i9 part attempt j values iter1 sums1 at1)
    (iter, sums, «at»)

/-- [frazil::commit::spread]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.spread
  (p : profile.Profile) (t : (Std.Usize × Std.Usize × Std.Usize))
  (values : Slice Std.U32) (sums : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (part, attempt, j) := t
  commit.spread_loop { start := 0#usize, «end» := p.n } p.form p.t p.n 
    p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds
    p.cheaters p.signers p.firm p.guards p.levers part attempt j values sums
    0#usize

/-- [frazil::commit::places]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.places_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (part : Std.Usize) (attempt : Std.Usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i10 ←
      profile.Profile.panel
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } part attempt k
    let i11 ← i10 >>> j
    let i12 ← lift (i11 &&& 1#u32)
    if i12 = 1#u32
    then
      let («from», «to») ←
        profile.Profile.piece
          {
            form := f,
            t := i,
            n := i1,
            f := i2,
            slots := i3,
            panels := a,
            digits := i4,
            row := r,
            last := i5,
            level := i6,
            late := b,
            seeds := s,
            cheaters := i7,
            signers := i8,
            firm := b1,
            guards := g,
            levers := i9
          } part k
      let i13 ← «to» - «from»
      let sum1 ← sum + i13
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [frazil::commit::places]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.places_loop
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (part : Std.Usize) (attempt : Std.Usize) (j : Std.Usize) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => commit.places_loop.body f i i1 i2 i3 a i4 r i5 i6 b s
      i7 i8 b1 g i9 part attempt j iter1 sum1)
    (iter, sum)

/-- [frazil::commit::places]:
    Source: 'frazil/src/commit.rs' -/
@[reducible]
def _root_.frazil.commit.places
  (p : profile.Profile) (part : Std.Usize) (attempt : Std.Usize)
  (j : Std.Usize) :
  Result Std.Usize
  := do
  commit.places_loop { start := 0#usize, «end» := p.n } p.form p.t p.n 
    p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds
    p.cheaters p.signers p.firm p.guards p.levers part attempt j 0#usize

/-- [frazil::commit::levers::take]:
    Source: 'frazil/src/commit/levers.rs' -/
def _root_.frazil.commit.levers.take
  (p : profile.Profile) (p1 : (Std.Usize × Std.Usize)) (b : Slice Std.U8)
  (e : Slice Std.U32) (digits : Slice Std.U32) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32) ×
    (Slice Std.U32))
  := do
  let (attempt, j) := p1
  let i ← commit.places p 0#usize attempt j
  let (first, second) ← core.slice.Slice.split_at b i
  let i1 ← commit.places p 1#usize attempt j
  let r ← seed_engine.wire.take_values second i1 p.digits
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 := Slice.len first
    let r1 ← seed_engine.wire.take_values first i2 commit.levers.DIGITS
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val1
      let e1 ← commit.spread p (0#usize, attempt, j) s e
      let s1 := alloc.vec.Vec.deref val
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

/-- [frazil::commit::levers::middle]: loop body 0:
    Source: 'frazil/src/commit/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.levers.middle_loop.body
  (p : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (e : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some i =>
    let i1 ← Slice.index_usize e i
    let i2 ← 1#u32 <<< commit.levers.DIGITS
    let i3 ← i2 - 1#u32
    let i4 ← lift (i1 &&& i3)
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← 2#u64 * i5
    let i7 ← Array.index_usize p.panels 0#usize
    let i8 ← lift (UScalar.cast .U64 i7)
    let twice ← i6 + i8
    let i9 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let i10 ← i9 * twice
    let i11 ← 1#u64 <<< commit.levers.DIGITS
    let i12 ← i10 + i11
    let i13 ← commit.levers.DIGITS + 1#usize
    let i14 ← i12 >>> i13
    let i15 ← mldsa.ring.reduce i14
    let s ← Slice.update e i i15
    ok (cont (iter1, s))

/-- [frazil::commit::levers::middle]: loop 0:
    Source: 'frazil/src/commit/levers.rs' -/
@[rust_loop]
def _root_.frazil.commit.levers.middle_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (e : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, e1) => commit.levers.middle_loop.body p iter1 e1)
    (iter, e)

/-- [frazil::commit::levers::middle]:
    Source: 'frazil/src/commit/levers.rs' -/
def _root_.frazil.commit.levers.middle
  (p : profile.Profile) (e : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len e
  commit.levers.middle_loop { start := 0#usize, «end» := i } p e

/-- [frazil::commit::square]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.square (i : Std.Usize) : Result Std.U128 := do
  let a ← moulin_core.gauss.WEIGHTS
  let i1 ← Array.index_usize a i
  let i2 ← lift (UScalar.cast .U128 i1)
  let a1 ← moulin_core.gauss.WEIGHTS
  let i3 ← Array.index_usize a1 i
  let i4 ← lift (UScalar.cast .U128 i3)
  i2 * i4

/-- [frazil::commit::chain]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.chain_loop.body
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

/-- [frazil::commit::chain]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.chain_loop
  (least : Std.U128) (draws : Std.Usize) (sum : Std.U128) :
  Result (Std.Usize × Std.U128)
  := do
  loop
    (fun (draws1, sum1) => commit.chain_loop.body least draws1 sum1)
    (draws, sum)

/-- [frazil::commit::chain]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.chain
  (least : Std.U128) : Result moulin_core.gauss.widths.Gaussian := do
  let (draws, sum) ← commit.chain_loop least 0#usize 0#u128
  let i ← least - sum
  let i1 ← i - 1#u128
  let i2 ← core.num.U128.isqrt i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← i3 + 1#u64
  moulin_core.gauss.Gaussian.plus draws i4

/-- [frazil::commit::noise]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.noise
  (p : profile.Profile) (part : Std.Usize) (h : Std.Usize) :
  Result moulin_core.gauss.widths.Gaussian
  := do
  let b ← profile.Row.Insts.CoreCmpPartialEqRow.eq p.row profile.Row.Small
  let hidden ←
    if b
    then
      ok (Array.make 2#usize [ 310#u128, 172#u128 ] : Array Std.U128 2#usize)
    else
      ok (Array.make 2#usize [ 260#u128, 170#u128 ] : Array Std.U128 2#usize)
  let i ← 3200#u128 * 1183#u128
  let i1 ← i * 1183#u128
  let i2 ← 100#u128 * 1200#u128
  let i3 ← i2 * 1200#u128
  let i4 ← profile.Profile.scale p part
  let i5 ← lift (UScalar.cast .U128 i4)
  let i6 ← lift (UScalar.cast .U128 mldsa.ring.Q)
  let step ← i5 * i6
  let b1 ← levers.Profile.pulls p levers.HALF
  let i7 ← lift (UScalar.cast_fromBool .Usize b1)
  let step1 ← step <<< i7
  let i8 ← Array.index_usize hidden part
  let i9 ← i8 * step1
  let i10 ← i9 * step1
  let i11 ← Array.index_usize (Array.make 2#usize [ i1, i3 ]) part
  let i12 ← profile.Profile.ring p part
  let i13 ← 2#usize * i12
  let i14 ← i11 <<< i13
  let i15 ← i10 + i14
  let i16 ← lift (UScalar.cast .U128 h)
  let i17 ← 17424#u128 * i16
  let i18 ← core.num.U128.div_ceil i15 i17
  commit.chain i18

/-- [frazil::commit::sent_bytes]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.sent_bytes
  (p : profile.Profile) (attempt : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let b ← levers.Profile.pulls p levers.CUT
  if b
  then
    let i ← commit.places p 0#usize attempt j
    let i1 ← commit.places p 1#usize attempt j
    let i2 ← seed_engine.wire.bytes i1 p.digits
    i + i2
  else
    let i ← commit.places p 0#usize attempt j
    let i1 ← seed_engine.wire.bytes i 23#usize
    let i2 ← commit.places p 1#usize attempt j
    let i3 ← seed_engine.wire.bytes i2 p.digits
    i1 + i3

/-- [frazil::commit::seed]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.seed
  (share : key.Share) (label : Str) (fresh : Array Std.U8 48#usize)
  (digest : Array Std.U8 64#usize) (index : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice fresh)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
  let i ← lift (UScalar.cast .U8 share.me)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s3 ← lift (Array.to_slice digest)
  let i1 ← lift (UScalar.cast .U16 index)
  let a ← lift (core.num.U16.to_le_bytes i1)
  let s4 ← lift (Array.to_slice a)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  seed_engine.hash.digest label s5

/-- [frazil::commit::draw]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.draw
  (p : profile.Profile) (part : Std.Usize) (count : Std.Usize)
  (seed : Array Std.U8 64#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i ← lift (UScalar.cast .U64 part)
  let first ← 4#u64 * i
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
  let i4 ← Array.index_usize p.panels part
  let i5 ← i4 - p.cheaters
  let g ← commit.noise p part i5
  moulin_core.gauss.sample (Array.make 4#usize [ s2, s5, s8, s11 ]) g count

/-- [frazil::commit::draw_named]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.draw_named
  (group : key.Group) (part : Std.Usize) (count : Std.Usize)
  (seed : Array Std.U8 64#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i ← lift (UScalar.cast .U64 part)
  let first ← 4#u64 * i
  let panel ← Array.index_usize group.profile.panels part
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice group.kid)
  let s2 ← moulin_core.hash.seeded s s1 first
  let s3 ← lift (Array.to_slice seed)
  let s4 ← lift (Array.to_slice group.kid)
  let i1 ← first + 1#u64
  let s5 ← moulin_core.hash.seeded s3 s4 i1
  let s6 ← lift (Array.to_slice seed)
  let s7 ← lift (Array.to_slice group.kid)
  let i2 ← first + 2#u64
  let s8 ← moulin_core.hash.seeded s6 s7 i2
  let s9 ← lift (Array.to_slice seed)
  let s10 ← lift (Array.to_slice group.kid)
  let i3 ← first + 3#u64
  let s11 ← moulin_core.hash.seeded s9 s10 i3
  let i4 ← panel - group.profile.cheaters
  let g ← commit.noise group.profile part i4
  moulin_core.gauss.sample (Array.make 4#usize [ s2, s5, s8, s11 ]) g count

/-- [frazil::commit::first]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.first_loop.body
  (x : Slice Std.U64) (len : Std.Usize) (i : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let i1 ← d * len
    let i2 ← i1 + i
    let i3 ← Slice.index_usize x i2
    let a ← Array.index_usize «by» d
    let i4 ← Array.index_usize a 0#usize
    let i5 ← lift (core.num.U64.wrapping_mul i3 i4)
    let out1 ← lift (core.num.U64.wrapping_add out i5)
    ok (cont (iter1, out1))

/-- [frazil::commit::first]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.first_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (len : Std.Usize)
  (i : Std.Usize) («by» : Array (Array Std.U64 8#usize) 8#usize)
  (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => commit.first_loop.body x len i «by» iter1 out1)
    (iter, out)

/-- [frazil::commit::first]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.first
  (x : Slice Std.U64) (p : (Std.Usize × Std.Usize)) (i : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize) :
  Result Std.U64
  := do
  let (m, len) := p
  commit.first_loop { start := 0#usize, «end» := m } x len i «by» 0#u64

/-- [frazil::commit::rounded]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.rounded
  (a : Std.U64) (e : Std.I64) (n : Std.Usize) : Result Std.U32 := do
  let i ← seed_engine.gr.mask n
  let i1 ← lift (a &&& i)
  let i2 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i3 ← lift (core.num.U64.wrapping_mul i1 i2)
  let centre ← lift (UScalar.hcast .I64 i3)
  let i4 ← lift (core.num.I64.wrapping_add centre e)
  let i5 ← n - 1#usize
  let i6 ← 1#i64 <<< i5
  let i7 ← lift (core.num.I64.wrapping_add i4 i6)
  let i8 ← i7 >>> n
  mldsa.ring.reduce_signed i8

/-- [frazil::commit::piece]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.piece_loop.body
  (part : Std.Usize) (wire : Slice Std.U32) (drawn : Slice Std.I64)
  (e : seed_engine.small.Small) (n : Std.Usize) (scale : Std.U64)
  («by» : Array (Array Std.U64 8#usize) 8#usize) (weight : Std.U32)
  (x : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref x
    let i1 ← Array.index_usize profile.PLACES part
    let i2 ← commit.first s (e.m, i1) i «by»
    let a ← lift (core.num.U64.wrapping_mul i2 scale)
    let i3 := alloc.vec.Vec.len out
    let i4 ← Slice.index_usize drawn i3
    let i5 ← commit.rounded a i4 n
    let i6 ← Slice.index_usize wire i
    let i7 ← mldsa.ring.mul weight i6
    let i8 ← mldsa.ring.add i5 i7
    let out1 ← alloc.vec.Vec.push out i8
    ok (cont (iter1, out1))

/-- [frazil::commit::piece]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.piece_loop
  (iter : core.ops.range.Range Std.Usize) (part : Std.Usize)
  (out : alloc.vec.Vec Std.U32) (wire : Slice Std.U32) (drawn : Slice Std.I64)
  (e : seed_engine.small.Small) (n : Std.Usize) (scale : Std.U64)
  («by» : Array (Array Std.U64 8#usize) 8#usize) (weight : Std.U32)
  (x : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => commit.piece_loop.body part wire drawn e n scale «by»
      weight x iter1 out1)
    (iter, out)

/-- [frazil::commit::piece]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.piece
  (share : key.Share) (t : (items.Nonce × Std.Usize × Std.Usize))
  (k : Std.Usize) (p : ((Slice Std.U32) × (Slice Std.I64)))
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let (nonce, attempt, part) := t
  let (wire, drawn) := p
  let e ← profile.Profile.small share.group.profile
  let n ← profile.Profile.ring share.group.profile part
  let scale ← profile.Profile.scale share.group.profile part
  let panel ← profile.Profile.panel share.group.profile part attempt k
  let i ← profile.Profile.slot share.group.profile nonce.slot
  let a ← seed_engine.gr.lagrange e panel share.me i
  let «by» ← seed_engine.gr.columns e a
  let b ← profile.Profile.fixed share.group.profile
  let (p1, among) ←
    if b
    then
      do
      let among1 ← lift (panel &&& share.group.profile.signers)
      ok (share.group.profile, among1)
    else ok (share.group.profile, panel)
  let b1 ← profile.Profile.signs p1 share.me
  let weight ← if b1
               then seed_engine.fq.lagrange among share.me
               else ok 0#u32
  let weight1 ←
    if part = 0#usize
    then mldsa.ring.sub 0#u32 weight
    else ok weight
  let p2 ← profile.Profile.piece p1 part k
  let x ← Array.index_usize nonce.x part
  let («from», «to») := p2
  commit.piece_loop { start := «from», «end» := «to» } part out wire drawn e n
    scale «by» weight1 x

/-- [frazil::commit::cover]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.cover_loop.body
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

/-- [frazil::commit::cover]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.cover_loop
  (iter : core.ops.range.Range Std.Usize) (add : Bool) (pad : Slice Std.U32)
  (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => commit.cover_loop.body add pad iter1 x1)
    (iter, x)

/-- [frazil::commit::cover]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.cover
  (s : mldsa.keccak.Stream) (add : Bool) (pad : Slice Std.U32)
  (x : Slice Std.U32) :
  Result (mldsa.keccak.Stream × (Slice Std.U32) × (Slice Std.U32))
  := do
  let (s1, pad1) ← seed_engine.hash.residues s pad
  let i := Slice.len x
  let x1 ← commit.cover_loop { start := 0#usize, «end» := i } add pad1 x
  ok (s1, pad1, x1)

/-- [frazil::commit::cover_all]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.cover_all_loop.body
  (panel : Std.U32) (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pads : Slice mldsa.keccak.Stream) (pad : Slice Std.U32) (x : Slice Std.U32)
  :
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
      let i ← panel >>> l
      let i1 ← lift (i &&& 1#u32)
      if i1 = 1#u32
      then
        let (s, index_mut_back) ← Slice.index_mut_usize pads l
        let (s1, pad1, x1) ← commit.cover s (me < l) pad x
        let s2 := index_mut_back s1
        ok (cont (iter1, s2, pad1, x1))
      else ok (cont (iter1, pads, pad, x))
    else ok (cont (iter1, pads, pad, x))

/-- [frazil::commit::cover_all]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.cover_all_loop
  (iter : core.ops.range.Range Std.Usize) (panel : Std.U32) (me : Std.Usize)
  (pads : Slice mldsa.keccak.Stream) (pad : Slice Std.U32) (x : Slice Std.U32)
  :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (Slice Std.U32))
  := do
  loop
    (fun (iter1, pads1, pad1, x1) => commit.cover_all_loop.body panel me iter1
      pads1 pad1 x1)
    (iter, pads, pad, x)

/-- [frazil::commit::cover_all]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.cover_all
  (panel : Std.U32) (me : Std.Usize) (pads : Slice mldsa.keccak.Stream)
  (pad : Slice Std.U32) (x : Slice Std.U32) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (Slice Std.U32))
  := do
  let i := Slice.len pads
  commit.cover_all_loop { start := 0#usize, «end» := i } panel me pads pad x

/-- [frazil::commit::padded]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.padded
  (share : key.Share) (t : (items.Nonce × Std.Usize × Std.Usize × Std.Usize))
  (values : ((Slice Std.U32) × (Slice Std.I64)))
  (pads : Slice mldsa.keccak.Stream) (pad : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec
    Std.U32))
  := do
  let (nonce, attempt, part, k) := t
  let panel ← profile.Profile.panel share.group.profile part attempt k
  let «at» := alloc.vec.Vec.len out
  let i ← panel >>> share.me
  let i1 ← lift (i &&& 1#u32)
  if i1 = 1#u32
  then
    let out1 ← commit.piece share (nonce, attempt, part) k values out
    let i2 := alloc.vec.Vec.len out1
    let len ← i2 - «at»
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) pad
        { «end» := len }
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) out1 { start := «at» }
    let (pads1, s2, s3) ← commit.cover_all panel share.me pads s s1
    let pad1 := index_mut_back s2
    let out2 := index_mut_back1 s3
    ok (pads1, pad1, out2)
  else ok (pads, pad, out)

/-- [frazil::commit::pieces]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.pieces_loop.body
  (share : key.Share) (attempt : Std.Usize) (part : Std.Usize)
  (s : Slice Std.U32) (s1 : Slice Std.I64) (nonce : items.Nonce)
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
      commit.padded share (nonce, attempt, part, k) (s, s1) pads pad out
    ok (cont (iter1, pads1, pad1, out1))

/-- [frazil::commit::pieces]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.pieces_loop
  (iter : core.ops.range.Range Std.Usize) (share : key.Share)
  (attempt : Std.Usize) (part : Std.Usize) (s : Slice Std.U32)
  (s1 : Slice Std.I64) (pads : Slice mldsa.keccak.Stream) (pad : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) (nonce : items.Nonce) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec
    Std.U32))
  := do
  loop
    (fun (iter1, pads1, pad1, out1) => commit.pieces_loop.body share attempt
      part s s1 nonce iter1 pads1 pad1 out1)
    (iter, pads, pad, out)

/-- [frazil::commit::pieces]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.pieces
  (share : key.Share) (t : (items.Nonce × Std.Usize × Std.Usize))
  (values : ((Slice Std.U32) × (Slice Std.I64)))
  (pads : Slice mldsa.keccak.Stream) (pad : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result ((Slice mldsa.keccak.Stream) × (Slice Std.U32) × (alloc.vec.Vec
    Std.U32))
  := do
  let (nonce, attempt, part) := t
  let (s, s1) := values
  let i := Slice.len pads
  commit.pieces_loop { start := 0#usize, «end» := i } share attempt part s s1
    pads pad out nonce

/-- [frazil::commit::terms]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.terms
  (share : key.Share) (t : (items.Nonce × Std.Usize × Std.Usize))
  (wire : Slice Std.U32) (seed : Array Std.U8 64#usize)
  (pads : Slice mldsa.keccak.Stream) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (Slice
    mldsa.keccak.Stream))
  := do
  let (_, attempt, part) := t
  let count ← commit.places share.group.profile part attempt share.me
  let b ← sealed.Profile.sealed share.group.profile
  let drawn ←
    if b
    then commit.draw_named share.group part count seed
    else commit.draw share.group.profile part count seed
  let v := alloc.vec.Vec.with_capacity Std.U32 count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i ← Array.index_usize profile.PLACES 1#usize
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) drawn
  let s := alloc.vec.Vec.deref v2
  let (v3, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s1, _) ← lift (alloc.vec.Vec.deref_mut v3)
  let (v4, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) out
  let (pads1, _, v5) ← commit.pieces share t (wire, s) pads s1 v4
  let out1 := deref_mut_back v5
  ok (out1, pads1)

/-- [frazil::commit::streams]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.streams_loop.body
  (share : key.Share) (a : Array Std.U8 64#usize)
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
  | some l =>
    let ends ←
      if share.me < l
      then
        do
        let i ← lift (UScalar.cast .U8 share.me)
        let i1 ← lift (UScalar.cast .U8 l)
        ok (Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize)
      else
        do
        let i ← lift (UScalar.cast .U8 l)
        let i1 ← lift (UScalar.cast .U8 share.me)
        ok (Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize)
    let a1 ← Slice.index_usize layer l
    let s ← lift (Array.to_slice a)
    let s1 ← lift (Array.to_slice digest)
    let s2 ← lift (Array.to_slice ends)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let s4 ← seed_engine.hash.prf a1 (Rust.toStr "frazil/commit") s3
    let out1 ← alloc.vec.Vec.push out s4
    ok (cont (iter1, out1))

/-- [frazil::commit::streams]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.streams_loop
  (share : key.Share) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (digest : Array Std.U8 64#usize) (out : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (alloc.vec.Vec mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, out1) => commit.streams_loop.body share a layer digest iter1
      out1)
    (iter, out)

/-- [frazil::commit::streams]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.streams
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  (digest : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec mldsa.keccak.Stream)
  := do
  let out :=
    alloc.vec.Vec.with_capacity mldsa.keccak.Stream share.group.profile.n
  commit.streams_loop share
    { start := 0#usize, «end» := share.group.profile.n } share.group.kid layer
    digest out

/-- [frazil::commit::image]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.image
  (group : key.Group) (mu : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      5#usize
  let mask ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#u32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 6#usize
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) mask
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 mu
  let s3 := as_flattened_mut_back s2
  let v3 := deref_mut_back1 s3
  let mask1 := deref_mut_back v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) mask1
  let s4 := alloc.vec.Vec.deref v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) out
  let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
  let s6 ← mldsa.ring.Matrix.times group.a s4 s5
  let v6 := deref_mut_back3 s6
  ok (deref_mut_back2 v6)

/-- [frazil::commit::both]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.both
  (share : key.Share) (p : (items.Nonce × Std.Usize))
  (seed : Array Std.U8 64#usize) (pads : Slice mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Slice mldsa.keccak.Stream) × (alloc.vec.Vec Std.U8))
  := do
  let (nonce, a) := p
  let s := alloc.vec.Vec.deref nonce.mask
  let product ← commit.image share.group s
  let s1 := alloc.vec.Vec.deref nonce.mask
  let (wide, pads1) ← commit.terms share (nonce, a, 0#usize) s1 seed pads
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) product
  let s2 := alloc.vec.Vec.deref v
  let s3 ← core.slice.SliceArray.as_flattened s2
  let (narrow, pads2) ← commit.terms share (nonce, a, 1#usize) s3 seed pads1
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s5 ← commit.tops s4 share.group.profile.digits
  let b ← levers.Profile.pulls share.group.profile levers.CUT
  if b
  then
    let v2 := deref_mut_back1 s5
    let narrow1 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) narrow1
    let s6 := alloc.vec.Vec.deref v3
    let out1 ← commit.levers.put wide s6 share.group.profile.digits out
    ok (pads2, out1)
  else
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) wide
    let s6 := alloc.vec.Vec.deref v2
    ct.open_slice core.marker.CopyU32 s6
    let v3 := deref_mut_back1 s5
    let narrow1 := deref_mut_back v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) narrow1
    let s7 := alloc.vec.Vec.deref v4
    ct.open_slice core.marker.CopyU32 s7
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) wide
    let s8 := alloc.vec.Vec.deref v5
    let out1 ← seed_engine.wire.put_values out s8 23#usize
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) narrow1
    let s9 := alloc.vec.Vec.deref v6
    let out2 ← seed_engine.wire.put_values out1 s9 share.group.profile.digits
    ok (pads2, out2)

/-- [frazil::commit::send]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.send_loop.body
  (share : key.Share) (fresh : Array Std.U8 48#usize)
  (digest : Array Std.U8 64#usize) (nonces : Slice items.Nonce)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (pads : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec mldsa.keccak.Stream)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let n ← Slice.index_usize nonces a
    let sealed1 ←
      match n.seed with
      | none => commit.seed share (Rust.toStr "frazil/noise") fresh digest a
      | some sealed2 => ok sealed2
    let seed ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) sealed1
    let n1 ← Slice.index_usize nonces a
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) seed
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pads)
    let (s1, out1) ← commit.both share (n1, a) a1 s out
    let pads1 := deref_mut_back s1
    ok (cont (iter1, out1, pads1))

/-- [frazil::commit::send]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.send_loop
  (iter : core.ops.range.Range Std.Usize) (share : key.Share)
  (fresh : Array Std.U8 48#usize) (out : alloc.vec.Vec Std.U8)
  (digest : Array Std.U8 64#usize) (nonces : Slice items.Nonce)
  (pads : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, pads1) => commit.send_loop.body share fresh digest
      nonces iter1 out1 pads1)
    (iter, out, pads)

/-- [frazil::commit::send]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.send
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  (p : ((Array Std.U8 64#usize) × (Slice items.Nonce)))
  (fresh : Array Std.U8 48#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (digest, nonces) := p
  let pads ← commit.streams share layer digest
  let i := Slice.len nonces
  commit.send_loop { start := 0#usize, «end» := i } share fresh out digest
    nonces pads

/-- [frazil::commit::take]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.take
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
    let b1 ← levers.Profile.pulls p levers.CUT
    if b1
    then commit.levers.take p p1 b e digits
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

/-- [frazil::commit::middle]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.middle_loop.body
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

/-- [frazil::commit::middle]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.middle_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (digits : Slice Std.U32) (w : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, w1) => commit.middle_loop.body p digits iter1 w1)
    (iter, w)

/-- [frazil::commit::middle]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.middle
  (p : profile.Profile) (digits : Slice Std.U32) (w : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len w
  commit.middle_loop { start := 0#usize, «end» := i } p digits w

/-- [frazil::commit::add]: loop body 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil.commit.add_loop.body
  (attempt : Std.Usize) (parts : Slice (alloc.vec.Vec Std.U8))
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (e : alloc.vec.Vec Std.U32) (digits : alloc.vec.Vec Std.U32)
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
    let b2 ← core.result.Result.is_ok result
    if b2
    then
      let v ← Slice.index_usize parts j
      let s1 := alloc.vec.Vec.deref v
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut e)
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut digits)
      let (result1, s4, s5) ←
        commit.take
          {
            form := f,
            t := i,
            n := i1,
            f := i2,
            slots := i3,
            panels := a,
            digits := i4,
            row := r,
            last := i5,
            level := i6,
            late := b,
            seeds := s,
            cheaters := i7,
            signers := i8,
            firm := b1,
            guards := g,
            levers := i9
          } (attempt, j) s1 s2 s3
      let digits1 := deref_mut_back1 s5
      let e1 := deref_mut_back s4
      ok (cont (iter1, e1, digits1, result1))
    else ok (cont (iter1, e, digits, result))

/-- [frazil::commit::add]: loop 0:
    Source: 'frazil/src/commit.rs' -/
@[rust_loop]
def _root_.frazil.commit.add_loop
  (iter : core.ops.range.Range Std.Usize) (attempt : Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (e : alloc.vec.Vec Std.U32) (digits : alloc.vec.Vec Std.U32)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) ×
    (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, e1, digits1, result1) => commit.add_loop.body attempt parts f
      i i1 i2 i3 a i4 r i5 i6 b s i7 i8 b1 g i9 iter1 e1 digits1 result1)
    (iter, e, digits, result)

/-- [frazil::commit::add]:
    Source: 'frazil/src/commit.rs' -/
def _root_.frazil.commit.add
  (group : key.Group) (attempt : Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U16)) seed_engine.Abort)
  := do
  let i ← Array.index_usize profile.PLACES 0#usize
  let e ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 ← Array.index_usize profile.PLACES 1#usize
  let digits ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let (e1, digits1, result) ←
    commit.add_loop { start := 0#usize, «end» := group.profile.n } attempt
      parts group.profile.form group.profile.t group.profile.n group.profile.f
      group.profile.slots group.profile.panels group.profile.digits
      group.profile.row group.profile.last group.profile.level
      group.profile.late group.profile.seeds group.profile.cheaters
      group.profile.signers group.profile.firm group.profile.guards
      group.profile.levers e digits (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← levers.Profile.pulls group.profile levers.CUT
    let e2 ←
      if b
      then
        do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut e1)
        let s1 ← commit.levers.middle group.profile s
        ok (deref_mut_back s1)
      else ok e1
    let s := alloc.vec.Vec.deref e2
    let w ← view.times group s
    let s1 := alloc.vec.Vec.deref digits1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
    let s3 ← commit.middle group.profile s1 s2
    let w1 := deref_mut_back s3
    let s4 := alloc.vec.Vec.deref w1
    let v ← view.phases s4
    ok (core.result.Result.Ok (e2, v))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U16))
      (core.convert.FromSame seed_engine.Abort) residual

end frazil
