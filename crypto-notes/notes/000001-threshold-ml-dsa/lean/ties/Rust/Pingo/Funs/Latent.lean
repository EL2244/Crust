-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Hash
import Rust.Pingo.Funs.LatentDirection
import Rust.Pingo.Funs.LatentRotation
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Stream
import Rust.Pingo.Funs.Wide
import Rust.Pingo.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::latent::{impl core::ops::drop::Drop for pingo::latent::Fixed}::drop]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.Fixed.Insts.CoreOpsDropDrop.drop
  (self : latent.Fixed) : Result latent.Fixed := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.direction
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) self.a
  let i ←
    zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes self.u
  ok { direction := v, a, u := i }

/-- [pingo::latent::word]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.word
  (d : glaze.draw.Draw) : Result (Std.U64 × glaze.draw.Draw) := do
  let b := Array.repeat 4#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (d1, s1) ← glaze.draw.Draw.fill d s
  let b1 := to_slice_mut_back s1
  let i ← lift (core.num.U32.from_le_bytes b1)
  let i1 ← lift (UScalar.cast .U64 i)
  ok (i1, d1)

/-- [pingo::latent::round]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.round (x : Std.I128) (coin1 : Std.U64) : Result Std.I64 := do
  let i ← glaze.latent.BITS - params.DIRECTION_BITS
  let i1 ← i - 32#u32
  let i2 ← x >>> i1
  let i3 ← lift (IScalar.cast .I64 i2)
  let i4 ← lift (UScalar.hcast .I64 coin1)
  let i5 ← lift (core.num.I64.wrapping_add i3 i4)
  i5 >>> 32#i32

/-- [pingo::latent::fix]: loop body 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.fix_loop.body
  (direction : alloc.vec.Vec Std.I128) (iter : core.ops.range.Range Std.Usize)
  (d : glaze.draw.Draw) (a : Array Std.I64 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (Array Std.I64 257#usize)) (glaze.draw.Draw × (Array Std.I64 257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, a))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        direction i
    let (i2, d1) ← latent.word d
    let i3 ← latent.round i1 i2
    let a1 ← Array.update a i i3
    ok (cont (iter1, d1, a1))

/-- [pingo::latent::fix]: loop 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop]
def _root_.pingo.latent.fix_loop
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (direction : alloc.vec.Vec Std.I128) (a : Array Std.I64 257#usize) :
  Result (glaze.draw.Draw × (Array Std.I64 257#usize))
  := do
  loop
    (fun (iter1, d1, a1) => latent.fix_loop.body direction iter1 d1 a1)
    (iter, d, a)

/-- [pingo::latent::fix]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.fix
  (d : glaze.draw.Draw) : Result (latent.Fixed × glaze.draw.Draw) := do
  let (direction, d1) ← latent.direction.draw d
  let a := Array.repeat 257#usize 0#i64
  let (d2, a1) ←
    latent.fix_loop { start := 0#usize, «end» := params.DIM } d1 direction a
  let (i, d3) ← latent.word d2
  ok ({ direction, a := a1, u := i }, d3)

/-- [pingo::latent::{impl pingo::latent::rotation::Source for pingo::stream::Four}::fill]: loop body 1:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.Insts.PingoLatentRotationSource.fill_loop0_loop0.body
  (part : Std.Usize) (block : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    136#usize)) (Array Std.U64 136#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← stream.WORDS * part
    let i1 ← i + w
    let «at» ← stream.LANES * i1
    let i2 ← «at» + stream.LANES
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) out
        { start := «at», «end» := i2 }
    let a ← Slice.index_usize block w
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [pingo::latent::{impl pingo::latent::rotation::Source for pingo::stream::Four}::fill]: loop 1:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.Insts.PingoLatentRotationSource.fill_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 136#usize)
  (part : Std.Usize) (block : Slice (Array Std.U64 4#usize)) :
  Result (Array Std.U64 136#usize)
  := do
  loop
    (fun (iter1, out1) =>
      stream.Four.Insts.PingoLatentRotationSource.fill_loop0_loop0.body part
      block iter1 out1)
    (iter, out)

/-- [pingo::latent::{impl pingo::latent::rotation::Source for pingo::stream::Four}::fill]: loop body 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.Insts.PingoLatentRotationSource.fill_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : stream.Four)
  (out : Array Std.U64 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stream.Four × (Array
    Std.U64 136#usize)) (stream.Four × (Array Std.U64 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some part =>
    let (block, self1) ← stream.Four.block self
    let out1 ←
      stream.Four.Insts.PingoLatentRotationSource.fill_loop0_loop0
        { start := 0#usize, «end» := stream.WORDS } out part block
    ok (cont (iter1, self1, out1))

/-- [pingo::latent::{impl pingo::latent::rotation::Source for pingo::stream::Four}::fill]: loop 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.Insts.PingoLatentRotationSource.fill_loop0
  (iter : core.ops.range.Range Std.Usize) (self : stream.Four)
  (out : Array Std.U64 136#usize) :
  Result (stream.Four × (Array Std.U64 136#usize))
  := do
  loop
    (fun (iter1, self1, out1) =>
      stream.Four.Insts.PingoLatentRotationSource.fill_loop0.body iter1 self1
      out1)
    (iter, self, out)

/-- [pingo::latent::{impl pingo::latent::rotation::Source for pingo::stream::Four}::fill]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.stream.Four.Insts.PingoLatentRotationSource.fill
  (self : stream.Four) (out : Array Std.U64 136#usize) :
  Result (stream.Four × (Array Std.U64 136#usize))
  := do
  let i ← stream.LANES * stream.WORDS
  let i1 ← latent.rotation.CHUNK / i
  stream.Four.Insts.PingoLatentRotationSource.fill_loop0
    { start := 0#usize, «end» := i1 } self out

/-- Trait implementation: [pingo::latent::{impl pingo::latent::rotation::Source for pingo::stream::Four}]
    Source: 'glaze/shared/src/latent.rs' -/
@[reducible]
def _root_.pingo.stream.Four.Insts.PingoLatentRotationSource : latent.rotation.Source
  stream.Four := {
  fill := stream.Four.Insts.PingoLatentRotationSource.fill
}

/-- [pingo::latent::twist]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.twist
  (tr : Array Std.U8 64#usize) (b : Std.Usize) (k : Std.Usize)
  (party : Std.Usize) :
  Result latent.Twist
  := do
  let first := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut first)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) tr
      { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let input := Array.repeat 38#usize 0#u8
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) input
      { «end» := 32#usize }
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) tr
      { start := 32#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let input1 := index_mut_back s5
  let (s6, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) input1
      { start := 32#usize, «end» := 34#usize }
  let a ← hash.number b
  let s7 ← lift (Array.to_slice a)
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let input2 := index_mut_back1 s8
  let (s9, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) input2
      { start := 34#usize, «end» := 36#usize }
  let a1 ← hash.number k
  let s10 ← lift (Array.to_slice a1)
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
  let input3 := index_mut_back2 s11
  let (s12, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) input3
      { start := 36#usize }
  let a2 ← hash.number party
  let s13 ← lift (Array.to_slice a2)
  let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s12 s13
  let l ← stream.Label.new (Rust.toStr "pingo/twist")
  let first1 := to_slice_mut_back s2
  let a3 := Array.repeat 4#usize first1
  let input4 := index_mut_back3 s14
  let s15 ← lift (Array.to_slice input4)
  let f ←
    stream.Four.new l a3 (Array.make 4#usize [ 0#u64, 1#u64, 2#u64, 3#u64 ])
      s15
  let pairs ←
    latent.rotation.Pairs.new stream.Four.Insts.PingoLatentRotationSource f
  let (i, pairs1) ←
    latent.rotation.Pairs.word stream.Four.Insts.PingoLatentRotationSource
      pairs
  let i1 ← 1#u64 <<< params.RANK_BITS
  let i2 ← i1 - 1#u64
  let shift ← lift (i &&& i2)
  let (r, _) ←
    latent.rotation.Rotation.read stream.Four.Insts.PingoLatentRotationSource
      pairs1
  ok { shift, rotation := r }

/-- [pingo::latent::{pingo::latent::Twist}::void]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.Twist.void (self : latent.Twist) : Result Bool := do
  latent.rotation.Rotation.void self.rotation

/-- [pingo::latent::below]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.below (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_sub a b)
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← i1 >>> 63#i32
  let i3 ← lift (IScalar.hcast .U64 i2)
  core.hint.black_box i3

/-- [pingo::latent::shell]: loop body 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.shell_loop.body
  (rank : Std.U64) (iter : core.ops.range.Range Std.Usize) (l : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done l)
  | some j =>
    let a ← params.TAILS
    let i ← Array.index_usize a j
    let i1 ← latent.below rank i
    let i2 ← lift (i1 &&& 1#u64)
    let l1 ← lift (core.num.U64.wrapping_add l i2)
    ok (cont (iter1, l1))

/-- [pingo::latent::shell]: loop 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop]
def _root_.pingo.latent.shell_loop
  (iter : core.ops.range.Range Std.Usize) (rank : Std.U64) (l : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, l1) => latent.shell_loop.body rank iter1 l1)
    (iter, l)

/-- [pingo::latent::shell]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.shell (rank : Std.U64) : Result Std.Usize := do
  let l ←
    latent.shell_loop { start := 1#usize, «end» := params.SHELLS } rank 0#u64
  ok (UScalar.cast .Usize l)

/-- [pingo::latent::RHO_BITS]
    Source: 'glaze/shared/src/latent.rs' -/
@[global_simps, irreducible] def _root_.pingo.latent.RHO_BITS : Std.U32 := 112#u32

/-- [pingo::latent::STARTS]
    Source: 'glaze/shared/src/latent.rs' -/
@[global_simps, irreducible]
def _root_.pingo.latent.STARTS : Array Std.I128 17#usize :=
  Array.make 17#usize [
    41538374868278621028243970633760768#i128,
    80667434722977357488922043499626854#i128,
    83130868561794918875080867591945350#i128,
    84303234364911321716009848535334048#i128,
    85618905906977177458512754159644984#i128,
    86865427610358779449060163957106719#i128,
    88014978473359776383025752184604197#i128,
    89356864461093635390568473133504576#i128,
    90529881150376468655532497519491217#i128,
    91845336243184242198108277755773160#i128,
    93079240668993208317922225026953814#i128,
    94747970870714836358234174521721756#i128,
    96941159297611287196989851401554442#i128,
    99481322147239302727122257297521083#i128,
    102765522093563724349311506716109048#i128,
    106959475408516917541838429881626123#i128,
    124707552175572167233524294494162123#i128
    ]

/-- [pingo::latent::SCALES]
    Source: 'glaze/shared/src/latent.rs' -/
@[global_simps, irreducible]
def _root_.pingo.latent.SCALES : Array Std.I128 16#usize :=
  Array.make 16#usize [
    626335181821643335931383650761800439#i128,
    619605926231529613916761352809771562#i128,
    619486408747376517417006691232926844#i128,
    619765539237104841060332277523717695#i128,
    620331556070945010964873358859687415#i128,
    621118323335487177139920752851161640#i128,
    622192589442465541115520684905412103#i128,
    623551836948503747538484141549075664#i128,
    625145877703397323502455406995970851#i128,
    627061603606032140042832725593940971#i128,
    629503623844585380452472361826051710#i128,
    633216397431021688573056571658889114#i128,
    638575080162513166419188602096873809#i128,
    646053676352973400933964233242171596#i128,
    657227024924739035271860124698058706#i128,
    677239929995903324191072196603320248#i128
    ]

/-- [pingo::latent::series]: loop body 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.series_loop.body
  (out : Array Std.U128 29#usize) (k : Std.Usize) :
  Result (ControlFlow ((Array Std.U128 29#usize) × Std.Usize) (Array Std.U128
    29#usize))
  := do
  if k < 29#usize
  then
    let i ← k - 1#usize
    let i1 ← Array.index_usize out i
    let i2 ← lift (UScalar.cast .U128 k)
    let i3 ← i1 / i2
    let a ← Array.update out k i3
    let k1 ← k + 1#usize
    ok (cont (a, k1))
  else ok (done out)

/-- [pingo::latent::series]: loop 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop]
def _root_.pingo.latent.series_loop
  (out : Array Std.U128 29#usize) (k : Std.Usize) :
  Result (Array Std.U128 29#usize)
  := do
  loop
    (fun (out1, k1) => latent.series_loop.body out1 k1)
    (out, k)

/-- [pingo::latent::series]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.series : Result (Array Std.U128 29#usize) := do
  let i ← 1#u128 <<< 120#i32
  let out := Array.repeat 29#usize i
  latent.series_loop out 1#usize

/-- [pingo::latent::EXP]
    Source: 'glaze/shared/src/latent.rs' -/
@[global_simps, irreducible]
def _root_.pingo.latent.EXP : Result (Array Std.U128 29#usize) := latent.series

/-- [pingo::latent::mul]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.mul
  (a : Std.U128) (b : Std.U128) (n : Std.U32) : Result Std.U128 := do
  let (hi, lo) ← glaze.fixed.wide_mul a b
  let i ← 128#u32 - n
  let i1 ← hi <<< i
  let i2 ← lo >>> n
  ok (i1 ||| i2)

/-- [pingo::latent::bounds]: loop body 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.bounds_loop.body
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize) (low : Std.I128)
  (high : Std.I128) (scale : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128 × Std.I128 ×
    Std.I128) (Std.I128 × Std.I128 × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high, scale))
  | some j =>
    let i ← lift (UScalar.cast .U64 l)
    let i1 ← lift (UScalar.cast .U64 j)
    let i2 ← lift (i ^^^ i1)
    let here ← latent.below i2 1#u64
    let i3 ← Array.index_usize latent.STARTS j
    let low1 ← wide.pick here i3 low
    let i4 ← j + 1#usize
    let i5 ← Array.index_usize latent.STARTS i4
    let i6 ← i5 - 1#i128
    let high1 ← wide.pick here i6 high
    let i7 ← Array.index_usize latent.SCALES j
    let scale1 ← wide.pick here i7 scale
    ok (cont (iter1, low1, high1, scale1))

/-- [pingo::latent::bounds]: loop 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop]
def _root_.pingo.latent.bounds_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize) (low : Std.I128)
  (high : Std.I128) (scale : Std.I128) :
  Result (Std.I128 × Std.I128 × Std.I128)
  := do
  loop
    (fun (iter1, low1, high1, scale1) => latent.bounds_loop.body l iter1 low1
      high1 scale1)
    (iter, low, high, scale)

/-- [pingo::latent::bounds]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.bounds
  (l : Std.Usize) : Result (Std.U128 × Std.U128 × Std.U128) := do
  let (low, high, scale) ←
    latent.bounds_loop { start := 0#usize, «end» := params.SHELLS } l 0#i128
      0#i128 0#i128
  let i ← lift (IScalar.hcast .U128 low)
  let i1 ← lift (core.num.I128.wrapping_sub high low)
  let i2 ← lift (IScalar.hcast .U128 i1)
  let i3 ← lift (IScalar.hcast .U128 scale)
  ok (i, i2, i3)

/-- [pingo::latent::chance]: loop body 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.chance_loop0.body
  (x : Std.U128)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (e : Std.U128) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done e)
  | some k =>
    let a ← latent.EXP
    let i ← Array.index_usize a k
    let i1 ← latent.mul e x 120#u32
    let e1 ← lift (core.num.U128.wrapping_add i i1)
    ok (cont (iter1, e1))

/-- [pingo::latent::chance]: loop 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop]
def _root_.pingo.latent.chance_loop0
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (x : Std.U128) (e : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, e1) => latent.chance_loop0.body x iter1 e1)
    (iter, e)

/-- [pingo::latent::chance]: loop body 1:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.chance_loop1.body
  (iter : core.ops.range.Range Std.I32) (h : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done h)
  | some _ => let h1 ← latent.mul h h 120#u32
              ok (cont (iter1, h1))

/-- [pingo::latent::chance]: loop 1:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop]
def _root_.pingo.latent.chance_loop1
  (iter : core.ops.range.Range Std.I32) (h : Std.U128) : Result Std.U128 := do
  loop
    (fun (iter1, h1) => latent.chance_loop1.body iter1 h1)
    (iter, h)

/-- [pingo::latent::chance]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.chance (rho : Std.U128) (scale : Std.U128) : Result Std.U128 := do
  let i ← 5#i128 <<< 117#i32
  let i1 ← lift (UScalar.hcast .I128 rho)
  let i2 ← lift (UScalar.hcast .I128 rho)
  let i3 ← core.num.I128.wrapping_neg i2
  let w ← wide.Wide.product i1 i3
  let i4 ← wide.Wide.down w 114#u32
  let i5 ← lift (core.num.I128.wrapping_add i i4)
  let a ← latent.EXP
  let x ← lift (IScalar.hcast .U128 i5)
  let s ← lift (Array.to_slice a)
  let i6 := Slice.len s
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := i6 }
  let e ← latent.chance_loop0 iter x 0#u128
  let i7 ← latent.mul scale rho 116#u32
  let i8 ← latent.mul e e 120#u32
  let h ← latent.mul i7 i8 120#u32
  latent.chance_loop1 { start := 0#i32, «end» := 8#i32 } h

/-- [pingo::latent::number_of]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.number_of
  (d : glaze.draw.Draw) (bytes : Std.Usize) :
  Result (Std.U128 × glaze.draw.Draw)
  := do
  let a := Array.repeat 16#usize 0#u8
  let b ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
      { «end» := bytes }
  let (d1, s1) ← glaze.draw.Draw.fill d s
  let a2 := index_mut_back s1
  let b1 := deref_mut_back a2
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      16#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) b1
  let i ← lift (core.num.U128.from_le_bytes a3)
  ok (i, d1)

/-- [pingo::latent::draw]: loop body 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.draw_loop0.body
  (low : Std.U128) (width : Std.U128) (scale : Std.U128) (d : glaze.draw.Draw)
  :
  Result (ControlFlow glaze.draw.Draw (glaze.draw.Draw × Std.U128))
  := do
  let (i, d1) ← latent.number_of d 16#usize
  let (i1, _) ← glaze.fixed.wide_mul width i
  let rho ← lift (core.num.U128.wrapping_add low i1)
  let (i2, d2) ← latent.number_of d1 15#usize
  let i3 ← latent.chance rho scale
  let i4 ← lift (core.num.U128.wrapping_sub i2 i3)
  let i5 ← i4 >>> 127#i32
  let b ← ct.open core.core.marker.CopyBool (i5 = 1#u128)
  if b
  then ok (done (d2, rho))
  else ok (cont d2)

/-- [pingo::latent::draw]: loop 0:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop]
def _root_.pingo.latent.draw_loop0
  (d : glaze.draw.Draw) (low : Std.U128) (width : Std.U128) (scale : Std.U128)
  :
  Result (glaze.draw.Draw × Std.U128)
  := do
  loop
    (fun d1 => latent.draw_loop0.body low width scale d1)
    d

/-- [pingo::latent::draw]: loop body 1:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.draw_loop1.body
  (rho : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) g i
    let w ← wide.Wide.product rho i1
    let i2 ← wide.Wide.down w latent.RHO_BITS
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        g i
    let g1 := index_mut_back i2
    ok (cont (iter1, g1))

/-- [pingo::latent::draw]: loop 1:
    Source: 'glaze/shared/src/latent.rs' -/
@[rust_loop]
def _root_.pingo.latent.draw_loop1
  (iter : core.ops.range.Range Std.Usize) (rho : Std.I128)
  (g : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, g1) => latent.draw_loop1.body rho iter1 g1)
    (iter, g)

/-- [pingo::latent::draw]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.draw
  (d : glaze.draw.Draw) (f : latent.Fixed) (t : latent.Twist) :
  Result (glaze.latent.Latent × glaze.draw.Draw)
  := do
  let i ← lift (core.num.U64.wrapping_add f.u t.shift)
  let i1 ← 1#u64 <<< params.RANK_BITS
  let i2 ← i1 - 1#u64
  let i3 ← lift (i &&& i2)
  let shell ← latent.shell i3
  let (low, width, scale) ← latent.bounds shell
  let (d1, rho) ← latent.draw_loop0 d low width scale
  let rho1 ← lift (UScalar.hcast .I128 rho)
  let s := alloc.vec.Vec.deref f.direction
  let g ← latent.rotation.Rotation.apply t.rotation s
  let g1 ← latent.draw_loop1 { start := 0#usize, «end» := params.DIM } rho1 g
  ok ({ shell, rho := rho1, g := g1 }, d1)

/-- [pingo::latent::radius]:
    Source: 'glaze/shared/src/latent.rs' -/
def _root_.pingo.latent.radius (l : glaze.latent.Latent) : Result Std.I64 := do
  let i ← latent.RHO_BITS - params.RADIUS_BITS
  let i1 ← i - 1#u32
  let i2 ← 1#i128 <<< i1
  let i3 ← lift (core.num.I128.wrapping_add l.rho i2)
  let i4 ← latent.RHO_BITS - params.RADIUS_BITS
  let i5 ← i3 >>> i4
  ok (IScalar.cast .I64 i5)

end pingo
