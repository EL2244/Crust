-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.Audit
import Rust.MoulinMajorityFull.Funs.EngineCheck
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.PackedCover
import Rust.MoulinMajorityFull.Funs.PackedSizes
import Rust.MoulinMajorityFull.Funs.PackedSums
import Rust.MoulinMajorityFull.Funs.PackedUnits
import Rust.MoulinMajorityFull.Funs.Prep
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.PackedProgram
import Rust.MoulinMajorityFull.Types.PackedSizes
import Rust.MoulinMajorityFull.Types.PackedSums
import Rust.MoulinMajorityFull.Types.Prep
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::deal::per]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.per
  (count : Std.Usize) (width : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil count width

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::PackedDeals}::new]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.PackedDeals.new
  (parties : Slice Std.U8) (signers : Slice Std.U8) (f : Std.Usize)
  (k : Std.Usize) (attempts : Std.Usize) (sizes : packed.sizes.PackedSizes)
  (candidates : Std.Usize) :
  Result packed.deal.PackedDeals
  := do
  let a ← engine.check.pieces sizes.products
  let k1 ← Array.index_usize a 0#usize
  let k2 ← Array.index_usize a 1#usize
  let i := Slice.len parties
  let width ← i - f
  let i1 ← 11#usize * attempts
  let i2 ← packed.deal.per i1 width
  let mixing ← sizes.c * i2
  let i3 ← 242#usize * sizes.groups
  let i4 ← sizes.cx + i3
  let tied ← packed.deal.per i4 width
  let i5 ← f + k
  let i6 ← i5 - 1#usize
  let i7 ← width * mixing
  let i8 ← i7 + sizes.signs
  let i9 ← i8 + sizes.masks
  let i10 ← i9 + 24#usize
  let plain ← packed.sums.Layout.new parties parties i6 width i10
  let i11 ← 256#usize * attempts
  let i12 ← 2856#usize + i11
  let i13 ← 16#usize * k1
  let i14 ← i12 + i13
  let i15 ← 16#usize * k2
  let rest ← i14 + i15
  let i16 ← width * k
  let i17 ← i16 * tied
  let i18 ← i17 + rest
  let kept ← packed.sums.Layout.new parties signers f width i18
  let i19 ← 2816#usize * candidates
  let i20 ← i19 + 32#usize
  let kept_q ← packed.sums.Layout.new parties signers f width i20
  let i21 ← mixing + tied
  let i22 ← width * i21
  let i23 ← i22 + sizes.signs
  let i24 ← i23 + sizes.masks
  let i25 ← 2#usize * sizes.groups
  let covered ← i24 + i25
  let i26 := Slice.len parties
  let i27 ← i26 - 1#usize
  let covers ← packed.sums.Layout.new parties parties i27 width covered
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 parties
  ok
    {
      parties := v,
      plain,
      kept,
      kept_q,
      covers,
      k,
      width,
      mixing,
      tied,
      cx := sizes.cx,
      signs := sizes.signs,
      attempts
    }

/-- [moulin_majority_full::packed::deal::of]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.of
  (quorum1 : quorum.Quorum) (attempts : Std.Usize) :
  Result packed.deal.PackedDeals
  := do
  let parties ← quorum.Quorum.points quorum1 quorum.Side.Old
  let signers ← quorum.Quorum.points quorum1 quorum.Side.Signers
  let sizes ← packed.sizes.PackedSizes.new attempts quorum1.k
  let s := alloc.vec.Vec.deref parties
  let s1 := alloc.vec.Vec.deref signers
  let i ← audit.candidates quorum1.kind attempts
  packed.deal.PackedDeals.new s s1 quorum1.f quorum1.k attempts sizes i

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::PackedDeals}::entries_form]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.PackedDeals.entries_form
  (self : packed.deal.PackedDeals) (dealer : Std.U8) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  let i ← packed.sums.Layout.entries self.plain dealer
  let v ← wire.Vector.values i
  let i1 ← packed.sums.Layout.entries self.kept dealer
  let v1 ← wire.Vector.values i1
  let i2 ← packed.sums.Layout.entries self.kept_q dealer
  let v2 ← wire.Vector.values_q i2
  let i3 ← self.k - 1#usize
  let i4 ← packed.sums.Layout.dealings self.covers
  let i5 ← i3 * i4
  let v3 ← wire.Vector.values i5
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ v, v1, v2, v3 ] : Array
      wire.Vector 4#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::PackedDeals}::entry_bytes]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.PackedDeals.entry_bytes
  (self : packed.deal.PackedDeals) (dealer : Std.U8) : Result Std.Usize := do
  let v ← packed.deal.PackedDeals.entries_form self dealer
  let s := alloc.vec.Vec.deref v
  wire.len s

/-- [moulin_majority_full::packed::deal::entry_bytes]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.entry_bytes
  (quorum1 : quorum.Quorum) (attempts : Std.Usize) : Result Std.Usize := do
  let parties ← quorum.Quorum.points quorum1 quorum.Side.Old
  let pd ← packed.deal.of quorum1 attempts
  let i := alloc.vec.Vec.len parties
  let i1 ← i - 1#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) parties
      i1
  packed.deal.PackedDeals.entry_bytes pd i2

/-- [moulin_majority_full::packed::deal::hidden_place]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.hidden_place
  (width : Std.Usize) (k : Std.Usize) (mixing : Std.Usize) (cover : Std.Usize)
  (s : Std.Usize) :
  Result Std.Usize
  := do
  let i ← cover / width
  let g ← i - mixing
  let r ← cover % width
  let i1 ← k * g
  let i2 ← i1 + s
  let i3 ← width * i2
  i3 + r

/-- [moulin_majority_full::packed::deal::mixing_at]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.mixing_at
  (width : Std.Usize) (c : Std.Usize) (p : Std.Usize) : Result Std.Usize := do
  let i ← p / c
  let i1 ← i / width
  let i2 ← c * i1
  let i3 ← p % c
  let i4 ← i2 + i3
  let i5 ← width * i4
  let i6 ← p / c
  let i7 ← i6 % width
  i5 + i7

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::PackedDeals}::program_layout]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.PackedDeals.program_layout
  (self : packed.deal.PackedDeals) : Result packed.program.Layout := do
  let i ← packed.sums.Layout.impl.count self.covers
  let i1 ← packed.sums.Layout.impl.count self.plain
  let i2 ← packed.sums.Layout.impl.count self.kept
  ok
    {
      k := self.k,
      attempts := self.attempts,
      width := self.width,
      mixing := self.mixing,
      tied := self.tied,
      cx := self.cx,
      covers := i,
      plain := i1,
      kept := i2,
      signs := self.signs
    }

/-- [moulin_majority_full::packed::deal::no_points]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.no_points
  (deals : packed.deal.PackedDeals) : Result packed.deal.PackedPoints := do
  let s ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fp)
  let s1 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fp)
  let s2 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fq)
  let s3 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fp)
  let l ← packed.deal.PackedDeals.program_layout deals
  ok { plain := s, kept := s1, kept_q := s2, covers := s3, layout := l }

/-- [moulin_majority_full::packed::deal::pairs]: loop body 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.pairs_loop.body
  (me : Std.Usize) (iter : core.ops.range.Range Std.Usize) (from_me : Bool)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (Array Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != me
    then
      if from_me
      then
        let out1 ←
          alloc.vec.Vec.push out (Array.make 2#usize [ me, j ] : Array
            Std.Usize 2#usize)
        ok (cont (iter1, true, out1))
      else
        let out1 ←
          alloc.vec.Vec.push out (Array.make 2#usize [ j, me ] : Array
            Std.Usize 2#usize)
        ok (cont (iter1, false, out1))
    else ok (cont (iter1, from_me, out))

/-- [moulin_majority_full::packed::deal::pairs]: loop 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (from_me : Bool)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, from_me1, out1) => packed.deal.pairs_loop.body me iter1
      from_me1 out1)
    (iter, from_me, out)

/-- [moulin_majority_full::packed::deal::pairs]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.pairs
  (quorum1 : quorum.Quorum) (side : quorum.Side) (me : Std.Usize)
  (from_me : Bool) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  let places ← quorum.Quorum.places quorum1 side
  let i ← places.end - places.start
  let out := alloc.vec.Vec.with_capacity (Array Std.Usize 2#usize) i
  packed.deal.pairs_loop places me from_me out

/-- [moulin_majority_full::packed::deal::streams]: loop body 1:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.streams_loop0_loop0.body
  (link1 : link.Link) (label : Str) («name» : Slice Std.U8)
  (pairs : Slice (Array Std.Usize 2#usize)) (count : Std.Usize)
  (modulus : Array Std.U8 8#usize) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (lanes : alloc.vec.Vec hash.Stream)
  (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hash.Stream) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec hash.Stream) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lanes, starts))
  | some k =>
    let a ← Slice.index_usize pairs k
    let i ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize pairs k
    let i1 ← Array.index_usize a1 1#usize
    let s ← lift (Array.to_slice modulus)
    let s1 ← link.Link.stream_of_two link1 label i i1 «name» s
    let lanes1 ← alloc.vec.Vec.push lanes s1
    let i2 ← k - first
    let i3 ← count * i2
    let starts1 ← alloc.vec.Vec.push starts i3
    ok (cont (iter1, lanes1, starts1))

/-- [moulin_majority_full::packed::deal::streams]: loop 1:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.streams_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (link1 : link.Link) (label : Str)
  («name» : Slice Std.U8) (pairs : Slice (Array Std.Usize 2#usize))
  (count : Std.Usize) (modulus : Array Std.U8 8#usize) (first : Std.Usize)
  (lanes : alloc.vec.Vec hash.Stream) (starts : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec hash.Stream) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, lanes1, starts1) => packed.deal.streams_loop0_loop0.body link1
      label «name» pairs count modulus first iter1 lanes1 starts1)
    (iter, lanes, starts)

/-- [moulin_majority_full::packed::deal::streams]: loop body 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.streams_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (link1 : link.Link)
  (label : Str) («name» : Slice Std.U8)
  (pairs : Slice (Array Std.Usize 2#usize)) (count : Std.Usize)
  (modulus : Array Std.U8 8#usize) (into : secret.Secret (alloc.vec.Vec F))
  (first : Std.Usize) :
  Result (ControlFlow ((secret.Secret (alloc.vec.Vec F)) × Std.Usize)
    (secret.Secret (alloc.vec.Vec F)))
  := do
  let i := Slice.len pairs
  if first < i
  then
    let i1 := Slice.len pairs
    let i2 ← i1 - first
    let last ← if i2 < 4#usize
               then ok (Slice.len pairs)
               else first + 4#usize
    let i3 ← last - first
    let lanes := alloc.vec.Vec.with_capacity hash.Stream i3
    let i4 ← last - first
    let starts := alloc.vec.Vec.with_capacity Std.Usize i4
    let (lanes1, starts1) ←
      packed.deal.streams_loop0_loop0 { start := first, «end» := last } link1
        label «name» pairs count modulus first lanes starts
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) into
    let i5 ← count * first
    let i6 ← count * last
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice F) v
        { start := i5, «end» := i6 }
    let s1 := alloc.vec.Vec.deref starts1
    let a := Array.repeat 4#usize true
    let i7 ← last - first
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Bool)) a { «end» := i7 }
    let s3 ← hash.draws_into fieldScalarInst lanes1 count s s1 s2
    let v1 := index_mut_back s3
    let into1 := deref_mut_back v1
    ok (cont (into1, last))
  else ok (done into)

/-- [moulin_majority_full::packed::deal::streams]: loop 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.streams_loop0
  {F : Type} (fieldScalarInst : field.Scalar F) (link1 : link.Link)
  (label : Str) («name» : Slice Std.U8)
  (pairs : Slice (Array Std.Usize 2#usize)) (count : Std.Usize)
  (modulus : Array Std.U8 8#usize) (into : secret.Secret (alloc.vec.Vec F))
  (first : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (into1, first1) => packed.deal.streams_loop0.body fieldScalarInst
      link1 label «name» pairs count modulus into1 first1)
    (into, first)

/-- [moulin_majority_full::packed::deal::streams]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.streams
  {F : Type} (fieldScalarInst : field.Scalar F) (link1 : link.Link)
  (label : Str) («name» : Slice Std.U8)
  (pairs : Slice (Array Std.Usize 2#usize)) (count : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let i ← fieldScalarInst.MODULUS
  let modulus ← lift (core.num.U64.to_le_bytes i)
  let i1 := Slice.len pairs
  let i2 ← count * i1
  let t ← fieldScalarInst.ZERO
  let v ← alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i2
  let into ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  packed.deal.streams_loop0 fieldScalarInst link1 label «name» pairs count
    modulus into 0#usize

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::PackedDeals}::sums_form]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.PackedDeals.sums_form
  (self : packed.deal.PackedDeals) (party : Std.U8) :
  Result (alloc.vec.Vec wire.Vector)
  := do
  let i ← packed.sums.Layout.sum_count self.plain party
  let v ← wire.Vector.values i
  let i1 ← packed.sums.Layout.sum_count self.kept party
  let v1 ← wire.Vector.values i1
  let i2 ← packed.sums.Layout.sum_count self.kept_q party
  let v2 ← wire.Vector.values_q i2
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ v, v1, v2 ] : Array
      wire.Vector 3#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::packed::deal::take_packed]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.take_packed
  (link1 : link.Link) (deals : packed.deal.PackedDeals)
  (made : packed.deal.Made) (sums : Slice Std.U8) :
  Result packed.deal.PackedPoints
  := do
  let quorum1 ←
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let party ← link.Link.party link1
  let from_s ← packed.deal.pairs quorum1 quorum.Side.Old link1.place false
  let form ← packed.deal.PackedDeals.sums_form deals party
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 0#usize
  let first ← wire.Vector.len v
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 0#usize
  let i ← wire.Vector.len v1
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 1#usize
  let i1 ← wire.Vector.len v2
  let second ← i + i1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) sums { «end» := first }
  let plain_sums ←
    wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) sums { start := first, «end» := second }
  let kept_sums ←
    wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar s1
  let v3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 2#usize
  let i2 ← wire.Vector.len v3
  let i3 ← second + i2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) sums { start := second, «end» := i3 }
  let kept_q_sums ←
    wire.read_values field.Fq.Insts.Moulin_majority_fullFieldScalar s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 108#u8, 97#u8, 105#u8, 110#u8 ]))
  let s4 := alloc.vec.Vec.deref from_s
  let i4 ← packed.sums.Layout.dealings deals.plain
  let w ←
    packed.deal.streams field.Fp.Insts.Moulin_majority_fullFieldScalar link1
      (Rust.toStr "point") s3 s4 i4
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) made.plain
  let s5 := alloc.vec.Vec.deref v4
  let v5 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) w
  let s6 := alloc.vec.Vec.deref v5
  let v6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 0#usize
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
      plain_sums { «end» := v6.count }
  let plain ←
    packed.sums.Layout.points field.Fp.Insts.Moulin_majority_fullFieldScalar
      deals.plain party s5 s6 s7
  core.mem.drop w
  let b ← packed.sums.Layout.receives deals.kept party
  let from_w ←
    if b
    then
      alloc.vec.CloneVec.clone (core.clone.CloneArray 2#usize
        core.clone.CloneUsize) from_s
    else ok (alloc.vec.Vec.new (Array Std.Usize 2#usize))
  let s8 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 107#u8, 101#u8, 112#u8, 116#u8 ]))
  let s9 := alloc.vec.Vec.deref from_w
  let i5 ← packed.sums.Layout.dealings deals.kept
  let w1 ←
    packed.deal.streams field.Fp.Insts.Moulin_majority_fullFieldScalar link1
      (Rust.toStr "point") s8 s9 i5
  let v7 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) made.kept
  let s10 := alloc.vec.Vec.deref v7
  let v8 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) w1
  let s11 := alloc.vec.Vec.deref v8
  let v9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 1#usize
  let s12 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
      kept_sums { «end» := v9.count }
  let kept ←
    packed.sums.Layout.points field.Fp.Insts.Moulin_majority_fullFieldScalar
      deals.kept party s10 s11 s12
  core.mem.drop w1
  let s13 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 107#u8, 101#u8, 112#u8, 116#u8 ]))
  let s14 := alloc.vec.Vec.deref from_w
  let i6 ← packed.sums.Layout.dealings deals.kept_q
  let w2 ←
    packed.deal.streams field.Fq.Insts.Moulin_majority_fullFieldScalar link1
      (Rust.toStr "point") s13 s14 i6
  let v10 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) made.kept_q
  let s15 := alloc.vec.Vec.deref v10
  let v11 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) w2
  let s16 := alloc.vec.Vec.deref v11
  let v12 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 2#usize
  let s17 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fq)
      kept_q_sums { «end» := v12.count }
  let kept_q ←
    packed.sums.Layout.points field.Fq.Insts.Moulin_majority_fullFieldScalar
      deals.kept_q party s15 s16 s17
  core.mem.drop w2
  let s18 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 108#u8, 97#u8, 105#u8, 110#u8 ]))
  let s19 := alloc.vec.Vec.deref from_s
  let i7 ← packed.sums.Layout.dealings deals.covers
  let z ←
    packed.deal.streams field.Fp.Insts.Moulin_majority_fullFieldScalar link1
      (Rust.toStr "deal") s18 s19 i7
  let v13 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) made.covers
  let s20 := alloc.vec.Vec.deref v13
  let v14 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) z
  let s21 := alloc.vec.Vec.deref v14
  let s22 ← lift (Array.to_slice (Std.Array.empty field.Fp))
  let covers ←
    packed.sums.Layout.points field.Fp.Insts.Moulin_majority_fullFieldScalar
      deals.covers party s20 s21 s22
  let l ← packed.deal.PackedDeals.program_layout deals
  ok { plain, kept, kept_q, covers, layout := l }

/-- [moulin_majority_full::packed::deal::packed_taking]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.packed_taking
  {T0 : Type} (prepRunningInst : prep.Running T0) (role : T0)
  (deals : packed.deal.PackedDeals) (made : Option packed.deal.Made)
  (received : link.received.Received) :
  Result packed.deal.PackedPoints
  := do
  match made with
  | none => packed.deal.no_points deals
  | some made1 =>
    let o ← prepRunningInst.link role
    match o with
    | none => packed.deal.no_points deals
    | some link1 =>
      let s ← link.received.Received.private received 0#usize
      packed.deal.take_packed link1 deals made1 s

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::PackedDeals}::ties]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.PackedDeals.ties
  (self : packed.deal.PackedDeals) (plain_slots : Slice field.Fp)
  (kept_zero : Slice field.Fp) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i ← packed.sums.Layout.dealings self.covers
  let i1 ← self.k * i
  let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i1
  let ties ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) ties
  let i2 ← self.k * self.mixing
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) v1 { «end» := i2 }
  let i3 ← self.k * self.mixing
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) plain_slots { «end» := i3 }
  let s2 ← core.slice.Slice.copy_from_slice field.Fp.Insts.CoreMarkerCopy s s1
  let v2 := index_mut_back s2
  let ties1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) ties1
  let i4 ← self.k * self.mixing
  let (s3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) v3 { «end» := i4 }
  let f ← packed.units.OVER_256
  let s4 ← packed.units.mix_units self.k s3 f
  let v4 := index_mut_back1 s4
  let ties2 := deref_mut_back1 v4
  let (v5, deref_mut_back2) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) ties2
  let i5 ← self.k * self.mixing
  let i6 ← self.mixing + self.tied
  let i7 ← self.k * i6
  let (s5, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      field.Fp) v5 { start := i5, «end» := i7 }
  let i8 ← self.k * self.tied
  let s6 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) kept_zero { «end» := i8 }
  let s7 ← core.slice.Slice.copy_from_slice field.Fp.Insts.CoreMarkerCopy s5 s6
  let v6 := index_mut_back2 s7
  ok (deref_mut_back2 v6)

/-- [moulin_majority_full::packed::deal::slot_points]: loop body 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.slot_points_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← lift (UScalar.hcast .I64 s)
    let i1 ← 128#i64 + i
    let f ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i1
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::deal::slot_points]: loop 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.slot_points_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => packed.deal.slot_points_loop.body iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::deal::slot_points]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.slot_points
  (k : Std.Usize) : Result (alloc.vec.Vec field.Fp) := do
  let out := alloc.vec.Vec.with_capacity field.Fp k
  let out1 ← alloc.vec.Vec.push out field.Fp.ZERO
  packed.deal.slot_points_loop { start := 1#usize, «end» := k } out1

/-- [moulin_majority_full::packed::deal::dealing]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.dealing
  (link1 : link.Link) (deals : packed.deal.PackedDeals) :
  Result (packed.deal.Made × (alloc.vec.Vec Std.U8) × (secret.Secret
    (alloc.vec.Vec field.Fp)))
  := do
  let quorum1 ←
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let party ← link.Link.party link1
  let slots ← packed.deal.slot_points deals.k
  let to_s ← packed.deal.pairs quorum1 quorum.Side.Old link1.place true
  let to_w ← packed.deal.pairs quorum1 quorum.Side.Signers link1.place true
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 108#u8, 97#u8, 105#u8, 110#u8 ]))
  let s1 := alloc.vec.Vec.deref to_s
  let i ← packed.sums.Layout.dealings deals.plain
  let w ←
    packed.deal.streams field.Fp.Insts.Moulin_majority_fullFieldScalar link1
      (Rust.toStr "point") s s1 i
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) w
  let s2 := alloc.vec.Vec.deref v
  let s3 := alloc.vec.Vec.deref slots
  let plain ←
    packed.sums.Layout.tell field.Fp.Insts.Moulin_majority_fullFieldScalar
      deals.plain party s2 s3
  core.mem.drop w
  let s4 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 107#u8, 101#u8, 112#u8, 116#u8 ]))
  let s5 := alloc.vec.Vec.deref to_w
  let i1 ← packed.sums.Layout.dealings deals.kept
  let w1 ←
    packed.deal.streams field.Fp.Insts.Moulin_majority_fullFieldScalar link1
      (Rust.toStr "point") s4 s5 i1
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) w1
  let s6 := alloc.vec.Vec.deref v1
  let s7 ← lift (Array.to_slice (Array.make 1#usize [ field.Fp.ZERO ]))
  let kept ←
    packed.sums.Layout.tell field.Fp.Insts.Moulin_majority_fullFieldScalar
      deals.kept party s6 s7
  core.mem.drop w1
  let s8 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 107#u8, 101#u8, 112#u8, 116#u8 ]))
  let s9 := alloc.vec.Vec.deref to_w
  let i2 ← packed.sums.Layout.dealings deals.kept_q
  let w2 ←
    packed.deal.streams field.Fq.Insts.Moulin_majority_fullFieldScalar link1
      (Rust.toStr "point") s8 s9 i2
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) w2
  let s10 := alloc.vec.Vec.deref v2
  let s11 ← lift (Array.to_slice (Std.Array.empty field.Fq))
  let kept_q ←
    packed.sums.Layout.tell field.Fq.Insts.Moulin_majority_fullFieldScalar
      deals.kept_q party s10 s11
  core.mem.drop w2
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) plain.at
  let s12 := alloc.vec.Vec.deref v3
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) kept.at
  let s13 := alloc.vec.Vec.deref v4
  let ties ← packed.deal.PackedDeals.ties deals s12 s13
  let s14 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 108#u8, 97#u8, 105#u8, 110#u8 ]))
  let s15 := alloc.vec.Vec.deref to_s
  let i3 ← packed.sums.Layout.dealings deals.covers
  let z ←
    packed.deal.streams field.Fp.Insts.Moulin_majority_fullFieldScalar link1
      (Rust.toStr "deal") s14 s15 i3
  let s16 := alloc.vec.Vec.deref deals.parties
  let v5 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) z
  let s17 := alloc.vec.Vec.deref v5
  let v6 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) ties
  let s18 := alloc.vec.Vec.deref v6
  let s19 := alloc.vec.Vec.deref slots
  let covered ←
    packed.cover.cover field.Fp.Insts.Moulin_majority_fullFieldScalar s16 party
      s17 s18 s19
  core.mem.drop z
  let form ← packed.deal.PackedDeals.entries_form deals party
  let s20 := alloc.vec.Vec.deref form
  let i4 ← wire.len s20
  let out := alloc.vec.Vec.with_capacity Std.U8 i4
  let v7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 0#usize
  let s21 := alloc.vec.Vec.deref plain.entries
  let out1 ←
    wire.Vector.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar v7
      out s21
  let v8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 1#usize
  let s22 := alloc.vec.Vec.deref kept.entries
  let out2 ←
    wire.Vector.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar v8
      out1 s22
  let v9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 2#usize
  let s23 := alloc.vec.Vec.deref kept_q.entries
  let out3 ←
    wire.Vector.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar v9
      out2 s23
  let v10 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
      form 3#usize
  let s24 := alloc.vec.Vec.deref covered.told
  let out4 ←
    wire.Vector.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar v10
      out3 s24
  ok
    ({
       plain := plain.own,
       kept := kept.own,
       kept_q := kept_q.own,
       covers := covered.own
     }, out4, ties)

/-- [moulin_majority_full::packed::deal::deal_packed]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.deal_packed
  (link1 : link.Link) (deals : packed.deal.PackedDeals) :
  Result (packed.deal.Made × (alloc.vec.Vec Std.U8))
  := do
  let (made, entry, _) ← packed.deal.dealing link1 deals
  ok (made, entry)

/-- [moulin_majority_full::packed::deal::packed_dealing]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.packed_dealing
  {T0 : Type} (prepRunningInst : prep.Running T0) (role : T0)
  (deals : packed.deal.PackedDeals) :
  Result ((Option packed.deal.Made) × (alloc.vec.Vec Std.U8))
  := do
  let o ← prepRunningInst.link role
  match o with
  | none => ok (none, alloc.vec.Vec.new Std.U8)
  | some link1 =>
    let (made, entry) ← packed.deal.deal_packed link1 deals
    ok (some made, entry)

/-- [moulin_majority_full::packed::deal::pack_field]: loop body 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.pack_field_loop.body
  (deals : alloc.sync.Arc packed.deal.PackedDeals)
  (parties : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sent : alloc.vec.Vec (alloc.vec.Vec wire.Vector))
  («private» : alloc.vec.Vec (alloc.vec.Vec wire.Vector)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec wire.Vector)) × (alloc.vec.Vec (alloc.vec.Vec wire.Vector)))
    ((alloc.vec.Vec (alloc.vec.Vec wire.Vector)) × (alloc.vec.Vec
    (alloc.vec.Vec wire.Vector))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sent, «private»))
  | some i =>
    let pd ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global deals
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        parties i
    let v ← packed.deal.PackedDeals.entries_form pd i1
    let sent1 ← alloc.vec.Vec.push sent v
    let pd1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global deals
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        parties i
    let v1 ← packed.deal.PackedDeals.sums_form pd1 i2
    let private1 ← alloc.vec.Vec.push «private» v1
    ok (cont (iter1, sent1, private1))

/-- [moulin_majority_full::packed::deal::pack_field]: loop 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.pack_field_loop
  (iter : core.ops.range.Range Std.Usize)
  (deals : alloc.sync.Arc packed.deal.PackedDeals)
  (parties : alloc.vec.Vec Std.U8)
  (sent : alloc.vec.Vec (alloc.vec.Vec wire.Vector))
  («private» : alloc.vec.Vec (alloc.vec.Vec wire.Vector)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec wire.Vector)) × (alloc.vec.Vec
    (alloc.vec.Vec wire.Vector)))
  := do
  loop
    (fun (iter1, sent1, private1) => packed.deal.pack_field_loop.body deals
      parties iter1 sent1 private1)
    (iter, sent, «private»)

/-- [moulin_majority_full::packed::deal::pack_field]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.pack_field
  (quorum1 : quorum.Quorum) (deals : alloc.sync.Arc packed.deal.PackedDeals) :
  Result wire.Field
  := do
  let parties ← quorum.Quorum.points quorum1 quorum.Side.Old
  let i := alloc.vec.Vec.len parties
  let sent := alloc.vec.Vec.with_capacity (alloc.vec.Vec wire.Vector) i
  let i1 := alloc.vec.Vec.len parties
  let «private» := alloc.vec.Vec.with_capacity (alloc.vec.Vec wire.Vector) i1
  let i2 := alloc.vec.Vec.len parties
  let (sent1, private1) ←
    packed.deal.pack_field_loop { start := 0#usize, «end» := i2 } deals parties
      sent «private»
  let pd ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global deals
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone deals
  let p ← packed.routes.Packing.Insts.CoreDefaultDefault.default
  wire.Field.pack
    { p with sent := sent1, «private» := private1, k := pd.k, deals := (some a)
    }

/-- [moulin_majority_full::packed::deal::exchange_packed_deal]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.exchange_packed_deal
  {T0 : Type} (prepRunningInst : prep.Running T0) (role : T0)
  (attempts : Std.Usize) (more : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (packed.deal.PackedPoints ×
    link.received.Received) End) × T0)
  := do
  let o ← prepRunningInst.shared_deals role
  let deals ←
    match o with
    | none =>
      do
      let a ← prepRunningInst.quorum role
      let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
      let pd ← packed.deal.of q attempts
      alloc.sync.Arc.new pd
    | some deals1 => ok deals1
  let i := alloc.vec.Vec.len more
  let i1 ← i + 1#usize
  let fields := alloc.vec.Vec.with_capacity wire.Field i1
  let a ← prepRunningInst.quorum role
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let f ← packed.deal.pack_field q deals
  let fields1 ← alloc.vec.Vec.push fields f
  let s := alloc.vec.Vec.deref more
  let fields2 ←
    alloc.vec.Vec.extend_from_slice wire.Field.Insts.CoreCloneClone fields1 s
  let pd ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global deals
  let (made, entry) ← packed.deal.packed_dealing prepRunningInst role pd
  let i2 := alloc.vec.Vec.len data
  let i3 ← i2 + 1#usize
  let all := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i3
  let all1 ← alloc.vec.Vec.push all entry
  let all2 ← prep.append all1 data
  let (r, role1) ← prepRunningInst.carry role fields2 all2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let pd1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global deals
    let points ← packed.deal.packed_taking prepRunningInst role1 pd1 made val
    ok (core.result.Result.Ok (points, val), role1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (packed.deal.PackedPoints × link.received.Received)
        (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::Decoded}::room]: loop body 1:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.Decoded.room_loop0_loop0.body
  (form : alloc.vec.Vec wire.Vector) (iter : core.ops.range.Range Std.Usize)
  (counts : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done counts)
  | some v =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
        form v
    let i ← Array.index_usize counts v
    let i1 ← i + v1.count
    let a ← Array.update counts v i1
    ok (cont (iter1, a))

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::Decoded}::room]: loop 1:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.Decoded.room_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (counts : Array Std.Usize 4#usize)
  (form : alloc.vec.Vec wire.Vector) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, counts1) => packed.deal.Decoded.room_loop0_loop0.body form
      iter1 counts1)
    (iter, counts)

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::Decoded}::room]: loop body 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.Decoded.room_loop0.body
  (v : alloc.vec.Vec Std.U8) (l : packed.sums.Layout) (l1 : packed.sums.Layout)
  (l2 : packed.sums.Layout) (l3 : packed.sums.Layout) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (counts : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done counts)
  | some i7 =>
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i7
    let form ←
      packed.deal.PackedDeals.entries_form
        {
          parties := v,
          plain := l,
          kept := l1,
          kept_q := l2,
          covers := l3,
          k := i,
          width := i1,
          mixing := i2,
          tied := i3,
          cx := i4,
          signs := i5,
          attempts := i6
        } i8
    let i9 := alloc.vec.Vec.len form
    let counts1 ←
      packed.deal.Decoded.room_loop0_loop0 { start := 0#usize, «end» := i9 }
        counts form
    ok (cont (iter1, counts1))

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::Decoded}::room]: loop 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.Decoded.room_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (l : packed.sums.Layout) (l1 : packed.sums.Layout) (l2 : packed.sums.Layout)
  (l3 : packed.sums.Layout) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (counts : Array Std.Usize 4#usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, counts1) => packed.deal.Decoded.room_loop0.body v l l1 l2 l3 i
      i1 i2 i3 i4 i5 i6 iter1 counts1)
    (iter, counts)

/-- [moulin_majority_full::packed::deal::{moulin_majority_full::packed::deal::Decoded}::room]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.Decoded.room
  (deals : packed.deal.PackedDeals) : Result packed.deal.Decoded := do
  let counts := Array.repeat 4#usize 0#usize
  let i := alloc.vec.Vec.len deals.parties
  let counts1 ←
    packed.deal.Decoded.room_loop0 { start := 0#usize, «end» := i }
      deals.parties deals.plain deals.kept deals.kept_q deals.covers 
      deals.k deals.width deals.mixing deals.tied deals.cx deals.signs
      deals.attempts counts
  let plain ← Array.index_usize counts1 0#usize
  let kept ← Array.index_usize counts1 1#usize
  let kept_q ← Array.index_usize counts1 2#usize
  let told ← Array.index_usize counts1 3#usize
  let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO plain
  let v1 ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO kept
  let v2 ←
    alloc.vec.from_elem field.Fq.Insts.CoreCloneClone field.Fq.ZERO kept_q
  let v3 ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO told
  ok { plain := v, kept := v1, kept_q := v2, told := v3 }

/-- [moulin_majority_full::packed::deal::decode_entry]: loop body 1:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.decode_entry_loop0_loop0.body
  (form : alloc.vec.Vec wire.Vector) (iter : core.ops.range.Range Std.Usize)
  (starts : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done starts)
  | some v =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
        form v
    let i ← Array.index_usize starts v
    let i1 ← i + v1.count
    let a ← Array.update starts v i1
    ok (cont (iter1, a))

/-- [moulin_majority_full::packed::deal::decode_entry]: loop 1:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.decode_entry_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (starts : Array Std.Usize 4#usize)
  (form : alloc.vec.Vec wire.Vector) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, starts1) => packed.deal.decode_entry_loop0_loop0.body form
      iter1 starts1)
    (iter, starts)

/-- [moulin_majority_full::packed::deal::decode_entry]: loop body 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.decode_entry_loop0.body
  (deals : packed.deal.PackedDeals) (iter : core.ops.range.Range Std.Usize)
  (starts : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (packed.deal.PackedDeals × (Array Std.Usize 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (deals, starts))
  | some before =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        deals.parties before
    let form ← packed.deal.PackedDeals.entries_form deals i
    let i1 := alloc.vec.Vec.len form
    let starts1 ←
      packed.deal.decode_entry_loop0_loop0 { start := 0#usize, «end» := i1 }
        starts form
    ok (cont (iter1, starts1))

/-- [moulin_majority_full::packed::deal::decode_entry]: loop 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.decode_entry_loop0
  (iter : core.ops.range.Range Std.Usize) (deals : packed.deal.PackedDeals)
  (starts : Array Std.Usize 4#usize) :
  Result (packed.deal.PackedDeals × (Array Std.Usize 4#usize))
  := do
  loop
    (fun (iter1, starts1) => packed.deal.decode_entry_loop0.body deals iter1
      starts1)
    (iter, starts)

/-- [moulin_majority_full::packed::deal::decode_entry]: loop body 2:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.decode_entry_loop1.body
  (bytes : Slice Std.U8) (starts : Array Std.Usize 4#usize)
  (form : alloc.vec.Vec wire.Vector) (iter : core.ops.range.Range Std.Usize)
  (dealt1 : packed.deal.Decoded) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.deal.Decoded ×
    Std.Usize) packed.deal.Decoded)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dealt1)
  | some v =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
        form v
    let i ← wire.Vector.len v1
    let i1 ← «at» + i
    let piece ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := «at», «end» := i1 }
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
        form v
    let start ← Array.index_usize starts v
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
        form v
    let i2 ← wire.Vector.len v3
    let at1 ← «at» + i2
    if v = 2#usize
    then
      let i3 ← start + v2.count
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          field.Fq) dealt1.kept_q { start, «end» := i3 }
      let v4 ←
        wire.read_values field.Fq.Insts.Moulin_majority_fullFieldScalar piece
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          field.Fq) v4 { «end» := v2.count }
      let s2 ←
        core.slice.Slice.copy_from_slice field.Fq.Insts.CoreMarkerCopy s s1
      let v5 := index_mut_back s2
      ok (cont (iter1, { dealt1 with kept_q := v5 }, at1))
    else
      if v = 0#usize
      then
        let i3 ← start + v2.count
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            field.Fp) dealt1.plain { start, «end» := i3 }
        let v4 ←
          wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar piece
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            field.Fp) v4 { «end» := v2.count }
        let s2 ←
          core.slice.Slice.copy_from_slice field.Fp.Insts.CoreMarkerCopy s s1
        let v5 := index_mut_back s2
        ok (cont (iter1, { dealt1 with plain := v5 }, at1))
      else
        if v = 1#usize
        then
          let i3 ← start + v2.count
          let (s, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
              field.Fp) dealt1.kept { start, «end» := i3 }
          let v4 ←
            wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar
              piece
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              field.Fp) v4 { «end» := v2.count }
          let s2 ←
            core.slice.Slice.copy_from_slice field.Fp.Insts.CoreMarkerCopy s s1
          let v5 := index_mut_back s2
          ok (cont (iter1, { dealt1 with kept := v5 }, at1))
        else
          let i3 ← start + v2.count
          let (s, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
              field.Fp) dealt1.told { start, «end» := i3 }
          let v4 ←
            wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar
              piece
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              field.Fp) v4 { «end» := v2.count }
          let s2 ←
            core.slice.Slice.copy_from_slice field.Fp.Insts.CoreMarkerCopy s s1
          let v5 := index_mut_back s2
          ok (cont (iter1, { dealt1 with told := v5 }, at1))

/-- [moulin_majority_full::packed::deal::decode_entry]: loop 2:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.decode_entry_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (dealt1 : packed.deal.Decoded) (starts : Array Std.Usize 4#usize)
  (form : alloc.vec.Vec wire.Vector) («at» : Std.Usize) :
  Result packed.deal.Decoded
  := do
  loop
    (fun (iter1, dealt2, at1) => packed.deal.decode_entry_loop1.body bytes
      starts form iter1 dealt2 at1)
    (iter, dealt1, «at»)

/-- [moulin_majority_full::packed::deal::decode_entry]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.decode_entry
  (deals : packed.deal.PackedDeals) (i : Std.Usize) (bytes : Slice Std.U8)
  (dealt1 : packed.deal.Decoded) :
  Result packed.deal.Decoded
  := do
  let starts := Array.repeat 4#usize 0#usize
  let (deals1, starts1) ←
    packed.deal.decode_entry_loop0 { start := 0#usize, «end» := i } deals
      starts
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      deals1.parties i
  let form ← packed.deal.PackedDeals.entries_form deals1 i1
  let i2 := alloc.vec.Vec.len form
  packed.deal.decode_entry_loop1 { start := 0#usize, «end» := i2 } bytes dealt1
    starts1 form 0#usize

/-- [moulin_majority_full::packed::deal::sums_part]: loop body 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.deal.sums_part_loop.body
  (v : alloc.vec.Vec Std.U8) (l : packed.sums.Layout) (l1 : packed.sums.Layout)
  (l2 : packed.sums.Layout) (l3 : packed.sums.Layout) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (dealt1 : packed.deal.Decoded)
  (part : Std.Usize) (parts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (packed.deal.Decoded × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dealt1, «private»))
  | some j =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
    let i7 ← j % parts
    if i7 != part
    then
      let private1 ← alloc.vec.Vec.push «private» (alloc.vec.Vec.new Std.U8)
      ok (cont (iter1, private1))
    else
      let form ←
        packed.deal.PackedDeals.sums_form
          {
            parties := v,
            plain := l,
            kept := l1,
            kept_q := l2,
            covers := l3,
            k := i,
            width := i1,
            mixing := i2,
            tied := i3,
            cx := i4,
            signs := i5,
            attempts := i6
          } party
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
          form 0#usize
      let s := alloc.vec.Vec.deref dealt1.plain
      let v2 ←
        packed.sums.Layout.sums field.Fp.Insts.Moulin_majority_fullFieldScalar
          l party s
      let s1 := alloc.vec.Vec.deref v2
      let out ←
        wire.Vector.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar
          v1 (alloc.vec.Vec.new Std.U8) s1
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
          form 1#usize
      let s2 := alloc.vec.Vec.deref dealt1.kept
      let v4 ←
        packed.sums.Layout.sums field.Fp.Insts.Moulin_majority_fullFieldScalar
          l1 party s2
      let s3 := alloc.vec.Vec.deref v4
      let out1 ←
        wire.Vector.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar
          v3 out s3
      let v5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Vector)
          form 2#usize
      let s4 := alloc.vec.Vec.deref dealt1.kept_q
      let v6 ←
        packed.sums.Layout.sums field.Fq.Insts.Moulin_majority_fullFieldScalar
          l2 party s4
      let s5 := alloc.vec.Vec.deref v6
      let out2 ←
        wire.Vector.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar
          v5 out1 s5
      let private1 ← alloc.vec.Vec.push «private» out2
      ok (cont (iter1, private1))

/-- [moulin_majority_full::packed::deal::sums_part]: loop 0:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.deal.sums_part_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (l : packed.sums.Layout) (l1 : packed.sums.Layout) (l2 : packed.sums.Layout)
  (l3 : packed.sums.Layout) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (dealt1 : packed.deal.Decoded) (part : Std.Usize) (parts : Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (packed.deal.Decoded × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, private1) => packed.deal.sums_part_loop.body v l l1 l2 l3 i i1
      i2 i3 i4 i5 i6 dealt1 part parts iter1 private1)
    (iter, «private»)

/-- [moulin_majority_full::packed::deal::sums_part]:
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
def _root_.moulin_majority_full.packed.deal.sums_part
  (deals : packed.deal.PackedDeals) (dealt1 : packed.deal.Decoded)
  (part : Std.Usize) (parts : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec field.Fp))
  := do
  let m := alloc.vec.Vec.len deals.parties
  let «private» := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) m
  let (dealt2, private1) ←
    packed.deal.sums_part_loop { start := 0#usize, «end» := m } deals.parties
      deals.plain deals.kept deals.kept_q deals.covers deals.k deals.width
      deals.mixing deals.tied deals.cx deals.signs deals.attempts dealt1 part
      parts «private»
  let s := alloc.vec.Vec.deref deals.parties
  let i ← packed.sums.Layout.impl.count deals.covers
  let s1 := alloc.vec.Vec.deref dealt2.told
  let v ←
    packed.sums.cover_sums_part field.Fp.Insts.Moulin_majority_fullFieldScalar
      s deals.width i deals.k s1 part parts
  ok (private1, v)

end moulin_majority_full
