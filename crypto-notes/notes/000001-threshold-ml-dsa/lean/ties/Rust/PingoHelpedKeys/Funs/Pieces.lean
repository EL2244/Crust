-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedKeys.Types
import Rust.PingoHelpedKeys.Funs.Rows
import Rust.PingoHelpedKeys.Funs.ZeroizeSrcLib
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : pingo.Keys]

/-- [glaze_helped::pieces::law]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.law (row : rows.Row) : Result (Option gauss.Shape) := do
  if row.stock
  then ok none
  else
    let i ← Array.index_usize row.piece 0#usize
    let i1 ← Array.index_usize row.piece 1#usize
    let i2 ← pingo.params.L
    let i3 ← pingo.params.K
    let s ← gauss.Shape.new (i, 1#u64) (i1, 1#u64) i2 i3
    ok (some s)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::new]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.Laws.new_loop.body
  (row : rows.Row) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec gauss.Shape) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    gauss.Shape)) (alloc.vec.Vec gauss.Shape))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let e ← Array.index_usize row.estimates s
    if e.size > 0#usize
    then
      let i ← Array.index_usize e.noise 0#usize
      let i1 ← Array.index_usize e.noise 1#usize
      let i2 ← pingo.params.L
      let i3 ← pingo.params.K
      let s1 ← gauss.Shape.new (i, 1#u64) (i1, 1#u64) i2 i3
      let v1 ← alloc.vec.Vec.push v s1
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::new]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.Laws.new_loop
  (iter : core.ops.range.Range Std.Usize) (row : rows.Row)
  (v : alloc.vec.Vec gauss.Shape) :
  Result (alloc.vec.Vec gauss.Shape)
  := do
  loop
    (fun (iter1, v1) => pieces.Laws.new_loop.body row iter1 v1)
    (iter, v)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::new]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.Laws.new (row : rows.Row) : Result pieces.Laws := do
  let o ← pieces.law row
  let v ←
    pieces.Laws.new_loop { start := 0#usize, «end» := 3#usize } row
      (alloc.vec.Vec.new gauss.Shape)
  ok { piece := o, noises := v }

/-- [glaze_helped::pieces::root]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.root_loop.body
  (group : Std.U64) (groups : Slice Std.U64) (seeds : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some m =>
    let i ← Slice.index_usize groups m
    let i1 ← lift (i &&& group)
    if i1 = group
    then
      let i2 ← 32#usize * m
      let i3 ← 32#usize * m
      let i4 ← i3 + 32#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seeds
          { start := i2, «end» := i4 }
      let x1 ← mldsa.keccak.Xof.absorb x s
      ok (cont (iter1, x1))
    else ok (cont (iter1, x))

/-- [glaze_helped::pieces::root]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.root_loop
  (iter : core.ops.range.Range Std.Usize) (group : Std.U64)
  (groups : Slice Std.U64) (seeds : Slice Std.U8) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => pieces.root_loop.body group groups seeds iter1 x1)
    (iter, x)

/-- [glaze_helped::pieces::root]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.root
  (sid : Array Std.U8 64#usize) (group : Std.U64) (groups : Slice Std.U64)
  (seeds : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let x ← pingo.ramp.root sid group
  let i := Slice.len groups
  let x1 ←
    pieces.root_loop { start := 0#usize, «end» := i } group groups seeds x
  let a ← mldsa.keccak.Xof.digest64 x1
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [glaze_helped::pieces::stream]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.stream
  (label : Slice Std.U8) (h : pieces.Held) (set : Std.U64) (group : Std.U64) :
  Result mldsa.keccak.Stream
  := do
  let root ← pieces.root h.sid group h.groups h.seeds
  let x ← mldsa.keccak.Xof.labelled label
  let s ← lift (Array.to_slice h.salt)
  let x1 ← mldsa.keccak.Xof.with x s
  let a ← lift (core.num.U64.to_le_bytes set)
  let s1 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) root
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let x3 ← mldsa.keccak.Xof.with x2 s2
  mldsa.keccak.Xof.finish x3

/-- [glaze_helped::pieces::gaussian]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.gaussian_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))))
    (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    136#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, blocks))
  | some b =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        blocks
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 136#usize)) v b
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let a1 := to_slice_mut_back s1
    let v1 := index_mut_back a1
    let blocks1 := deref_mut_back v1
    ok (cont (iter1, stream1, blocks1))

/-- [glaze_helped::pieces::gaussian]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.gaussian_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    136#usize))))
  := do
  loop
    (fun (iter1, stream1, blocks1) => pieces.gaussian_loop.body iter1 stream1
      blocks1)
    (iter, stream, blocks)

/-- [glaze_helped::pieces::gaussian]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.gaussian
  (s : gauss.Shape) (stream : mldsa.keccak.Stream)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × mldsa.keccak.Stream × (Slice (Array Std.I32 256#usize)))
  := do
  let a := Array.repeat 136#usize 0#u8
  let i ← gauss.Shape.blocks s
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      i
  let blocks ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 136#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) blocks
  let i1 := alloc.vec.Vec.len v1
  let (stream1, blocks1) ←
    pieces.gaussian_loop { start := 0#usize, «end» := i1 } stream blocks
  let i2 ← pingo.params.L
  let ((one, two), split_at_mut_back) ← core.slice.Slice.split_at_mut out i2
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 136#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) blocks1
  let s1 := alloc.vec.Vec.deref v2
  let (b, one1, two1) ← gauss.Shape.sample s s1 one two
  let b1 ← ct.open core.core.marker.CopyBool b
  let out1 := split_at_mut_back (one1, two1)
  ok (b1, stream1, out1)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::noise]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.Laws.noise
  (self : pieces.Laws) (h : pieces.Held) (s : Std.Usize) (group : Std.U64)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 15#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 110#u8, 111#u8, 105#u8, 115#u8, 101#u8
        ]))
  let «from» ← pieces.stream s1 h group group
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
      self.noises s
  let (b, _, out1) ← pieces.gaussian s2 «from» out
  ok (b, out1)

/-- [glaze_helped::pieces::add]: loop body 1:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.add_loop0_loop0.body
  («by» : Std.I64) (x : Slice (Array Std.I32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let a ← Slice.index_usize «to» j
    let i1 ← Array.index_usize a i
    let a1 ← Slice.index_usize x j
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← lift (core.num.I64.wrapping_mul «by» i3)
    let i5 ← lift (core.num.I64.wrapping_add i1 i4)
    let (a2, index_mut_back) ← Slice.index_mut_usize «to» j
    let a3 ← Array.update a2 i i5
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_helped::pieces::add]: loop 1:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) («by» : Std.I64)
  (x : Slice (Array Std.I32 256#usize)) (j : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, to1) => pieces.add_loop0_loop0.body «by» x j iter1 to1)
    (iter, «to»)

/-- [glaze_helped::pieces::add]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.add_loop0.body
  («by» : Std.I64) (x : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some j =>
    let to1 ←
      pieces.add_loop0_loop0 { start := 0#usize, «end» := 256#usize } «to» «by»
        x j
    ok (cont (iter1, to1))

/-- [glaze_helped::pieces::add]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.add_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.I64 256#usize)) («by» : Std.I64)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, to1) => pieces.add_loop0.body «by» x iter1 to1)
    (iter, «to»)

/-- [glaze_helped::pieces::add]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.add
  («to» : Slice (Array Std.I64 256#usize)) («by» : Std.I64)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i ← pingo.params.L
  let i1 ← pingo.params.K
  let i2 ← i + i1
  pieces.add_loop0 { start := 0#usize, «end» := i2 } «to» «by» x

/-- [glaze_helped::pieces::add_noise]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.add_noise_loop.body
  (group : Std.U64) (sets : Slice Std.U64)
  (x : Slice (Array Std.I32 256#usize)) (beta : Array Std.I64 7#usize)
  (iter : core.ops.range.Range Std.Usize) (out : pieces.Drawn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pieces.Drawn)
    pieces.Drawn)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize sets a
    let i1 ← lift (group &&& i)
    let i2 ← core.num.U64.count_ones i1
    let k ← lift (UScalar.cast .Usize i2)
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
        (alloc.vec.Vec (Array Std.I64 256#usize))))) out.shares a
    let ((v, v1), deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) z
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let i3 ← k - 1#usize
    let i4 ← Array.index_usize beta i3
    let s1 ← pieces.add s i4 x
    let v2 := deref_mut_back1 s1
    let z1 := deref_mut_back (v, v2)
    let v3 := index_mut_back z1
    ok (cont (iter1, { out with shares := v3 }))

/-- [glaze_helped::pieces::add_noise]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.add_noise_loop
  (iter : core.ops.range.Range Std.Usize) (group : Std.U64)
  (sets : Slice Std.U64) (x : Slice (Array Std.I32 256#usize))
  (out : pieces.Drawn) (beta : Array Std.I64 7#usize) :
  Result pieces.Drawn
  := do
  loop
    (fun (iter1, out1) => pieces.add_noise_loop.body group sets x beta iter1
      out1)
    (iter, out)

/-- [glaze_helped::pieces::add_noise]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.add_noise
  (row : rows.Row) (s : Std.Usize) (group : Std.U64) (sets : Slice Std.U64)
  (x : Slice (Array Std.I32 256#usize)) (out : pieces.Drawn) :
  Result pieces.Drawn
  := do
  let e ← Array.index_usize row.estimates s
  let i := Slice.len sets
  pieces.add_noise_loop { start := 0#usize, «end» := i } group sets x out
    e.beta

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::add_noises]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.Laws.add_noises_loop.body
  (self : pieces.Laws) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (s : Slice Std.U64) (s1 : Slice Std.U8) (party : Std.Usize) (s2 : Std.Usize)
  (sets : Slice Std.U64) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64)
  (i8 : Std.Usize) (k : rows.Kind) (b : Bool) (a2 : Array Std.U64 2#usize)
  (a3 : Array rows.Estimate 3#usize) (i9 : Std.U32) (b1 : Bool)
  (groups : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : pieces.Drawn)
  (x : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pieces.Drawn ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))))
    pieces.Drawn)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let group ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        groups m
    let i10 ← group >>> party
    let i11 ← lift (i10 &&& 1#u64)
    if i11 = 1#u64
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))) x
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let (good, s4) ←
        pieces.Laws.noise self
          { sid := a, salt := a1, groups := s, seeds := s1 } s2 group s3
      let v1 := deref_mut_back1 s4
      let x1 := deref_mut_back v1
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))) x1
      let s5 := alloc.vec.Vec.deref v2
      let out1 ←
        pieces.add_noise
          {
            base :=
              {
                t := i,
                n := i1,
                f := i2,
                active := i3,
                dev1 := i4,
                dev2 := i5,
                b := i6,
                level := i7,
                chain := i8
              },
            kind := k,
            stock := b,
            piece := a2,
            estimates := a3,
            cell := i9,
            dealt := b1
          } s2 group sets s5 { out with good := (out.good && good) }
      ok (cont (iter1, out1, x1))
    else ok (cont (iter1, out, x))

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::add_noises]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.Laws.add_noises_loop
  (iter : core.ops.range.Range Std.Usize) (self : pieces.Laws)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (s : Slice Std.U64)
  (s1 : Slice Std.U8) (party : Std.Usize) (s2 : Std.Usize)
  (sets : Slice Std.U64) (out : pieces.Drawn) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (k : rows.Kind) (b : Bool)
  (a2 : Array Std.U64 2#usize) (a3 : Array rows.Estimate 3#usize)
  (i9 : Std.U32) (b1 : Bool) (groups : alloc.vec.Vec Std.U64)
  (x : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result pieces.Drawn
  := do
  loop
    (fun (iter1, out1, x1) => pieces.Laws.add_noises_loop.body self a a1 s s1
      party s2 sets i i1 i2 i3 i4 i5 i6 i7 i8 k b a2 a3 i9 b1 groups iter1 out1
      x1)
    (iter, out, x)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::add_noises]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.Laws.add_noises
  (self : pieces.Laws) (plan : rows.Plan) (h : pieces.Held) (party : Std.Usize)
  (s : Std.Usize) (sets : Slice Std.U64) (out : pieces.Drawn) :
  Result ((core.result.Result Unit pingo.Abort) × pieces.Drawn)
  := do
  let row ← rows.Plan.impl.row plan
  let e ← Array.index_usize row.estimates s
  let r ← pingo.ramp.try_subsets row.base.n e.size
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := Array.repeat 256#usize 0#i32
    let i ← pingo.params.L
    let i1 ← pingo.params.K
    let i2 ← i + i1
    let v ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
        a i2
    let x ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes))) v
    let i3 := alloc.vec.Vec.len val
    let out1 ←
      pieces.Laws.add_noises_loop { start := 0#usize, «end» := i3 } self 
        h.sid h.salt h.groups h.seeds party s sets out row.base.t row.base.n
        row.base.f row.base.active row.base.dev1 row.base.dev2 row.base.b
        row.base.level row.base.chain row.kind row.stock row.piece
        row.estimates row.cell row.dealt val x
    ok (core.result.Result.Ok (), out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r1, out)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::all_noises]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.Laws.all_noises_loop.body
  (o : Option gauss.Shape) (v : alloc.vec.Vec gauss.Shape) (plan : rows.Plan)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (s : Slice Std.U64)
  (s1 : Slice Std.U8) (party : Std.Usize) (sets : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : pieces.Drawn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pieces.Drawn)
    ((core.result.Result Unit pingo.Abort) × pieces.Drawn))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (core.result.Result.Ok (), out))
  | some s2 =>
    let (r, out1) ←
      pieces.Laws.add_noises { piece := o, noises := v } plan
        { sid := a, salt := a1, groups := s, seeds := s1 } party s2 sets out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, out1))

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::all_noises]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.Laws.all_noises_loop
  (iter : core.ops.range.Range Std.Usize) (o : Option gauss.Shape)
  (v : alloc.vec.Vec gauss.Shape) (plan : rows.Plan)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (s : Slice Std.U64)
  (s1 : Slice Std.U8) (party : Std.Usize) (sets : Slice Std.U64)
  (out : pieces.Drawn) :
  Result ((core.result.Result Unit pingo.Abort) × pieces.Drawn)
  := do
  loop
    (fun (iter1, out1) => pieces.Laws.all_noises_loop.body o v plan a a1 s s1
      party sets iter1 out1)
    (iter, out)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::all_noises]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.Laws.all_noises
  (self : pieces.Laws) (plan : rows.Plan) (h : pieces.Held) (party : Std.Usize)
  (sets : Slice Std.U64) (out : pieces.Drawn) :
  Result ((core.result.Result Unit pingo.Abort) × pieces.Drawn)
  := do
  let i := alloc.vec.Vec.len self.noises
  pieces.Laws.all_noises_loop { start := 0#usize, «end» := i } self.piece
    self.noises plan h.sid h.salt h.groups h.seeds party sets out

/-- [glaze_helped::pieces::stock]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.stock_loop.body
  (stream : mldsa.keccak.Stream) (out : Slice (Array Std.I32 256#usize))
  (c : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Slice (Array Std.I32 256#usize))
    × Std.Usize) (mldsa.keccak.Stream × (Slice (Array Std.I32 256#usize))))
  := do
  let i ← pingo.ramp.SIZE
  if c < i
  then
    let (i1, stream1) ← mldsa.keccak.Stream.byte stream
    let byte ← lift (UScalar.hcast .I32 i1)
    let low ← lift (byte &&& 15#i32)
    let high ← byte >>> 4#i32
    let b ← ct.open core.core.marker.CopyBool (low < 9#i32)
    let (out1, c1) ←
      if b
      then
        do
        let i2 ← 4#i32 - low
        let i3 ← c / 256#usize
        let i4 ← c % 256#usize
        let (a, index_mut_back) ← Slice.index_mut_usize out i3
        let a1 ← Array.update a i4 i2
        let c2 ← c + 1#usize
        let s := index_mut_back a1
        ok (s, c2)
      else ok (out, c)
    let b1 ← ct.open core.core.marker.CopyBool (high < 9#i32)
    if b1
    then
      let i2 ← pingo.ramp.SIZE
      if c1 < i2
      then
        let i3 ← 4#i32 - high
        let i4 ← c1 / 256#usize
        let i5 ← c1 % 256#usize
        let (a, index_mut_back) ← Slice.index_mut_usize out1 i4
        let a1 ← Array.update a i5 i3
        let c2 ← c1 + 1#usize
        let s := index_mut_back a1
        ok (cont (stream1, s, c2))
      else ok (cont (stream1, out1, c1))
    else ok (cont (stream1, out1, c1))
  else ok (done (stream, out))

/-- [glaze_helped::pieces::stock]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.stock_loop
  (stream : mldsa.keccak.Stream) (out : Slice (Array Std.I32 256#usize))
  (c : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice (Array Std.I32 256#usize)))
  := do
  loop
    (fun (stream1, out1, c1) => pieces.stock_loop.body stream1 out1 c1)
    (stream, out, c)

/-- [glaze_helped::pieces::stock]:
    Source: 'glaze/helped/src/pieces.rs' -/
@[reducible]
def _root_.glaze_helped.pieces.stock
  (stream : mldsa.keccak.Stream) (out : Slice (Array Std.I32 256#usize)) :
  Result (mldsa.keccak.Stream × (Slice (Array Std.I32 256#usize)))
  := do
  pieces.stock_loop stream out 0#usize

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::piece]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.Laws.impl.piece
  (self : pieces.Laws) (plan : rows.Plan) (h : pieces.Held) (holders : Std.U64)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 112#u8, 105#u8, 101#u8, 99#u8, 101#u8
        ]))
  let i ← rows.Plan.all plan
  let i1 ← lift (i ^^^ holders)
  let s1 ← pieces.stream s h i1 holders
  match self.piece with
  | none => let (_, out1) ← pieces.stock s1 out
            ok (true, out1)
  | some shape => let (b, _, out1) ← pieces.gaussian shape s1 out
                  ok (b, out1)

/-- [glaze_helped::pieces::weight]: loop body 1:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.weight_loop0_loop0.body
  (g : Std.Usize) (k : Std.Usize) (i : Std.Usize) (a : Array Std.I64 7#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a1 =>
    if a1 < k
    then
      let i1 ← i - 1#usize
      let i2 ← i1 - a1
      let i3 ← g - k
      if i2 <= i3
      then
        let i4 ← Array.index_usize a a1
        let i5 ← k - 1#usize
        let i6 ← pingo.params.choose i5 a1
        let i7 ← g - k
        let i8 ← i - 1#usize
        let i9 ← i8 - a1
        let i10 ← pingo.params.choose i7 i9
        let i11 ← i6 * i10
        let i12 ← lift (UScalar.hcast .I64 i11)
        let i13 ← i4 * i12
        let out1 ← out + i13
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [glaze_helped::pieces::weight]: loop 1:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.weight_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize) (k : Std.Usize)
  (out : Std.I64) (i : Std.Usize) (a : Array Std.I64 7#usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => pieces.weight_loop0_loop0.body g k i a iter1 out1)
    (iter, out)

/-- [glaze_helped::pieces::weight]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.weight_loop0.body
  (row : rows.Row) (g : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let e ← Array.index_usize row.estimates s
    let out1 ←
      pieces.weight_loop0_loop0 { start := 0#usize, «end» := e.size } g k out
        e.size e.beta
    ok (cont (iter1, out1))

/-- [glaze_helped::pieces::weight]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.weight_loop0
  (iter : core.ops.range.Range Std.Usize) (row : rows.Row) (g : Std.Usize)
  (k : Std.Usize) (out : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => pieces.weight_loop0.body row g k iter1 out1)
    (iter, out)

/-- [glaze_helped::pieces::weight]:
    Source: 'glaze/helped/src/pieces.rs' -/
@[reducible]
def _root_.glaze_helped.pieces.weight
  (row : rows.Row) (g : Std.Usize) (k : Std.Usize) : Result Std.I64 := do
  pieces.weight_loop0 { start := 0#usize, «end» := 3#usize } row g k 0#i64

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::add_pieces]: loop body 1:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.Laws.add_pieces_loop0_loop0.body
  (sets : Slice Std.U64) (row : rows.Row)
  (x : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (holders : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
  256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize))))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize)))))) (alloc.vec.Vec
    (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a =>
    let i ← Slice.index_usize sets a
    let i1 ← lift (holders &&& i)
    let i2 ← core.num.U64.count_ones i1
    let k ← lift (UScalar.cast .Usize i2)
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
        (alloc.vec.Vec (Array Std.I64 256#usize))))) v a
    let ((v1, v2), deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) z
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let i3 ← rows.Row.lcm row
    let i4 ← lift (UScalar.hcast .I64 k)
    let i5 ← i3 / i4
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        x
    let s1 := alloc.vec.Vec.deref v3
    let s2 ← pieces.add s i5 s1
    let v4 := deref_mut_back1 s2
    let z1 := deref_mut_back (v4, v2)
    let v5 := index_mut_back z1
    let (z2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
        (alloc.vec.Vec (Array Std.I64 256#usize))))) v5 a
    let ((v6, v7), deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) z2
    let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v7)
    let i6 ← core.num.U64.count_ones holders
    let i7 ← lift (UScalar.cast .Usize i6)
    let i8 ← pieces.weight row i7 k
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        x
    let s4 := alloc.vec.Vec.deref v8
    let s5 ← pieces.add s3 i8 s4
    let v9 := deref_mut_back3 s5
    let z3 := deref_mut_back2 (v6, v9)
    let v10 := index_mut_back1 z3
    ok (cont (iter1, v10))

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::add_pieces]: loop 1:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.Laws.add_pieces_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sets : Slice Std.U64)
  (v : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
  256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize))))) (row : rows.Row)
  (x : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (holders : Std.U64) :
  Result (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  loop
    (fun (iter1, v1) => pieces.Laws.add_pieces_loop0_loop0.body sets row x
      holders iter1 v1)
    (iter, v)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::add_pieces]: loop body 2:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.Laws.add_pieces_loop0_loop1.body
  (x : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64))) (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some c =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) z
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v c
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        x
    let i1 ← c / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v1 i1
    let i2 ← c % 256#usize
    let i3 ← Array.index_usize a i2
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← lift (core.num.I64.wrapping_add i i4)
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v2 c
    let v3 := index_mut_back i5
    let z1 := deref_mut_back v3
    ok (cont (iter1, z1))

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::add_pieces]: loop 2:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.Laws.add_pieces_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (x : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, z1) => pieces.Laws.add_pieces_loop0_loop1.body x iter1 z1)
    (iter, z)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::add_pieces]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.Laws.add_pieces_loop0.body
  (self : pieces.Laws) (plan : rows.Plan) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (s : Slice Std.U64) (s1 : Slice Std.U8)
  (party : Std.Usize) (sets : Slice Std.U64) (row : rows.Row)
  (pieces1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : pieces.Drawn)
  (x : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pieces.Drawn ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))))
    pieces.Drawn)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let (holders, carrier) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.Usize)) pieces1 m
    let i ← holders >>> party
    let i1 ← lift (i &&& 1#u64)
    if i1 = 1#u64
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))) x
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let (good, s3) ←
        pieces.Laws.impl.piece self plan
          { sid := a, salt := a1, groups := s, seeds := s1 } holders s2
      let i2 := Slice.len sets
      let v1 := deref_mut_back1 s3
      let x1 := deref_mut_back v1
      let v2 ←
        pieces.Laws.add_pieces_loop0_loop0 { start := 0#usize, «end» := i2 }
          sets out.shares row x1 holders
      if carrier = party
      then
        let i3 ← pingo.ramp.SIZE
        let z ←
          pieces.Laws.add_pieces_loop0_loop1 { start := 0#usize, «end» := i3 }
            out.carried x1
        ok (cont (iter1,
          { shares := v2, carried := z, good := (out.good && good) }, x1))
      else
        ok (cont (iter1, { out with shares := v2, good := (out.good && good) },
          x1))
    else ok (cont (iter1, out, x))

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::add_pieces]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.Laws.add_pieces_loop0
  (iter : core.ops.range.Range Std.Usize) (self : pieces.Laws)
  (plan : rows.Plan) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (s : Slice Std.U64) (s1 : Slice Std.U8) (party : Std.Usize)
  (sets : Slice Std.U64) (out : pieces.Drawn) (row : rows.Row)
  (pieces1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (x : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result pieces.Drawn
  := do
  loop
    (fun (iter1, out1, x1) => pieces.Laws.add_pieces_loop0.body self plan a a1
      s s1 party sets row pieces1 iter1 out1 x1)
    (iter, out, x)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::add_pieces]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.Laws.add_pieces
  (self : pieces.Laws) (plan : rows.Plan) (h : pieces.Held) (party : Std.Usize)
  (sets : Slice Std.U64) (out : pieces.Drawn) :
  Result ((core.result.Result Unit pingo.Abort) × pieces.Drawn)
  := do
  let row ← rows.Plan.impl.row plan
  let r ← rows.Plan.pieces plan
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := Array.repeat 256#usize 0#i32
    let i ← pingo.params.L
    let i1 ← pingo.params.K
    let i2 ← i + i1
    let v ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
        a i2
    let x ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes))) v
    let i3 := alloc.vec.Vec.len val
    let out1 ←
      pieces.Laws.add_pieces_loop0 { start := 0#usize, «end» := i3 } self plan
        h.sid h.salt h.groups h.seeds party sets out row val x
    ok (core.result.Result.Ok (), out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r1, out)

/-- [glaze_helped::pieces::sum]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.sum
  :
  Result (core.result.Result (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))) pingo.Abort)
  := do
  let i ← pingo.params.L
  let i1 ← pingo.params.K
  let i2 ← i + i1
  let a := Array.repeat 256#usize 0#i64
  let r ←
    pingo.memory.zeros (core.clone.CloneArray 256#usize core.clone.CloneI64) i2
      a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i3 ← pingo.params.L
    let i4 ← pingo.params.K
    let i5 ← i3 + i4
    let a1 := Array.repeat 256#usize 0#i64
    let r1 ←
      pingo.memory.zeros (core.clone.CloneArray 256#usize core.clone.CloneI64)
        i5 a1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let z ←
        zeroize.Zeroizing.new (Pair.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))) (val, val1)
      ok (core.result.Result.Ok z)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
        (alloc.vec.Vec (Array Std.I64 256#usize)))) (core.convert.FromSame
        pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
      (alloc.vec.Vec (Array Std.I64 256#usize)))) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_helped::pieces::sums]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.sums_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
  256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize))))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize)))))) (core.result.Result
    (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize))))) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some _ =>
    let r ← pieces.sum
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
          256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
          (core.convert.FromSame pingo.Abort) residual
      ok (done r1)

/-- [glaze_helped::pieces::sums]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.sums_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
  256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize))))) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec
    (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
    pingo.Abort)
  := do
  loop
    (fun (iter1, out1) => pieces.sums_loop.body iter1 out1)
    (iter, out)

/-- [glaze_helped::pieces::sums]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.sums
  (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec
    (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
    pingo.Abort)
  := do
  let r ←
    pingo.memory.space (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
      256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))) count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    pieces.sums_loop { start := 0#usize, «end» := count } val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
      256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
      (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::pieces::WEIGHT]
    Source: 'glaze/helped/src/pieces.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.pieces.WEIGHT : Std.U32 := 20#u32

/-- [glaze_helped::pieces::less]: loop body 1:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.less_loop0_loop0.body
  (lcm : Std.I64) (share : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rest : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some i =>
    let a ← Slice.index_usize rest j
    let i1 ← Array.index_usize a i
    let i2 ← lift (core.num.I64.wrapping_mul lcm i1)
    let i3 ← pieces.WEIGHT - 1#u32
    let i4 ← 1#i64 <<< i3
    let i5 ← lift (core.num.I64.wrapping_add i2 i4)
    let known ← i5 >>> pieces.WEIGHT
    let a1 ← Slice.index_usize share j
    let i6 ← Array.index_usize a1 i
    let i7 ← lift (core.num.I64.wrapping_sub i6 known)
    let (a2, index_mut_back) ← Slice.index_mut_usize rest j
    let a3 ← Array.update a2 i i7
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_helped::pieces::less]: loop 1:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.less_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (lcm : Std.I64)
  (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) (j : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, rest1) => pieces.less_loop0_loop0.body lcm share j iter1
      rest1)
    (iter, rest)

/-- [glaze_helped::pieces::less]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.less_loop0.body
  (lcm : Std.I64) (share : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (rest : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some j =>
    let rest1 ←
      pieces.less_loop0_loop0 { start := 0#usize, «end» := 256#usize } lcm
        share rest j
    ok (cont (iter1, rest1))

/-- [glaze_helped::pieces::less]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.less_loop0
  (iter : core.ops.range.Range Std.Usize) (lcm : Std.I64)
  (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, rest1) => pieces.less_loop0.body lcm share iter1 rest1)
    (iter, rest)

/-- [glaze_helped::pieces::less]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.less
  (lcm : Std.I64) (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i ← pingo.params.L
  let i1 ← pingo.params.K
  let i2 ← i + i1
  pieces.less_loop0 { start := 0#usize, «end» := i2 } lcm share rest

/-- [glaze_helped::pieces::finish]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.finish
  (lcm : Std.I64)
  (both : ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
  Std.I64 256#usize)))) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  let (v, v1) := both
  let s := alloc.vec.Vec.deref v
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
  let s2 ← pieces.less lcm s s1
  let v2 := deref_mut_back s2
  ok (v, v2)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::draw]: loop body 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.pieces.Laws.draw_loop.body
  (plan : rows.Plan) (iter : core.ops.range.Range Std.Usize)
  (out : pieces.Drawn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pieces.Drawn)
    pieces.Drawn)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let r ← rows.Plan.impl.row plan
    let i ← rows.Row.lcm r
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
        (alloc.vec.Vec (Array Std.I64 256#usize))))) out.shares a
    let (p, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) z
    let p1 ← pieces.finish i p
    let z1 := deref_mut_back p1
    let v := index_mut_back z1
    ok (cont (iter1, { out with shares := v }))

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::draw]: loop 0:
    Source: 'glaze/helped/src/pieces.rs' -/
@[rust_loop]
def _root_.glaze_helped.pieces.Laws.draw_loop
  (iter : core.ops.range.Range Std.Usize) (plan : rows.Plan)
  (out : pieces.Drawn) :
  Result pieces.Drawn
  := do
  loop
    (fun (iter1, out1) => pieces.Laws.draw_loop.body plan iter1 out1)
    (iter, out)

/-- [glaze_helped::pieces::{glaze_helped::pieces::Laws}::draw]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.Laws.draw
  (self : pieces.Laws) (plan : rows.Plan) (h : pieces.Held) (party : Std.Usize)
  (sets : Slice Std.U64) :
  Result (core.result.Result pieces.Drawn pingo.Abort)
  := do
  let i := Slice.len sets
  let r ← pieces.sums i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← pingo.ramp.SIZE
    let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i1
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
    let (r1, out) ←
      pieces.Laws.add_pieces self plan h party sets
        { shares := val, carried := z, good := true }
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, out1) ← pieces.Laws.all_noises self plan h party sets out
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i2 := Slice.len sets
        let out2 ←
          pieces.Laws.draw_loop { start := 0#usize, «end» := i2 } plan out1
        ok (core.result.Result.Ok out2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pieces.Drawn (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pieces.Drawn (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pieces.Drawn (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::pieces::{impl core::clone::Clone for glaze_helped::pieces::Held<'a>}::clone]:
    Source: 'glaze/helped/src/pieces.rs' -/
def _root_.glaze_helped.pieces.Held.Insts.CoreCloneClone.clone
  (self : pieces.Held) : Result pieces.Held := do
  ok self

/-- Trait implementation: [glaze_helped::pieces::{impl core::clone::Clone for glaze_helped::pieces::Held<'a>}]
    Source: 'glaze/helped/src/pieces.rs' -/
@[reducible]
def _root_.glaze_helped.pieces.Held.Insts.CoreCloneClone : core.clone.Clone pieces.Held := {
  clone := pieces.Held.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::pieces::{impl core::marker::Copy for glaze_helped::pieces::Held<'a>}]
    Source: 'glaze/helped/src/pieces.rs' -/
@[reducible]
def _root_.glaze_helped.pieces.Held.Insts.CoreMarkerCopy : core.marker.Copy pieces.Held := {
  cloneInst := pieces.Held.Insts.CoreCloneClone
}

end glaze_helped
