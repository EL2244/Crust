-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.RimeSrcParts
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::piece::first_image]: loop body 0:
    Source: 'ogive/src/piece.rs' -/
@[rust_loop_body]
def _root_.ogive.piece.first_image_loop.body
  (x : rime.parts.Vector) (iter : core.ops.range.Range Std.Usize)
  (lifted : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lifted)
  | some l =>
    let s ← rime.parts.Vector.one x
    let a ← Slice.index_usize s l
    let a1 ← mldsa.ring.lifted a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) lifted l
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [ogive::piece::first_image]: loop 0:
    Source: 'ogive/src/piece.rs' -/
@[rust_loop]
def _root_.ogive.piece.first_image_loop
  (iter : core.ops.range.Range Std.Usize) (x : rime.parts.Vector)
  (lifted : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, lifted1) => piece.first_image_loop.body x iter1 lifted1)
    (iter, lifted)

/-- [ogive::piece::first_image]:
    Source: 'ogive/src/piece.rs' -/
def _root_.ogive.piece.first_image
  (a : mldsa.ring.Matrix) (x : rime.parts.Vector) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 params.L1
  let lifted ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let a2 := Array.repeat 256#usize 0#u32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a2 params.K2
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let lifted1 ←
    piece.first_image_loop { start := 0#usize, «end» := params.L1 } x lifted
  let s := alloc.vec.Vec.deref lifted1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s2 ← mldsa.ring.Matrix.times a s s1
  let v2 := deref_mut_back s2
  ok v2

/-- [ogive::piece::image]: loop body 1:
    Source: 'ogive/src/piece.rs' -/
@[rust_loop_body]
def _root_.ogive.piece.image_loop0_loop0.body
  (x : rime.parts.Vector) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) out l
    let i1 ← Array.index_usize a i
    let s ← rime.parts.Vector.two x
    let a1 ← Slice.index_usize s l
    let i2 ← Array.index_usize a1 i
    let i3 ← mldsa.ring.from_signed i2
    let i4 ← mldsa.ring.add i1 i3
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out l
    let a3 ← Array.update a2 i i4
    let v := index_mut_back a3
    ok (cont (iter1, v))

/-- [ogive::piece::image]: loop 1:
    Source: 'ogive/src/piece.rs' -/
@[rust_loop]
def _root_.ogive.piece.image_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : rime.parts.Vector)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) (l : Std.Usize)
  :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => piece.image_loop0_loop0.body x l iter1 out1)
    (iter, out)

/-- [ogive::piece::image]: loop body 0:
    Source: 'ogive/src/piece.rs' -/
@[rust_loop_body]
def _root_.ogive.piece.image_loop0.body
  (x : rime.parts.Vector) (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      piece.image_loop0_loop0 { start := 0#usize, «end» := 256#usize } x out l
    ok (cont (iter1, out1))

/-- [ogive::piece::image]: loop 0:
    Source: 'ogive/src/piece.rs' -/
@[rust_loop]
def _root_.ogive.piece.image_loop0
  (iter : core.ops.range.Range Std.Usize) (x : rime.parts.Vector)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => piece.image_loop0.body x iter1 out1)
    (iter, out)

/-- [ogive::piece::image]:
    Source: 'ogive/src/piece.rs' -/
def _root_.ogive.piece.image
  (a : mldsa.ring.Matrix) (x : rime.parts.Vector) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let out ← piece.first_image a x
  piece.image_loop0 { start := 0#usize, «end» := params.K2 } x out

/-- [ogive::piece::drawn]:
    Source: 'ogive/src/piece.rs' -/
def _root_.ogive.piece.drawn
  (terms : describe.Terms) (key : Array Std.U8 32#usize)
  (label : Array Std.U8 64#usize) :
  Result (rime.parts.Vector × Bool)
  := do
  let b ←
    params.Pieces.Insts.CoreCmpPartialEqPieces.eq terms.row.pieces
      params.Pieces.Stock
  if b
  then rime.parts.bounded 65#u8 key label
  else
    let i ← Array.index_usize terms.row.piece 0#usize
    let i1 ← Array.index_usize terms.row.piece 1#usize
    let shape ← gauss.Shape.new (i, 256#u64) (i1, 256#u64) params.L1 params.K2
    rime.parts.gaussian 65#u8 shape key frame.PIECE label

/-- [ogive::piece::piece]:
    Source: 'ogive/src/piece.rs' -/
def _root_.ogive.piece.piece
  (terms : describe.Terms) (seed : Slice Std.U8) (sid : Array Std.U8 64#usize)
  (c : Std.U16) :
  Result (Option rime.parts.Vector)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        112#u8, 105#u8, 101#u8, 99#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8
        ]))
  let f ← frame.h terms.form s
  let f1 ← frame.Framed.part f seed
  let s1 ← lift (Array.to_slice sid)
  let f2 ← frame.Framed.part f1 s1
  let f3 ← frame.Framed.word f2 c
  let key ← frame.Framed.secret 32#usize f3
  let s2 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 105#u8, 101#u8, 99#u8, 101#u8 ]))
  let f4 ← frame.h terms.form s2
  let s3 ← lift (Array.to_slice sid)
  let f5 ← frame.Framed.part f4 s3
  let f6 ← frame.Framed.word f5 c
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
  let f7 ← frame.Framed.part f6 s4
  let label ← frame.Framed.public 64#usize f7
  let (x, good) ← piece.drawn terms key label
  let b ← ct.open core.core.marker.CopyBool good
  if b
  then ok (some x)
  else ok none

/-- [ogive::piece::IMAGE]
    Source: 'ogive/src/piece.rs' -/
@[global_simps, irreducible]
def _root_.ogive.piece.IMAGE : Result Std.Usize := 736#usize * params.K2

end ogive
