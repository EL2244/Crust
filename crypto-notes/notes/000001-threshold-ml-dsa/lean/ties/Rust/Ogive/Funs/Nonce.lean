-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Fixed
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Piece
import Rust.Ogive.Funs.Round
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::nonce::COIN]
    Source: 'ogive/src/nonce.rs' -/
@[global_simps, irreducible] def _root_.ogive.nonce.COIN : Std.Usize := 14#usize

/-- [ogive::nonce::round_row]: loop body 0:
    Source: 'ogive/src/nonce.rs' -/
@[rust_loop_body]
def _root_.ogive.nonce.round_row_loop.body
  (grid : round.Grid) (u : Array Std.U32 256#usize) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (k : Array Std.U32 256#usize)
  (n : Array Std.I32 256#usize) (failed : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize) × (Array Std.I32 256#usize) × Std.U64) ((Array Std.U32
    256#usize) × (Array Std.I32 256#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (k, n, failed))
  | some i =>
    let i1 ← Array.index_usize u i
    let i2 ← lift (core.convert.num.FromU64U32.from i1)
    let i3 ← nonce.COIN * i
    let i4 ← fixed.coin b i3
    let («at», fail1) ← round.Grid.round grid i2 i4
    let (point, index) ← round.Grid.point grid «at»
    let a ← Array.update k i index
    let i5 ← Array.index_usize u i
    let i6 ← lift (UScalar.hcast .I32 i5)
    let i7 ← lift (core.num.I32.wrapping_sub point i6)
    let a1 ← Array.update n i i7
    let failed1 ← lift (failed ||| fail1)
    ok (cont (iter1, a, a1, failed1))

/-- [ogive::nonce::round_row]: loop 0:
    Source: 'ogive/src/nonce.rs' -/
@[rust_loop]
def _root_.ogive.nonce.round_row_loop
  (iter : core.ops.range.Range Std.Usize) (grid : round.Grid)
  (u : Array Std.U32 256#usize) (b : Slice Std.U8)
  (k : Array Std.U32 256#usize) (n : Array Std.I32 256#usize)
  (failed : Std.U64) :
  Result ((Array Std.U32 256#usize) × (Array Std.I32 256#usize) × Std.U64)
  := do
  loop
    (fun (iter1, k1, n1, failed1) => nonce.round_row_loop.body grid u b iter1
      k1 n1 failed1)
    (iter, k, n, failed)

/-- [ogive::nonce::round_row]:
    Source: 'ogive/src/nonce.rs' -/
def _root_.ogive.nonce.round_row
  (grid : round.Grid) (u : Array Std.U32 256#usize) (b : Slice Std.U8)
  (k : Array Std.U32 256#usize) (n : Array Std.I32 256#usize) :
  Result (Bool × (Array Std.U32 256#usize) × (Array Std.I32 256#usize))
  := do
  let (k1, n1, failed) ←
    nonce.round_row_loop { start := 0#usize, «end» := 256#usize } grid u b k n
      0#u64
  let i ← ct.open core.marker.CopyU64 failed
  ok (decide (i = 0#u64), k1, n1)

/-- [ogive::nonce::first]: loop body 0:
    Source: 'ogive/src/nonce.rs' -/
@[rust_loop_body]
def _root_.ogive.nonce.first_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    let word := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let i ← 8#usize * x
    let i1 ← 8#usize * x
    let i2 ← i1 + 8#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := to_slice_mut_back s2
    let i3 ← lift (core.num.U64.from_le_bytes word1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        x
    let v1 := index_mut_back i3
    ok (cont (iter1, v1))

/-- [ogive::nonce::first]: loop 0:
    Source: 'ogive/src/nonce.rs' -/
@[rust_loop]
def _root_.ogive.nonce.first_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (v : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => nonce.first_loop.body b iter1 v1)
    (iter, v)

/-- [ogive::nonce::first]:
    Source: 'ogive/src/nonce.rs' -/
def _root_.ogive.nonce.first
  (planes : gauss.Planes) (b : Slice Std.U8)
  (y : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let i ← gauss.Planes.words planes
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let words ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := alloc.vec.Vec.len words
  let v1 ← nonce.first_loop { start := 0#usize, «end» := i1 } b words
  let s := alloc.vec.Vec.deref v1
  let (b1, y1) ← gauss.Planes.sample planes s y
  let b2 ← ct.open core.core.marker.CopyBool b1
  ok (b2, y1)

/-- [ogive::nonce::attempt]: loop body 0:
    Source: 'ogive/src/nonce.rs' -/
@[rust_loop_body]
def _root_.ogive.nonce.attempt_loop.body
  (grid : round.Grid) (link1 : link.Link) (toss : Array Std.U8 64#usize)
  (j : Std.U16) (r : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (v : rime.parts.Vector)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) (kept : Bool)
  (u : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rime.parts.Vector ×
    (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) × Bool × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (rime.parts.Vector ×
    (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, w, kept))
  | some s =>
    if kept
    then
      let s1 ←
        lift (Array.to_slice
          (Array.make 5#usize [ 114#u8, 111#u8, 117#u8, 110#u8, 100#u8 ]))
      let f ← link.Link.stream link1 s1
      let s2 ← lift (Array.to_slice toss)
      let f1 ← frame.Framed.part f s2
      let f2 ← frame.Framed.word f1 j
      let f3 ← frame.Framed.word f2 r
      let i ← lift (UScalar.cast .U8 s)
      let s3 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
      let f4 ← frame.Framed.part f3 s3
      let i1 ← 256#usize * nonce.COIN
      let b ← frame.Framed.stream f4 i1
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) u s
      let s4 := alloc.vec.Vec.deref b
      let (a1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) w s
      let ((s5, s6), parts_back) ← rime.parts.Vector.parts v
      let (a2, index_mut_back1) ← Slice.index_mut_usize s6 s
      let (kept1, a3, a4) ← nonce.round_row grid a s4 a1 a2
      let v1 := index_mut_back a3
      let s7 := index_mut_back1 a4
      let v2 := parts_back (s5, s7)
      ok (cont (iter1, v2, v1, kept1, u))
    else ok (cont (iter1, v, w, false, u))

/-- [ogive::nonce::attempt]: loop 0:
    Source: 'ogive/src/nonce.rs' -/
@[rust_loop]
def _root_.ogive.nonce.attempt_loop
  (iter : core.ops.range.Range Std.Usize) (grid : round.Grid)
  (link1 : link.Link) (toss : Array Std.U8 64#usize) (j : Std.U16)
  (r : Std.U16) (v : rime.parts.Vector)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) (kept : Bool)
  (u : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (rime.parts.Vector × (wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize))) × Bool)
  := do
  loop
    (fun (iter1, v1, w1, kept1, u1) => nonce.attempt_loop.body grid link1 toss
      j r iter1 v1 w1 kept1 u1)
    (iter, v, w, kept, u)

/-- [ogive::nonce::attempt]:
    Source: 'ogive/src/nonce.rs' -/
def _root_.ogive.nonce.attempt
  (g : group.Group) (planes : gauss.Planes) (grid : round.Grid)
  (link1 : link.Link) (toss : Array Std.U8 64#usize) (j : Std.U16)
  (r : Std.U16) (x : nonce.Nonce) :
  Result (Bool × nonce.Nonce)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 102#u8, 105#u8, 114#u8, 115#u8, 116#u8 ]))
  let f ← link.Link.stream link1 s
  let s1 ← lift (Array.to_slice toss)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 j
  let f3 ← frame.Framed.word f2 r
  let i ← gauss.Planes.words planes
  let i1 ← 8#usize * i
  let b ← frame.Framed.stream f3 i1
  let s2 := alloc.vec.Vec.deref b
  let ((s3, s4), parts_back) ← rime.parts.Vector.parts x.y
  let (kept, s5) ← nonce.first planes s2 s3
  let v := parts_back (s5, s4)
  let u ← piece.first_image g.a v
  let (v1, w, kept1) ←
    nonce.attempt_loop { start := 0#usize, «end» := params.K2 } grid link1 toss
      j r v x.w kept u
  ok (kept1, { y := v1, w })

/-- [ogive::nonce::DRAWS]
    Source: 'ogive/src/nonce.rs' -/
@[global_simps, irreducible] def _root_.ogive.nonce.DRAWS : Std.U16 := 1024#u16

/-- [ogive::nonce::on_grid]: loop body 0:
    Source: 'ogive/src/nonce.rs' -/
@[rust_loop_body]
def _root_.ogive.nonce.on_grid_loop.body
  (g : group.Group) (planes : gauss.Planes) (grid : round.Grid)
  (link1 : link.Link) (toss : Array Std.U8 64#usize) (j : Std.U16)
  (x : nonce.Nonce) (kept : Bool) (r : Std.U16) :
  Result (ControlFlow (nonce.Nonce × Bool × Std.U16) (nonce.Nonce × Bool ×
    Std.U16))
  := do
  if kept
  then ok (done (x, true, r))
  else
    if r < nonce.DRAWS
    then
      let (kept1, x1) ← nonce.attempt g planes grid link1 toss j r x
      let r1 ← r + 1#u16
      ok (cont (x1, kept1, r1))
    else ok (done (x, false, r))

/-- [ogive::nonce::on_grid]: loop 0:
    Source: 'ogive/src/nonce.rs' -/
@[rust_loop]
def _root_.ogive.nonce.on_grid_loop
  (g : group.Group) (planes : gauss.Planes) (grid : round.Grid)
  (link1 : link.Link) (toss : Array Std.U8 64#usize) (j : Std.U16)
  (x : nonce.Nonce) (kept : Bool) (r : Std.U16) :
  Result (nonce.Nonce × Bool × Std.U16)
  := do
  loop
    (fun (x1, kept1, r1) => nonce.on_grid_loop.body g planes grid link1 toss j
      x1 kept1 r1)
    (x, kept, r)

/-- [ogive::nonce::on_grid]:
    Source: 'ogive/src/nonce.rs' -/
def _root_.ogive.nonce.on_grid
  (g : group.Group) (planes : gauss.Planes) (grid : round.Grid)
  (link1 : link.Link) (toss : Array Std.U8 64#usize) (j : Std.U16) :
  Result ((Option nonce.Nonce) × Std.U16)
  := do
  let v ← rime.parts.Vector.zero 65#u8
  let a := Array.repeat 256#usize 0#u32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      params.K2
  let w ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let (x, kept, r) ←
    nonce.on_grid_loop g planes grid link1 toss j { y := v, w } false 0#u16
  if kept
  then ok (some x, r)
  else ok (none, r)

/-- [ogive::nonce::on_cells]: loop body 0:
    Source: 'ogive/src/nonce.rs' -/
@[rust_loop_body]
def _root_.ogive.nonce.on_cells_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 136#usize)) (stream : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 136#usize)) × mldsa.keccak.Stream) (alloc.vec.Vec (Array Std.U8
    136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some m =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 136#usize)) v m
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let a1 := to_slice_mut_back s1
    let v1 := index_mut_back a1
    ok (cont (iter1, v1, stream1))

/-- [ogive::nonce::on_cells]: loop 0:
    Source: 'ogive/src/nonce.rs' -/
@[rust_loop]
def _root_.ogive.nonce.on_cells_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 136#usize)) (stream : mldsa.keccak.Stream) :
  Result (alloc.vec.Vec (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, v1, stream1) => nonce.on_cells_loop.body iter1 v1 stream1)
    (iter, v, stream)

/-- [ogive::nonce::on_cells]:
    Source: 'ogive/src/nonce.rs' -/
def _root_.ogive.nonce.on_cells
  (g : group.Group) (shape : gauss.Shape) (link1 : link.Link)
  (toss : Array Std.U8 64#usize) (j : Std.U16) :
  Result (Option nonce.Nonce)
  := do
  let a := Array.repeat 136#usize 0#u8
  let i ← gauss.Shape.blocks shape
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      i
  let blocks ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
  let f ← link.Link.stream link1 s
  let s1 ← lift (Array.to_slice toss)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 j
  let stream ← frame.Framed.open f2
  let i1 := alloc.vec.Vec.len blocks
  let v1 ← nonce.on_cells_loop { start := 0#usize, «end» := i1 } blocks stream
  let y ← rime.parts.Vector.zero 65#u8
  let ((one, two), parts_back) ← rime.parts.Vector.parts y
  let s2 := alloc.vec.Vec.deref v1
  let (b, one1, two1) ← gauss.Shape.sample shape s2 one two
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then
    let y1 := parts_back (one1, two1)
    let w ← piece.image g.a y1
    ok (some { y := y1, w })
  else ok none

/-- [ogive::nonce::draw]:
    Source: 'ogive/src/nonce.rs' -/
def _root_.ogive.nonce.draw
  (g : group.Group) (link1 : link.Link) (toss : Array Std.U8 64#usize)
  (j : Std.U16) :
  Result (Option nonce.Nonce)
  := do
  match g.sampler with
  | nonce.Sampler.Cells shape => nonce.on_cells g shape link1 toss j
  | nonce.Sampler.Points planes grid =>
    let (o, _) ← nonce.on_grid g planes grid link1 toss j
    ok o

/-- [ogive::nonce::{ogive::nonce::Sampler}::new]:
    Source: 'ogive/src/nonce.rs' -/
def _root_.ogive.nonce.Sampler.new (row : params.Row) : Result nonce.Sampler := do
  if row.grid = 0#u32
  then
    let i ← 32#u64 * row.v
    let s ← gauss.Shape.new (i, 1#u64) (row.v, 1#u64) params.L1 params.K2
    ok (nonce.Sampler.Cells s)
  else
    let i ← 32#u64 * row.v
    let p ← gauss.Planes.new (i, 1#u64) params.L1
    let g ← round.Grid.new row
    ok (nonce.Sampler.Points p g)

end ogive
