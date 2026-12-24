-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.CappedFixed
import Rust.RimeEarned.Funs.CappedRound
import Rust.RimeEarned.Funs.CappedWipe
import Rust.RimeEarned.Funs.Frame
import Rust.RimeEarned.Funs.Params
import Rust.RimeEarned.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::nonce::DRAWS]
    Source: 'rime-earned/src/nonce.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.nonce.DRAWS : Std.U16 := 1024#u16

/-- [rime_earned::nonce::words]: loop body 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop_body]
def _root_.rime_earned.nonce.words_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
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
    let s3 ← Slice.update out x i3
    ok (cont (iter1, s3))

/-- [rime_earned::nonce::words]: loop 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop]
def _root_.rime_earned.nonce.words_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => nonce.words_loop.body b iter1 out1)
    (iter, out)

/-- [rime_earned::nonce::words]:
    Source: 'rime-earned/src/nonce.rs' -/
def _root_.rime_earned.nonce.words
  (b : Slice Std.U8) (out : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len out
  nonce.words_loop { start := 0#usize, «end» := i } b out

/-- [rime_earned::nonce::first]:
    Source: 'rime-earned/src/nonce.rs' -/
def _root_.rime_earned.nonce.first
  (g : group.Group) (tk : Array Std.U8 64#usize) (j : Std.U16) (r : Std.U16)
  (y : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let i ← gauss.Planes.words g.first
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let planes ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← gauss.Planes.words g.first
  let i2 ← 8#usize * i1
  let w ← frame.bytes tk frame.FIRST j r 0#u8 i2
  let s := alloc.vec.Vec.deref w
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut planes)
  let s2 ← nonce.words s s1
  let v1 := deref_mut_back s2
  let s3 := alloc.vec.Vec.deref v1
  let (b, y1) ← gauss.Planes.sample g.first s3 y
  let b1 ← ct.open core.core.marker.CopyBool b
  ok (b1, y1)

/-- [rime_earned::nonce::image]: loop body 1:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop_body]
def _root_.rime_earned.nonce.image_loop0_loop0.body
  (y : Slice (Array Std.I32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lifted : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lifted)
  | some i =>
    let a ← Slice.index_usize y l
    let i1 ← Array.index_usize a i
    let i2 ← mldsa.ring.from_signed i1
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) lifted l
    let a2 ← Array.update a1 i i2
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_earned::nonce::image]: loop 1:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop]
def _root_.rime_earned.nonce.image_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.I32 256#usize))
  (lifted : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (l : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, lifted1) => nonce.image_loop0_loop0.body y l iter1 lifted1)
    (iter, lifted)

/-- [rime_earned::nonce::image]: loop body 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop_body]
def _root_.rime_earned.nonce.image_loop0.body
  (y : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (lifted : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lifted)
  | some l =>
    let lifted1 ←
      nonce.image_loop0_loop0 { start := 0#usize, «end» := 256#usize } y lifted
        l
    ok (cont (iter1, lifted1))

/-- [rime_earned::nonce::image]: loop 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop]
def _root_.rime_earned.nonce.image_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.I32 256#usize))
  (lifted : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, lifted1) => nonce.image_loop0.body y iter1 lifted1)
    (iter, lifted)

/-- [rime_earned::nonce::image]:
    Source: 'rime-earned/src/nonce.rs' -/
def _root_.rime_earned.nonce.image
  (g : group.Group) (y : Slice (Array Std.I32 256#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i := Slice.len y
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let lifted ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#u32
  let i1 ← params.Row.k2 g.row
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 i1
  let u ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let i2 := Slice.len y
  let lifted1 ← nonce.image_loop0 { start := 0#usize, «end» := i2 } y lifted
  let s := alloc.vec.Vec.deref lifted1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut u)
  let s2 ← mldsa.ring.Matrix.times g.a s s1
  let v2 := deref_mut_back s2
  ok v2

/-- [rime_earned::nonce::round_row]: loop body 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop_body]
def _root_.rime_earned.nonce.round_row_loop.body
  (grid : capped.round.Grid) (u : Array Std.U32 256#usize) (b : Slice Std.U8)
  (step : Std.U32) (points : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (k : Array Std.I16 256#usize) (n : Array Std.I32 256#usize)
  (failed : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    256#usize) × (Array Std.I32 256#usize) × Std.U64) ((Array Std.I16
    256#usize) × (Array Std.I32 256#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (k, n, failed))
  | some i =>
    let i1 ← Array.index_usize u i
    let i2 ← lift (core.convert.num.FromU64U32.from i1)
    let i3 ← 12#usize * i
    let i4 ← capped.fixed.coin b i3
    let («at», fail1) ← capped.round.Grid.round grid i2 i4
    let i5 ← lift (IScalar.cast .I16 «at»)
    let a ← Array.update k i i5
    let i6 ← capped.round.point «at» step points
    let i7 ← Array.index_usize u i
    let i8 ← lift (UScalar.hcast .I32 i7)
    let i9 ← lift (core.num.I32.wrapping_sub i6 i8)
    let a1 ← Array.update n i i9
    let failed1 ← lift (failed ||| fail1)
    ok (cont (iter1, a, a1, failed1))

/-- [rime_earned::nonce::round_row]: loop 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop]
def _root_.rime_earned.nonce.round_row_loop
  (iter : core.ops.range.Range Std.Usize) (grid : capped.round.Grid)
  (u : Array Std.U32 256#usize) (b : Slice Std.U8)
  (k : Array Std.I16 256#usize) (n : Array Std.I32 256#usize) (step : Std.U32)
  (points : Std.U32) (failed : Std.U64) :
  Result ((Array Std.I16 256#usize) × (Array Std.I32 256#usize) × Std.U64)
  := do
  loop
    (fun (iter1, k1, n1, failed1) => nonce.round_row_loop.body grid u b step
      points iter1 k1 n1 failed1)
    (iter, k, n, failed)

/-- [rime_earned::nonce::round_row]:
    Source: 'rime-earned/src/nonce.rs' -/
def _root_.rime_earned.nonce.round_row
  (grid : capped.round.Grid) (l : Std.U32) (u : Array Std.U32 256#usize)
  (b : Slice Std.U8) (k : Array Std.I16 256#usize)
  (n : Array Std.I32 256#usize) :
  Result (Bool × (Array Std.I16 256#usize) × (Array Std.I32 256#usize))
  := do
  let step ← params.CELL / l
  let points ← 16#u32 * l
  let (k1, n1, failed) ←
    nonce.round_row_loop { start := 0#usize, «end» := 256#usize } grid u b k n
      step points 0#u64
  let i ← ct.open core.marker.CopyU64 failed
  ok (decide (i = 0#u64), k1, n1)

/-- [rime_earned::nonce::attempt]: loop body 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop_body]
def _root_.rime_earned.nonce.attempt_loop.body
  (r : params.Row) (g : capped.round.Grid) (g1 : capped.round.Grid)
  (tk : Array Std.U8 64#usize) (j : Std.U16) (r1 : Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w1 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize)))
  (kept : Bool)
  (u : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I16 256#usize))) × Bool × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) ((capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I16 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, w1, kept))
  | some s =>
    if kept
    then
      let i ← lift (UScalar.cast .U8 s)
      let b ← frame.bytes tk frame.COARSE j r1 i 3072#usize
      if s = 0#usize
      then
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U32 256#usize)) u s
        let s1 := alloc.vec.Vec.deref b
        let (a1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I16 256#usize)) w1 s
        let (a2, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I32 256#usize)) w s
        let (kept1, a3, a4) ← nonce.round_row g r.l0 a s1 a1 a2
        let v := index_mut_back1 a4
        let v1 := index_mut_back a3
        ok (cont (iter1, v, v1, kept1, u))
      else
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U32 256#usize)) u s
        let s1 := alloc.vec.Vec.deref b
        let (a1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I16 256#usize)) w1 s
        let (a2, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I32 256#usize)) w s
        let (kept1, a3, a4) ← nonce.round_row g1 r.l a s1 a1 a2
        let v := index_mut_back1 a4
        let v1 := index_mut_back a3
        ok (cont (iter1, v, v1, kept1, u))
    else ok (cont (iter1, w, w1, false, u))

/-- [rime_earned::nonce::attempt]: loop 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop]
def _root_.rime_earned.nonce.attempt_loop
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (g : capped.round.Grid) (g1 : capped.round.Grid) (tk : Array Std.U8 64#usize)
  (j : Std.U16) (r1 : Std.U16)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w1 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize)))
  (kept : Bool)
  (u : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, w2, w3, kept1, u1) => nonce.attempt_loop.body r g g1 tk j r1
      iter1 w2 w3 kept1 u1)
    (iter, w, w1, kept, u)

/-- [rime_earned::nonce::attempt]:
    Source: 'rime-earned/src/nonce.rs' -/
def _root_.rime_earned.nonce.attempt
  (g : group.Group) (tk : Array Std.U8 64#usize) (j : Std.U16) (r : Std.U16)
  (x : nonce.Nonce) :
  Result (Bool × nonce.Nonce)
  := do
  let v := x.y
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let (kept, s1) ← nonce.first g tk j r s
  let v1 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref v1
  let u ← nonce.image g s2
  let i ← params.Row.k2 g.row
  let (w, w1, kept1) ←
    nonce.attempt_loop { start := 0#usize, «end» := i } g.row g.wide 
      g.coarse tk j r x.n x.k kept u
  ok (kept1, { y := v1, n := w, k := w1 })

/-- [rime_earned::nonce::draw]: loop body 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop_body]
def _root_.rime_earned.nonce.draw_loop.body
  (r : params.Row) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v4 : alloc.vec.Vec Std.U16)
  (i : Std.U64) (tk : Array Std.U8 64#usize) (j : Std.U16) (x : nonce.Nonce)
  (kept : Bool) (r1 : Std.U16) :
  Result (ControlFlow (nonce.Nonce × Bool × Std.U16) (nonce.Nonce × Bool))
  := do
  if kept
  then ok (done (x, true))
  else
    if r1 < nonce.DRAWS
    then
      let (kept1, x1) ←
        nonce.attempt
          {
            row := r,
            did := a,
            gid := a1,
            a := m,
            a1 := v,
            pk := v1,
            tr := a2,
            low := v2,
            images := v3,
            «public» := pk,
            wide := g,
            coarse := g1,
            fine := g2,
            first := p,
            tables := t,
            admit := a3,
            moves := v4,
            «seal» := i
          } tk j r1 x
      let r2 ← r1 + 1#u16
      ok (cont (x1, kept1, r2))
    else ok (done (x, false))

/-- [rime_earned::nonce::draw]: loop 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop]
def _root_.rime_earned.nonce.draw_loop
  (r : params.Row) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v4 : alloc.vec.Vec Std.U16)
  (i : Std.U64) (tk : Array Std.U8 64#usize) (j : Std.U16) (x : nonce.Nonce)
  (kept : Bool) (r1 : Std.U16) :
  Result (nonce.Nonce × Bool)
  := do
  loop
    (fun (x1, kept1, r2) => nonce.draw_loop.body r a a1 m v v1 a2 v2 v3 pk g g1
      g2 p t a3 v4 i tk j x1 kept1 r2)
    (x, kept, r1)

/-- [rime_earned::nonce::draw]:
    Source: 'rime-earned/src/nonce.rs' -/
def _root_.rime_earned.nonce.draw
  (g : group.Group) (tk : Array Std.U8 64#usize) (j : Std.U16) :
  Result (Option nonce.Nonce)
  := do
  let a := Array.repeat 256#usize 0#i32
  let i ← params.Row.l1 g.row
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let w ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#i32
  let i1 ← params.Row.k2 g.row
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 i1
  let w1 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  let a2 := Array.repeat 256#usize 0#i16
  let i2 ← params.Row.k2 g.row
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI16)
      a2 i2
  let w2 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I16.Insts.ZeroizeDefaultIsZeroes))) v2
  let (x, kept) ←
    nonce.draw_loop g.row g.did g.gid g.a g.a1 g.pk g.tr g.low g.images
      g.public g.wide g.coarse g.fine g.first g.tables g.admit g.moves 
      g.seal tk j { y := w, n := w1, k := w2 } false 0#u16
  if kept
  then ok (some x)
  else ok none

/-- [rime_earned::nonce::finer_place]:
    Source: 'rime-earned/src/nonce.rs' -/
def _root_.rime_earned.nonce.finer_place
  (g : group.Group) (k : Std.I32) (n : Std.I32) (coin : Std.U128) :
  Result (Std.I32 × Std.I32 × Std.U64)
  := do
  let i ← 16#u32 * g.row.l
  let points ← i * g.row.ratio
  let i1 ← lift (core.convert.num.FromU64U32.from mldsa.ring.Q)
  let i2 ← g.row.bb * i1
  let turn ← lift (UScalar.hcast .I64 i2)
  let i3 ← params.Row.coarse_step g.row
  let i4 ← 16#u32 * g.row.l
  let i5 ← capped.round.point k i3 i4
  let u ← lift (core.num.I32.wrapping_sub i5 n)
  let i6 ← lift (UScalar.hcast .I64 g.row.bb)
  let i7 ← lift (core.convert.num.FromI64I32.from u)
  let i8 ← lift (core.num.I64.wrapping_mul i6 i7)
  let i9 ← lift (UScalar.hcast .I64 g.row.ba)
  let i10 ← lift (core.convert.num.FromI64I32.from n)
  let i11 ← lift (core.num.I64.wrapping_mul i9 i10)
  let a ← lift (core.num.I64.wrapping_add i8 i11)
  let under ← a >>> 63#i32
  let i12 ← turn - 1#i64
  let i13 ← lift (core.num.I64.wrapping_sub i12 a)
  let «over» ← i13 >>> 63#i32
  let i14 ← lift (under &&& turn)
  let i15 ← lift (core.num.I64.wrapping_add a i14)
  let i16 ← lift («over» &&& turn)
  let centre ← lift (core.num.I64.wrapping_sub i15 i16)
  let i17 ← lift (IScalar.hcast .U64 centre)
  let («at», fail1) ← capped.round.Grid.round g.fine i17 coin
  let i18 ← lift (IScalar.cast .I32 under)
  let i19 ← lift (UScalar.hcast .I32 points)
  let i20 ← lift (i18 &&& i19)
  let i21 ← lift (core.num.I32.wrapping_sub «at» i20)
  let i22 ← lift (IScalar.cast .I32 «over»)
  let i23 ← lift (UScalar.hcast .I32 points)
  let i24 ← lift (i22 &&& i23)
  let at1 ← lift (core.num.I32.wrapping_add i21 i24)
  let i25 ← params.Row.fine_step g.row
  let i26 ← capped.round.point at1 i25 points
  let noise ← lift (core.num.I32.wrapping_sub i26 u)
  let i27 ← lift (UScalar.hcast .I32 g.row.ratio)
  let i28 ← lift (core.num.I32.wrapping_mul k i27)
  let i29 ← lift (core.num.I32.wrapping_sub at1 i28)
  ok (noise, i29, fail1)

/-- [rime_earned::nonce::finer]: loop body 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop_body]
def _root_.rime_earned.nonce.finer_loop.body
  (g : group.Group) (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (x : nonce.Nonce)
  (b : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (r : capped.wipe.Wiped (alloc.vec.Vec Std.I32)) (failed : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × nonce.Nonce ×
    (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.I32)) × Std.U64) (nonce.Nonce × (capped.wipe.Wiped
    (alloc.vec.Vec Std.I32)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, r, failed))
  | some i1 =>
    let s ← params.Places.row { m := i, «at» := v } i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let p ← lift (core.convert.num.FromUsizeU8.from i2)
    let v1 := x.k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        256#usize)) v1 s
    let i3 ← Array.index_usize a p
    let i4 ← lift (core.convert.num.FromI32I16.from i3)
    let v2 := x.n
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v2 s
    let i5 ← Array.index_usize a1 p
    let s1 := alloc.vec.Vec.deref b
    let i6 ← 12#usize * i1
    let i7 ← capped.fixed.coin s1 i6
    let (noise, step, fail1) ← nonce.finer_place g i4 i5 i7
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) v2 s
    let a3 ← Array.update a2 p noise
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32) r
        i1
    let failed1 ← lift (failed ||| fail1)
    let v3 := index_mut_back1 step
    let v4 := index_mut_back a3
    ok (cont (iter1, { x with n := v4 }, b, v3, failed1))

/-- [rime_earned::nonce::finer]: loop 0:
    Source: 'rime-earned/src/nonce.rs' -/
@[rust_loop]
def _root_.rime_earned.nonce.finer_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (x : nonce.Nonce)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (b : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (r : capped.wipe.Wiped (alloc.vec.Vec Std.I32)) (failed : Std.U64) :
  Result (nonce.Nonce × (capped.wipe.Wiped (alloc.vec.Vec Std.I32)) × Std.U64)
  := do
  loop
    (fun (iter1, x1, b1, r1, failed1) => nonce.finer_loop.body g i v iter1 x1
      b1 r1 failed1)
    (iter, x, b, r, failed)

/-- [rime_earned::nonce::finer]:
    Source: 'rime-earned/src/nonce.rs' -/
def _root_.rime_earned.nonce.finer
  (g : group.Group) (tk : Array Std.U8 64#usize) (j : Std.U16)
  (x : nonce.Nonce) (places : params.Places) :
  Result (((capped.wipe.Wiped (alloc.vec.Vec Std.I32)) × Bool) × nonce.Nonce)
  := do
  let count := alloc.vec.Vec.len places.at
  let i ← 12#usize * count
  let b ← frame.bytes tk frame.FINE j 0#u16 0#u8 i
  let v ← alloc.vec.from_elem core.clone.CloneI32 0#i32 count
  let r ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) v
  let (x1, r1, failed) ←
    nonce.finer_loop { start := 0#usize, «end» := count } g x places.m
      places.at b r 0#u64
  let i1 ← ct.open core.marker.CopyU64 failed
  ok ((r1, i1 = 0#u64), x1)

end rime_earned
