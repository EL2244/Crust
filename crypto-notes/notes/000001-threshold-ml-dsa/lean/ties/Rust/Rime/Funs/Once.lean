-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Content
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Sample
import Rust.Rime.Funs.Session
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Share
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::once::{rime::once::Asked}::signers]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Asked.signers (self : once.Asked) : Result Std.U16 := do
  ok self.b.x.s

/-- [rime::once::{rime::once::Asked}::ctx]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Asked.impl.ctx (self : once.Asked) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.ctx)

/-- [rime::once::{rime::once::Asked}::msg]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Asked.impl.msg (self : once.Asked) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.msg)

/-- [rime::once::verify_stamped]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.verify_stamped
  (pk : Slice Std.U8) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len sig
  let i1 ← content.STAMP + params.SIGNATURE
  if i = i1
  then
    let i2 := Slice.len ctx
    let i3 ← content.CONTEXT
    if i2 <= i3
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) sig
          { «end» := content.STAMP }
      let v ← pack.join s ctx
      let s1 := alloc.vec.Vec.deref v
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sig
          { start := content.STAMP }
      ext.verify_stock mldsa.params.Set.MlDsa87 pk s1 msg s2
    else ok false
  else ok false

/-- [rime::once::shift]: loop body 0:
    Source: 'rime/src/once.rs' -/
@[rust_loop_body]
def _root_.rime.once.shift_loop.body
  (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (w : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize w i
    let i2 ← Array.index_usize a i1
    let i3 ← i2 >>> bits
    let (a1, index_mut_back) ← Slice.index_mut_usize w i
    let a2 ← Array.update a1 i1 i3
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime::once::shift]: loop 0:
    Source: 'rime/src/once.rs' -/
@[rust_loop]
def _root_.rime.once.shift_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (w : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, w1) => once.shift_loop.body bits iter1 w1)
    (iter, w)

/-- [rime::once::shift]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.shift
  (bits : Std.U32) (w : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len w
  let i1 ← 256#usize * i
  once.shift_loop { start := 0#usize, «end» := i1 } bits w

/-- [rime::once::{rime::session::Signer}::token]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.token
  (self : session.Signer) (hd : Array Std.U8 64#usize)
  (salt : Array Std.U8 32#usize) (s : Std.U16) :
  Result (Array Std.U8 64#usize)
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 116#u8, 111#u8, 107#u8, 101#u8, 110#u8 ]))
  let f ← frame.h self.g.row s1
  let s2 ← lift (Array.to_slice self.g.gid)
  let f1 ← frame.Framed.part f s2
  let f2 ← frame.Framed.word f1 self.share.i
  let s3 ← lift (Array.to_slice hd)
  let f3 ← frame.Framed.part f2 s3
  let s4 ← lift (Array.to_slice salt)
  let f4 ← frame.Framed.part f3 s4
  let f5 ← frame.Framed.word f4 s
  frame.Framed.public 64#usize f5

/-- [rime::once::{rime::session::Signer}::draw]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.draw
  (self : session.Signer) (tk : Array Std.U8 64#usize) (index : Std.Usize)
  (shape : gauss.Shape) :
  Result ((wipe.Wiped arith.Pair) × Bool)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
  let f ← frame.h self.g.row s
  let s1 ← lift (Array.to_slice tk)
  let f1 ← frame.Framed.part f s1
  let i ← lift (UScalar.cast .U16 index)
  let f2 ← frame.Framed.word f1 i
  let label ← frame.Framed.public 64#usize f2
  let a := self.share.key
  sample.gaussian self.g.row.level shape a frame.NONCE label

/-- [rime::once::{rime::session::Signer}::put_image]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.put_image
  (self : session.Signer) (x : arith.Pair) (low : Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let w ← arith.image self.g.a x
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
  let s1 ← once.shift low s
  let v := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref v
  let i ← 23#u32 - low
  pack.put out s2 i

/-- [rime::once::{rime::session::Signer}::put_nonce]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.put_nonce
  (self : session.Signer) (k : Std.Usize) (x : once.Token)
  (out : alloc.vec.Vec Std.U8) :
  Result (Bool × once.Token × (alloc.vec.Vec Std.U8))
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
      self.g.nonce 0#usize
  let (core1, one) ← once.Signer.draw self x.tk k s
  let i ← 4096#usize + k
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
      self.g.wide 0#usize
  let (sum, two) ← once.Signer.draw self x.tk i s1
  let s2 := alloc.vec.Vec.deref core1.one
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum.one)
  let s4 ← arith.add_times 1#i32 s2 s3
  let s5 := alloc.vec.Vec.deref core1.two
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sum.two)
  let s7 ← arith.add_times 1#i32 s5 s6
  let v := deref_mut_back s4
  let v1 := deref_mut_back1 s7
  let out1 ← once.Signer.put_image self { one := v, two := v1 } 13#u32 out
  let v2 := x.sums
  let s8 := alloc.vec.Vec.deref v
  let v3 ←
    alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
      core.clone.CloneI32) v2 s8
  let v4 ← alloc.vec.Vec.push x.cores core1
  ok (one && two, { x with cores := v4, sums := v3 }, out1)

/-- [rime::once::{rime::session::Signer}::put_column]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.put_column
  (self : session.Signer) (a : Std.Usize) (x : once.Token)
  (out : alloc.vec.Vec Std.U8) :
  Result (Bool × once.Token × (alloc.vec.Vec Std.U8))
  := do
  let i ← 8193#usize + a
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
      self.g.wide 1#usize
  let (column, good) ← once.Signer.draw self x.tk i s
  let out1 ← once.Signer.put_image self column 5#u32 out
  let s1 := alloc.vec.Vec.deref column.one
  let v := x.columns
  let v1 ← content.put_transforms s1 v
  ok (good, { x with columns := v1 }, out1)

/-- [rime::once::{rime::session::Signer}::put_draws]: loop body 0:
    Source: 'rime/src/once.rs' -/
@[rust_loop_body]
def _root_.rime.once.Signer.put_draws_loop0.body
  (s : params.Suite) (b : Bool) (b1 : Bool) (l : params.Level) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (s3 : share.Share) (w : wipe.Wiped (Array Std.U8 32#usize))
  (a9 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : once.Token) (out : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × once.Token ×
    (alloc.vec.Vec Std.U8) × Bool) (once.Token × (alloc.vec.Vec Std.U8) ×
    Bool))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (x, out, good))
  | some k =>
    let (b2, x1, out1) ←
      once.Signer.put_nonce
        {
          g :=
            {
              row :=
                {
                  suite := s,
                  bound := b,
                  wanted := b1,
                  level := l,
                  t := i,
                  n := i1,
                  piece := a,
                  attempts := i2,
                  hidden := i3,
                  tilt := i4,
                  off := i5,
                  filter := i6,
                  d := i7,
                  places := v,
                  estimate := a1,
                  wide := a2,
                  bases := v1,
                  modes := a3,
                  shape := a4
                },
              pid := a5,
              gid := a6,
              sid := a7,
              ids := v2,
              a := m,
              images := v3,
              pk := v4,
              set := s1,
              «public» := o,
              tr := a8,
              steer := t,
              piece := s2,
              nonce := v5,
              trials := v6,
              blur := v7,
              wide := v8
            },
          share := s3,
          seed := w,
          mac := a9
        } k x out
    let good1 ← core.hint.black_box (good && b2)
    ok (cont (iter1, x1, out1, good1))

/-- [rime::once::{rime::session::Signer}::put_draws]: loop 0:
    Source: 'rime/src/once.rs' -/
@[rust_loop]
def _root_.rime.once.Signer.put_draws_loop0
  (iter : core.ops.range.Range Std.Usize) (s : params.Suite) (b : Bool)
  (b1 : Bool) (l : params.Level) (i : Std.U16) (i1 : Std.U16)
  (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64) (i4 : Std.I64)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64) (v : alloc.vec.Vec params.Place)
  (a1 : Array Std.I64 7#usize) (a2 : Array Std.U64 4#usize)
  (v1 : alloc.vec.Vec Std.U8) (a3 : Array Std.Usize 2#usize)
  (a4 : Array Std.I64 5#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (s3 : share.Share) (w : wipe.Wiped (Array Std.U8 32#usize))
  (a9 : Array Std.U8 64#usize) (x : once.Token) (out : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result (once.Token × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, x1, out1, good1) => once.Signer.put_draws_loop0.body s b b1 l
      i i1 a i2 i3 i4 i5 i6 i7 v a1 a2 v1 a3 a4 a5 a6 a7 v2 m v3 v4 s1 o a8 t
      s2 v5 v6 v7 v8 s3 w a9 iter1 x1 out1 good1)
    (iter, x, out, good)

/-- [rime::once::{rime::session::Signer}::put_draws]: loop body 1:
    Source: 'rime/src/once.rs' -/
@[rust_loop_body]
def _root_.rime.once.Signer.put_draws_loop1.body
  (s : params.Suite) (b : Bool) (b1 : Bool) (l : params.Level) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (s3 : share.Share) (w : wipe.Wiped (Array Std.U8 32#usize))
  (a9 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : once.Token) (out : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × once.Token ×
    (alloc.vec.Vec Std.U8) × Bool) (Bool × once.Token × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (good, x, out))
  | some a10 =>
    let (b2, x1, out1) ←
      once.Signer.put_column
        {
          g :=
            {
              row :=
                {
                  suite := s,
                  bound := b,
                  wanted := b1,
                  level := l,
                  t := i,
                  n := i1,
                  piece := a,
                  attempts := i2,
                  hidden := i3,
                  tilt := i4,
                  off := i5,
                  filter := i6,
                  d := i7,
                  places := v,
                  estimate := a1,
                  wide := a2,
                  bases := v1,
                  modes := a3,
                  shape := a4
                },
              pid := a5,
              gid := a6,
              sid := a7,
              ids := v2,
              a := m,
              images := v3,
              pk := v4,
              set := s1,
              «public» := o,
              tr := a8,
              steer := t,
              piece := s2,
              nonce := v5,
              trials := v6,
              blur := v7,
              wide := v8
            },
          share := s3,
          seed := w,
          mac := a9
        } a10 x out
    let good1 ← core.hint.black_box (good && b2)
    ok (cont (iter1, x1, out1, good1))

/-- [rime::once::{rime::session::Signer}::put_draws]: loop 1:
    Source: 'rime/src/once.rs' -/
@[rust_loop]
def _root_.rime.once.Signer.put_draws_loop1
  (iter : core.ops.range.Range Std.Usize) (s : params.Suite) (b : Bool)
  (b1 : Bool) (l : params.Level) (i : Std.U16) (i1 : Std.U16)
  (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64) (i4 : Std.I64)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64) (v : alloc.vec.Vec params.Place)
  (a1 : Array Std.I64 7#usize) (a2 : Array Std.U64 4#usize)
  (v1 : alloc.vec.Vec Std.U8) (a3 : Array Std.Usize 2#usize)
  (a4 : Array Std.I64 5#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (s3 : share.Share) (w : wipe.Wiped (Array Std.U8 32#usize))
  (a9 : Array Std.U8 64#usize) (x : once.Token) (out : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result (Bool × once.Token × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, x1, out1, good1) => once.Signer.put_draws_loop1.body s b b1 l
      i i1 a i2 i3 i4 i5 i6 i7 v a1 a2 v1 a3 a4 a5 a6 a7 v2 m v3 v4 s1 o a8 t
      s2 v5 v6 v7 v8 s3 w a9 iter1 x1 out1 good1)
    (iter, x, out, good)

/-- [rime::once::{rime::session::Signer}::put_draws]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.put_draws
  (self : session.Signer) (x : once.Token) (out : alloc.vec.Vec Std.U8) :
  Result (Bool × once.Token × (alloc.vec.Vec Std.U8))
  := do
  let (x1, out1, good) ←
    once.Signer.put_draws_loop0
      { start := 0#usize, «end» := self.g.row.attempts } self.g.row.suite
      self.g.row.bound self.g.row.wanted self.g.row.level self.g.row.t
      self.g.row.n self.g.row.piece self.g.row.attempts self.g.row.hidden
      self.g.row.tilt self.g.row.off self.g.row.filter self.g.row.d
      self.g.row.places self.g.row.estimate self.g.row.wide self.g.row.bases
      self.g.row.modes self.g.row.shape self.g.pid self.g.gid self.g.sid
      self.g.ids self.g.a self.g.images self.g.pk self.g.set self.g.public
      self.g.tr self.g.steer self.g.piece self.g.nonce self.g.trials
      self.g.blur self.g.wide self.share self.seed self.mac x out true
  let i := alloc.vec.Vec.len self.g.row.bases
  once.Signer.put_draws_loop1 { start := 0#usize, «end» := i } self.g.row.suite
    self.g.row.bound self.g.row.wanted self.g.row.level self.g.row.t
    self.g.row.n self.g.row.piece self.g.row.attempts self.g.row.hidden
    self.g.row.tilt self.g.row.off self.g.row.filter self.g.row.d
    self.g.row.places self.g.row.estimate self.g.row.wide self.g.row.bases
    self.g.row.modes self.g.row.shape self.g.pid self.g.gid self.g.sid
    self.g.ids self.g.a self.g.images self.g.pk self.g.set self.g.public
    self.g.tr self.g.steer self.g.piece self.g.nonce self.g.trials self.g.blur
    self.g.wide self.share self.seed self.mac x1 out1 good

/-- [rime::once::{rime::session::Signer}::commit_once]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.commit_once
  (self : session.Signer) (o : session.Offer) (request : Slice Std.U8)
  (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (once.Drawn × session.Offer × (alloc.vec.Vec
    Std.U8)) Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 64#usize r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pack.Reader.array 32#usize r2 request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pack.Reader.word r4 request
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r7 ← pack.Reader.done r6 request
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let b ← sets.quorum self.g.row.t self.g.row.n val2 self.share.i
          if b
          then
            let s ← lift (Array.to_slice val)
            let s1 ← lift (Array.to_slice o.hd)
            let b1 ← wipe.same s s1
            if b1
            then
              let b2 ← session.Signer.owns self o.owner
              if b2
              then
                let b3 ← alloc.vec.Vec.is_empty Global self.g.row.bases
                if b3
                then ok (core.result.Result.Err Abort.Refused)
                else
                  if self.g.row.bound
                  then ok (core.result.Result.Err Abort.Refused)
                  else
                    let tk ← once.Signer.token self val val1 val2
                    let i ← self.g.row.level.l * self.g.row.attempts
                    let v :=
                      alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) i
                    let sums ←
                      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 256#usize
                        (zeroize.Zeroize.Blanket
                        I32.Insts.ZeroizeDefaultIsZeroes))) v
                    let i1 := alloc.vec.Vec.len self.g.row.bases
                    let i2 ← self.g.row.level.l * i1
                    let v1 :=
                      alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) i2
                    let columns ←
                      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 256#usize
                        (zeroize.Zeroize.Blanket
                        I32.Insts.ZeroizeDefaultIsZeroes))) v1
                    let a := self.share.key
                    let w ← hash.f a frame.TAG 3#u32 1#usize tk
                    let a1 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
                        136#usize)) w 0#usize
                    let s2 ← lift (Array.to_slice a1)
                    let sd ← wipe.cut 48#usize s2 0#usize
                    let cm := Array.repeat 64#usize 0#u8
                    let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut cm)
                    let s4 ←
                      core.array.Array.index (core.ops.index.IndexSlice
                        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) sd
                        ()
                    let w1 ← content.opened self.g self.share.i s4
                    let s5 ←
                      core.array.Array.index (core.ops.index.IndexSlice
                        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
                        w1 { «end» := 64#usize }
                    let s6 ←
                      core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s5
                    let i3 ← content.total_len self.g.row
                    let i4 ← 128#usize + i3
                    let v2 := alloc.vec.Vec.with_capacity Std.U8 i4
                    let out ←
                      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) v2
                    let cm1 := to_slice_mut_back s6
                    let s7 ← lift (Array.to_slice cm1)
                    let v3 ←
                      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s7
                    let (b4, x, v4) ←
                      once.Signer.put_draws self
                        {
                          owner := o.owner,
                          hd := val,
                          tk,
                          s := val2,
                          cores := (alloc.vec.Vec.new (wipe.Wiped arith.Pair)),
                          sums,
                          columns
                        } v3
                    let b5 ← ct.open core.core.marker.CopyBool b4
                    if b5
                    then
                      let (next, handle) ← session.Signer.offer self fresh
                      let s8 := alloc.vec.Vec.deref v4
                      let s9 := alloc.vec.Vec.deref handle
                      let v5 ← pack.join s8 s9
                      ok (core.result.Result.Ok ({ x, sd := sd, cm := cm1 },
                        next, v5))
                    else ok (core.result.Result.Err Abort.Nobody)
              else ok (core.result.Result.Err Abort.Refused)
            else ok (core.result.Result.Err Abort.Refused)
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (once.Drawn × session.Offer × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (once.Drawn × session.Offer × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (once.Drawn × session.Offer × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (once.Drawn × session.Offer × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [rime::once::{rime::session::Signer}::bind]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.bind
  (self : session.Signer) (d : once.Drawn) (request : Slice Std.U8) :
  Result (core.result.Result (once.Bound × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 64#usize r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.convert.num.FromUsizeU16.from self.g.row.t)
    let i1 ← 64#usize * i
    let i2 ← content.total_len self.g.row
    let i3 ← i1 + i2
    let (r3, r4) ← pack.Reader.take r2 request i3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pack.Reader.done r4 request
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i4 ← sets.place d.x.s self.share.i
        let «at» ← 64#usize * i4
        let b ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val d.x.hd
        if b
        then ok (core.result.Result.Err Abort.Refused)
        else
          let b1 ← session.Signer.owns self d.x.owner
          if b1
          then
            let f ← params.Row.form self.g.row
            let b2 ←
              core.cmp.PartialEq.ne.trait_default
                params.Form.Insts.CoreCmpPartialEqForm f params.Form.Stamped
            if b2
            then ok (core.result.Result.Err Abort.Refused)
            else
              let i5 ← «at» + 64#usize
              let s ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                  Std.U8) val1 { start := «at», «end» := i5 }
              let s1 ← lift (Array.to_slice d.cm)
              let b3 ← wipe.same s s1
              if b3
              then
                let a := d.sd
                let s2 ← lift (Array.to_slice a)
                let sd ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
                ok (core.result.Result.Ok ({ x := d.x, listed := val1 }, sd))
              else ok (core.result.Result.Err Abort.Coordinator)
          else ok (core.result.Result.Err Abort.Refused)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (once.Bound × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (once.Bound × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (once.Bound × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime::once::{rime::session::Signer}::digest]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.digest
  (self : session.Signer) (b : once.Bound) (sds : Slice Std.U8) :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let s := alloc.vec.Vec.deref b.listed
  let (dg, failed) ← content.opened_batch self.g b.x.s s sds
  if failed = 0#u16
  then ok (core.result.Result.Ok dg)
  else ok (core.result.Result.Err Abort.Coordinator)

/-- [rime::once::{rime::session::Signer}::ask]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.ask
  (self : session.Signer) (b : once.Bound) (request : Slice Std.U8) :
  Result (core.result.Result once.Asked Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 64#usize r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.convert.num.FromUsizeU16.from self.g.row.t)
    let i1 ← 48#usize * i
    let (r3, r4) ← pack.Reader.take r2 request i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pack.Reader.word r4 request
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← pack.Reader.byte r6 request
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let len ← lift (core.convert.num.FromUsizeU8.from val3)
          let (r9, r10) ← pack.Reader.take r8 request len
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let (r11, _) ← pack.Reader.rest r10 request
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let i2 ← content.CONTEXT
              if len > i2
              then ok (core.result.Result.Err Abort.Malformed)
              else
                let b1 ←
                  core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                    val b.x.hd
                if b1
                then ok (core.result.Result.Err Abort.Refused)
                else
                  let b2 ← session.Signer.owns self b.x.owner
                  if b2
                  then
                    let s := alloc.vec.Vec.deref val1
                    let r12 ← once.Signer.digest self b s
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue val6 =>
                      let s1 := alloc.vec.Vec.deref val4
                      let s2 := alloc.vec.Vec.deref val5
                      let c ← content.stamped self.g val6 val2 s1 s2
                      if c.passes
                      then
                        ok (core.result.Result.Ok
                          { b, c, ctx := val4, msg := val5 })
                      else ok (core.result.Result.Err Abort.Refused)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        once.Asked (core.convert.FromSame Abort) residual
                  else ok (core.result.Result.Err Abort.Refused)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                once.Asked (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              once.Asked (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            once.Asked (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          once.Asked (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        once.Asked (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      once.Asked (core.convert.FromSame Abort) residual

/-- [rime::once::{rime::session::Signer}::ask_plain]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.ask_plain
  (self : session.Signer) (d : once.Drawn) (request : Slice Std.U8) :
  Result (core.result.Result once.Asked Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 64#usize r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.convert.num.FromUsizeU16.from self.g.row.t)
    let i1 ← 64#usize * i
    let i2 ← content.total_len self.g.row
    let i3 ← i1 + i2
    let (r3, r4) ← pack.Reader.take r2 request i3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pack.Reader.take r4 request 32#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← pack.Reader.byte r6 request
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let len ← lift (core.convert.num.FromUsizeU8.from val3)
          let (r9, r10) ← pack.Reader.take r8 request len
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let (r11, _) ← pack.Reader.rest r10 request
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let i4 ← sets.place d.x.s self.share.i
              let «at» ← 64#usize * i4
              let b ←
                core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val
                  d.x.hd
              if b
              then ok (core.result.Result.Err Abort.Refused)
              else
                let b1 ← session.Signer.owns self d.x.owner
                if b1
                then
                  let f ← params.Row.form self.g.row
                  let b2 ←
                    core.cmp.PartialEq.ne.trait_default
                      params.Form.Insts.CoreCmpPartialEqForm f
                      params.Form.Plain
                  if b2
                  then ok (core.result.Result.Err Abort.Refused)
                  else
                    let i5 ← «at» + 64#usize
                    let s ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        val1 { start := «at», «end» := i5 }
                    let s1 ← lift (Array.to_slice d.cm)
                    let b3 ← wipe.same s s1
                    if b3
                    then
                      let s2 := alloc.vec.Vec.deref val4
                      let s3 := alloc.vec.Vec.deref val5
                      let mu ← group.Group.mu self.g s2 s3
                      let s4 := alloc.vec.Vec.deref val1
                      let s5 ← lift (Array.to_slice mu)
                      let a ← content.batch_digest self.g d.x.s s4 s5
                      let s6 := alloc.vec.Vec.deref val2
                      let c ← content.plain self.g a s6 mu
                      if c.passes
                      then
                        ok (core.result.Result.Ok
                          {
                            b := { x := d.x, listed := val1 },
                            c,
                            ctx := val4,
                            msg := val5
                          })
                      else ok (core.result.Result.Err Abort.Refused)
                    else ok (core.result.Result.Err Abort.Coordinator)
                else ok (core.result.Result.Err Abort.Refused)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                once.Asked (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              once.Asked (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            once.Asked (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          once.Asked (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        once.Asked (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      once.Asked (core.convert.FromSame Abort) residual

/-- [rime::once::{rime::session::Signer}::stays]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.stays
  (self : session.Signer) (tk : Array Std.U8 64#usize) : Result Std.U8 := do
  let a := self.share.key
  let b ← hash.f a frame.TAG 2#u32 1#usize tk
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      136#usize)) b 0#usize
  let i ← Array.index_usize a1 0#usize
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      136#usize)) b 0#usize
  let i1 ← Array.index_usize a2 1#usize
  let i2 ← lift (i1 &&& 15#u8)
  let i3 ← lift (i ||| i2)
  let x ← lift (core.convert.num.FromU32U8.from i3)
  let i4 ← core.num.U32.wrapping_neg x
  let i5 ← core.hint.black_box i4
  let i6 ← i5 >>> 31#i32
  ok (UScalar.cast .U8 i6)

/-- [rime::once::{rime::session::Signer}::core_bits]: loop body 0:
    Source: 'rime/src/once.rs' -/
@[rust_loop_body]
def _root_.rime.once.Signer.core_bits_loop.body
  (self : session.Signer) (x : once.Token) (share1 : arith.Pair)
  (lb : Array Std.U8 64#usize) (picks : Slice (Option steer.Pick))
  (stays : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bits : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some k =>
    let o1 ← Slice.index_usize picks k
    match o1 with
    | none => ok (cont (iter1, bits))
    | some p =>
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
          arith.Pair)) x.cores k
      let i ← session.Signer.accept self share1 x.tk lb k p w
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          bits k
      let i1 ← lift (stays &&& i)
      let v := index_mut_back i1
      ok (cont (iter1, v))

/-- [rime::once::{rime::session::Signer}::core_bits]: loop 0:
    Source: 'rime/src/once.rs' -/
@[rust_loop]
def _root_.rime.once.Signer.core_bits_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Signer)
  (x : once.Token) (share1 : arith.Pair) (lb : Array Std.U8 64#usize)
  (picks : Slice (Option steer.Pick)) (stays : Std.U8)
  (bits : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, bits1) => once.Signer.core_bits_loop.body self x share1 lb
      picks stays iter1 bits1)
    (iter, bits)

/-- [rime::once::{rime::session::Signer}::core_bits]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.core_bits
  (self : session.Signer) (x : once.Token) (share1 : arith.Pair)
  (lb : Array Std.U8 64#usize) (picks : Slice (Option steer.Pick))
  (stays : Std.U8) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len picks
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let bits ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len picks
  once.Signer.core_bits_loop { start := 0#usize, «end» := i1 } self x share1 lb
    picks stays bits

/-- [rime::once::{rime::session::Signer}::mixed]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.mixed
  (self : session.Signer) (a : once.Asked) (k : Std.Usize) :
  Result (wipe.Wiped arith.Pair)
  := do
  let m := alloc.vec.Vec.len self.g.row.bases
  let v :=
    alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) self.g.row.level.l
  let y ←
    wipe.Wiped.new arith.Pair.Insts.ZeroizeZeroize
      { one := v, two := (alloc.vec.Vec.new (Array Std.I32 256#usize)) }
  let i ← m * k
  let i1 ← k + 1#usize
  let i2 ← m * i1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.I16 256#usize)) a.c.digits { start := i, «end» := i2 }
  let v1 := a.b.x.columns
  let s1 := alloc.vec.Vec.deref v1
  let w ← content.mix s s1 self.g.row.level.l
  let s2 := alloc.vec.Vec.deref w
  let v2 ←
    alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
      core.clone.CloneI32) y.one s2
  let v3 := a.b.x.sums
  let i3 ← self.g.row.level.l * k
  let i4 ← k + 1#usize
  let i5 ← self.g.row.level.l * i4
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.I32 256#usize)) v3 { start := i3, «end» := i5 }
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
  let s5 ← arith.add_times 1#i32 s3 s4
  let v4 := deref_mut_back s5
  ok { y with one := v4 }

/-- [rime::once::{rime::session::Signer}::put_response]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.put_response
  (self : session.Signer) (a : once.Asked) (share1 : arith.Pair)
  (lb : Array Std.U8 64#usize) (k : Std.Usize) (pick : Option steer.Pick)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match pick with
  | none => ok out
  | some p =>
    let w ← once.Signer.mixed self a k
    session.Signer.respond self share1 a.b.x.s lb k p.c w out

/-- [rime::once::{rime::session::Signer}::sign_once]: loop body 0:
    Source: 'rime/src/once.rs' -/
@[rust_loop_body]
def _root_.rime.once.Signer.sign_once_loop.body
  (row : params.Row) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v2 : alloc.vec.Vec Std.U8) (s : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a3 : Array Std.U8 64#usize)
  (t : steer.Table) (s1 : gauss.Shape) (v3 : alloc.vec.Vec gauss.Shape)
  (v4 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v5 : alloc.vec.Vec gauss.Shape) (v6 : alloc.vec.Vec gauss.Shape)
  (s2 : share.Share) (w : wipe.Wiped (Array Std.U8 32#usize))
  (a4 : Array Std.U8 64#usize) (o1 : session.Owner)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize) (i : Std.U16)
  (v7 : alloc.vec.Vec (wipe.Wiped arith.Pair))
  (w1 : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w2 : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v8 : alloc.vec.Vec Std.U8) (a7 : Array Std.U8 64#usize)
  (v9 : alloc.vec.Vec Std.U8) (v10 : alloc.vec.Vec Std.U8)
  (a8 : Array Std.U8 64#usize) (a9 : Array Std.U8 64#usize)
  (v11 : alloc.vec.Vec (Array Std.I16 256#usize)) (b : Bool)
  (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8)
  (picks : alloc.vec.Vec (Option steer.Pick)) (lb : Array Std.U8 64#usize)
  (p : arith.Pair) (v14 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some k =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v14 k
    if i1 = 1#u8
    then
      let o3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          steer.Pick)) picks k
      let out1 ←
        once.Signer.put_response
          {
            g :=
              {
                row,
                pid := a,
                gid := a1,
                sid := a2,
                ids := v,
                a := m,
                images := v1,
                pk := v2,
                set := s,
                «public» := o,
                tr := a3,
                steer := t,
                piece := s1,
                nonce := v3,
                trials := v4,
                blur := v5,
                wide := v6
              },
            share := s2,
            seed := w,
            mac := a4
          }
          {
            b :=
              {
                x :=
                  {
                    owner := o1,
                    hd := a5,
                    tk := a6,
                    s := i,
                    cores := v7,
                    sums := w1,
                    columns := w2
                  },
                listed := v8
              },
            c :=
              {
                dg := a7,
                key := v9,
                stamp := v10,
                mu := a8,
                ssid := a9,
                digits := v11,
                passes := b
              },
            ctx := v12,
            msg := v13
          } p lb k o3 out
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime::once::{rime::session::Signer}::sign_once]: loop 0:
    Source: 'rime/src/once.rs' -/
@[rust_loop]
def _root_.rime.once.Signer.sign_once_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v2 : alloc.vec.Vec Std.U8) (s : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a3 : Array Std.U8 64#usize)
  (t : steer.Table) (s1 : gauss.Shape) (v3 : alloc.vec.Vec gauss.Shape)
  (v4 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v5 : alloc.vec.Vec gauss.Shape) (v6 : alloc.vec.Vec gauss.Shape)
  (s2 : share.Share) (w : wipe.Wiped (Array Std.U8 32#usize))
  (a4 : Array Std.U8 64#usize) (o1 : session.Owner)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize) (i : Std.U16)
  (v7 : alloc.vec.Vec (wipe.Wiped arith.Pair))
  (w1 : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w2 : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v8 : alloc.vec.Vec Std.U8) (a7 : Array Std.U8 64#usize)
  (v9 : alloc.vec.Vec Std.U8) (v10 : alloc.vec.Vec Std.U8)
  (a8 : Array Std.U8 64#usize) (a9 : Array Std.U8 64#usize)
  (v11 : alloc.vec.Vec (Array Std.I16 256#usize)) (b : Bool)
  (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8)
  (picks : alloc.vec.Vec (Option steer.Pick)) (lb : Array Std.U8 64#usize)
  (p : arith.Pair) (v14 : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => once.Signer.sign_once_loop.body row a a1 a2 v m v1 v2
      s o a3 t s1 v3 v4 v5 v6 s2 w a4 o1 a5 a6 i v7 w1 w2 v8 a7 v9 v10 a8 a9
      v11 b v12 v13 picks lb p v14 iter1 out1)
    (iter, out)

/-- [rime::once::{rime::session::Signer}::sign_once]:
    Source: 'rime/src/once.rs' -/
def _root_.rime.once.Signer.sign_once
  (self : session.Signer) (a : once.Asked) (gid : Array Std.U8 64#usize)
  (signers : Std.U16) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let b ← session.Signer.serves self gid a.b.x.owner
  if b
  then
    let s := alloc.vec.Vec.deref a.ctx
    let s1 := alloc.vec.Vec.deref a.msg
    let b1 ← session.approves signers ctx msg a.b.x.s s s1
    if b1
    then
      let i ← lift (core.convert.num.FromUsizeU16.from self.g.row.t)
      let i1 ← 64#usize * i
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) a.b.listed { start := i1 }
      let picks ← content.picks self.g s2 a.c
      let s3 := alloc.vec.Vec.deref picks
      let lb ← session.challenges self.g a.c.ssid s3
      let share1 ← share.Share.scaled self.share self.g.row a.b.x.s
      let s4 := alloc.vec.Vec.deref picks
      let i2 ← once.Signer.stays self a.b.x.tk
      let bits ← once.Signer.core_bits self a.b.x share1 lb s4 i2
      let s5 := alloc.vec.Vec.deref bits
      ct.open_slice core.marker.CopyU8 s5
      let i3 ← core.num.Usize.div_ceil self.g.row.attempts 8#usize
      let i4 ← params.Row.response_len self.g.row
      let i5 ← i4 * self.g.row.attempts
      let i6 ← i3 + i5
      let out := alloc.vec.Vec.with_capacity Std.U8 i6
      let s6 := alloc.vec.Vec.deref bits
      let v ← pack.put_codes s6 1#usize
      let s7 := alloc.vec.Vec.deref v
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s7
      let out2 ←
        once.Signer.sign_once_loop
          { start := 0#usize, «end» := self.g.row.attempts } self.g.row
          self.g.pid self.g.gid self.g.sid self.g.ids self.g.a self.g.images
          self.g.pk self.g.set self.g.public self.g.tr self.g.steer
          self.g.piece self.g.nonce self.g.trials self.g.blur self.g.wide
          self.share self.seed self.mac a.b.x.owner a.b.x.hd a.b.x.tk 
          a.b.x.s a.b.x.cores a.b.x.sums a.b.x.columns a.b.listed a.c.dg
          a.c.key a.c.stamp a.c.mu a.c.ssid a.c.digits a.c.passes a.ctx 
          a.msg picks lb share1 bits out1
      ok (core.result.Result.Ok out2)
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

end rime
