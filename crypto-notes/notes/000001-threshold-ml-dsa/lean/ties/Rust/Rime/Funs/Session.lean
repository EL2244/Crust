-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Accept
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Fips
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Gate
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Sample
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Share
import Rust.Rime.Funs.Steer
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::session::{rime::session::Signer}::recover]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.recover
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (data : Slice Std.U8) :
  Result (core.result.Result session.Signer Abort)
  := do
  let r ← group.holds description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← share.recover seed data
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (g, share1, mac) := val
      let s ← lift (Array.to_slice seed)
      let w ← wipe.cut 32#usize s 0#usize
      ok (core.result.Result.Ok { g, share := share1, seed := w, mac })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Signer (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      session.Signer (core.convert.FromSame Abort) residual

/-- [rime::session::opened]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.opened
  (g : group.Group) (j : Std.U16) (sd : Slice Std.U8) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8 ]))
  let f ← frame.h g.row s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 j
  let f3 ← frame.Framed.part f2 sd
  let i ← params.Row.part_len g.row
  let i1 ← i * g.row.attempts
  let i2 ← 64#usize + i1
  frame.Framed.stream f3 i2

/-- [rime::session::some]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.some_loop.body
  (picks : Slice (Option steer.Pick)) (iter : core.ops.range.Range Std.Usize)
  (any : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some k =>
    let o1 ← Slice.index_usize picks k
    let b := core.option.Option.is_some o1
    ok (cont (iter1, any || b))

/-- [rime::session::some]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.some_loop
  (iter : core.ops.range.Range Std.Usize) (picks : Slice (Option steer.Pick))
  (any : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, any1) => session.some_loop.body picks iter1 any1)
    (iter, any)

/-- [rime::session::some]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.some (picks : Slice (Option steer.Pick)) : Result Bool := do
  let i := Slice.len picks
  session.some_loop { start := 0#usize, «end» := i } picks false

/-- [rime::session::open_value]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.open_value (row : params.Row) (x : Std.I32) : Result Std.I32 := do
  let i ← lift (IScalar.hcast .U32 x)
  let i1 ← lift (core.convert.num.FromU64U32.from i)
  let i2 ← 2#u64 * i1
  let i3 ← lift (core.convert.num.FromU64U16.from row.t)
  let v ← i2 + i3
  let f ← params.Row.form row
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Open
  let w ←
    if b
    then v <<< 12#i32
    else
      do
      let i4 ← lift (IScalar.hcast .U64 fips.Q)
      let i5 ← v * i4
      i5 >>> 11#i32
  let i4 ← lift (IScalar.hcast .U64 fips.Q)
  let i5 ← w % i4
  ok (UScalar.hcast .I32 i5)

/-- [rime::session::open_poly]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.open_poly_loop.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (p : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← session.open_value row i1
    let a ← Array.update p i i2
    ok (cont (iter1, a))

/-- [rime::session::open_poly]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.open_poly_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, p1) => session.open_poly_loop.body row iter1 p1)
    (iter, p)

/-- [rime::session::open_poly]:
    Source: 'rime/src/session.rs' -/
@[reducible]
def _root_.rime.session.open_poly
  (row : params.Row) (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  session.open_poly_loop { start := 0#usize, «end» := 256#usize } row p

/-- [rime::session::open_all]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.open_all_loop.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let (a, index_mut_back) ← Slice.index_mut_usize x l
    let a1 ← session.open_poly row a
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [rime::session::open_all]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.open_all_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, x1) => session.open_all_loop.body row iter1 x1)
    (iter, x)

/-- [rime::session::open_all]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.open_all
  (row : params.Row) (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len x
  session.open_all_loop { start := 0#usize, «end» := i } row x

/-- [rime::session::unpad]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.unpad_loop.body
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) («at» : Std.Usize)
  (len : Std.Usize) (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some m =>
    let w ← Slice.index_usize pads m
    let i ← «at» + len
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) w
        { start := «at», «end» := i }
    let i1 := Slice.len x
    let pad ← pack.take s bits i1
    let s1 := alloc.vec.Vec.deref pad
    let x1 ← pack.add_wrapped (-1)#i32 s1 bits x
    ok (cont (iter1, x1))

/-- [rime::session::unpad]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.unpad_loop
  (iter : core.ops.range.Range Std.Usize)
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) («at» : Std.Usize)
  (len : Std.Usize) (bits : Std.U32) (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, x1) => session.unpad_loop.body pads «at» len bits iter1 x1)
    (iter, x)

/-- [rime::session::unpad]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.unpad
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) («at» : Std.Usize)
  (len : Std.Usize) (bits : Std.U32) (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len pads
  session.unpad_loop { start := 0#usize, «end» := i } pads «at» len bits x

/-- [rime::session::opened_sum]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.opened_sum
  (g : group.Group) (sum : Slice Std.U8)
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) (k : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let len ← params.Row.part_len g.row
  let bits ← params.Row.bits g.row
  let i ← len * k
  let i1 ← k + 1#usize
  let i2 ← len * i1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) sum { start := i, «end» := i2 }
  let x ← pack.take s bits g.row.level.k
  let i3 ← len * k
  let i4 ← 64#usize + i3
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
  let s2 ← session.unpad pads i4 len bits s1
  let x1 := deref_mut_back s2
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut x1)
  let s4 ← session.open_all g.row s3
  ok (deref_mut_back1 s4)

/-- [rime::session::steer_one]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.steer_one
  (g : group.Group) (mu : Array Std.U8 64#usize) (sum : Slice Std.U8)
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) (k : Std.Usize) :
  Result (Option steer.Pick)
  := do
  let w ← session.opened_sum g sum pads k
  let s := alloc.vec.Vec.deref w
  steer.steer g.row.level g.steer g.row.hidden g.row.filter 8#usize mu s

/-- [rime::session::steer_first]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.steer_first_loop.body
  (g : group.Group) (mu : Array Std.U8 64#usize) (sum : Slice Std.U8)
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option steer.Pick)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option steer.Pick))) (alloc.vec.Vec (Option steer.Pick)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let o1 ← session.steer_one g mu sum pads k
    let out1 ← alloc.vec.Vec.push out o1
    ok (cont (iter1, out1))

/-- [rime::session::steer_first]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.steer_first_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (mu : Array Std.U8 64#usize) (sum : Slice Std.U8)
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec (Option steer.Pick)) :
  Result (alloc.vec.Vec (Option steer.Pick))
  := do
  loop
    (fun (iter1, out1) => session.steer_first_loop.body g mu sum pads iter1
      out1)
    (iter, out)

/-- [rime::session::steer_first]:
    Source: 'rime/src/session.rs' -/
@[reducible]
def _root_.rime.session.steer_first
  (g : group.Group) (mu : Array Std.U8 64#usize) (sum : Slice Std.U8)
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) (count : Std.Usize) :
  Result (alloc.vec.Vec (Option steer.Pick))
  := do
  session.steer_first_loop { start := 0#usize, «end» := count } g mu sum pads
    (alloc.vec.Vec.new (Option steer.Pick))

/-- [rime::session::steer_all]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.steer_all
  (g : group.Group) (mu : Array Std.U8 64#usize) (sum : Slice Std.U8)
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Option steer.Pick))
  := do
  session.steer_first g mu sum pads g.row.attempts

/-- [rime::session::high]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.high (row : params.Row) (w : Std.I32) : Result Std.I32 := do
  let f ← params.Row.form row
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Open
  if b
  then w >>> 13#i32
  else let i ← w >>> 10#i32
       let i1 ← w + i
       i1 >>> 13#i32

/-- [rime::session::high_poly]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.high_poly_loop.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (p : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← session.high row i1
    let a ← Array.update p i i2
    ok (cont (iter1, a))

/-- [rime::session::high_poly]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.high_poly_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, p1) => session.high_poly_loop.body row iter1 p1)
    (iter, p)

/-- [rime::session::high_poly]:
    Source: 'rime/src/session.rs' -/
@[reducible]
def _root_.rime.session.high_poly
  (row : params.Row) (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  session.high_poly_loop { start := 0#usize, «end» := 256#usize } row p

/-- [rime::session::high_all]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.high_all_loop.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (w : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some l =>
    let (a, index_mut_back) ← Slice.index_mut_usize w l
    let a1 ← session.high_poly row a
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [rime::session::high_all]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.high_all_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (w : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, w1) => session.high_all_loop.body row iter1 w1)
    (iter, w)

/-- [rime::session::high_all]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.high_all
  (row : params.Row) (w : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len w
  session.high_all_loop { start := 0#usize, «end» := i } row w

/-- [rime::session::put_highs]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.put_highs
  (g : group.Group) (x : arith.Pair)
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let w ← arith.image g.a x
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
  let s1 ← session.high_all g.row s
  let v := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
    core.clone.CloneI32) out s2

/-- [rime::session::{rime::session::Signer}::owner]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.owner (self : session.Signer) : Result session.Owner := do
  ok { gid := self.g.gid, i := self.share.i }

/-- [rime::session::{rime::session::Signer}::offer]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.offer
  (self : session.Signer) (fresh : Array Std.U8 48#usize) :
  Result (session.Offer × (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 104#u8, 97#u8, 110#u8, 100#u8, 108#u8, 101#u8 ]))
  let f ← frame.h self.g.row s
  let s1 ← lift (Array.to_slice fresh)
  let f1 ← frame.Framed.part f s1
  let hd ← frame.Framed.public 64#usize f1
  let o ← session.Signer.owner self
  let s2 ← lift (Array.to_slice hd)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  ok ({ hd, owner := o }, v)

/-- [rime::session::{rime::session::Signer}::owns]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.owns
  (self : session.Signer) (o : session.Owner) : Result Bool := do
  let s ← lift (Array.to_slice o.gid)
  let s1 ← lift (Array.to_slice self.g.gid)
  let b ← wipe.same s s1
  ok (b && (o.i = self.share.i))

/-- [rime::session::{rime::session::Signer}::accept]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.accept
  (self : session.Signer) (rest : arith.Pair) (tk : Array Std.U8 64#usize)
  (lb : Array Std.U8 64#usize) (k : Std.Usize) (p : steer.Pick)
  (y : arith.Pair) :
  Result Std.U8
  := do
  let w ← arith.times self.g.row.level p.c rest
  let p1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Place)
      self.g.row.places 0#usize
  let i ← accept.energy w
  let e ← accept.exponent self.g.row.d p1.ln_m y w i
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
  let f ← frame.h self.g.row s
  let s1 ← lift (Array.to_slice tk)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice lb)
  let f2 ← frame.Framed.part f1 s2
  let i1 ← lift (UScalar.cast .U16 k)
  let f3 ← frame.Framed.word f2 i1
  let label ← frame.Framed.public 64#usize f3
  let a := self.share.key
  let words ← frame.coins a label 64#usize
  let a1 := Array.repeat 64#usize 0#u64
  let u ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a1
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut u)
  let s4 := alloc.vec.Vec.deref words
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s3 s4
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      64#usize)) self.g.trials 0#usize
  let a3 := to_slice_mut_back s5
  let b ← accept.accept a2 e a3
  ok (core.convert.num.FromU8Bool.from b)

/-- [rime::session::{rime::session::Signer}::mask_with]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.mask_with
  (self : session.Signer) (s : Std.U16) (j : Std.U16)
  (label : Array Std.U8 64#usize) (z : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let b ← sets.has s j
  if (j != self.share.i) && b
  then
    let a ← share.Share.pair self.share j
    let i ← frame.pair_number self.share.i j
    let i1 ← if self.share.i < j
             then ok 1#i32
             else ok (-1)#i32
    sample.add_mask a i label i1 z
  else ok z

/-- [rime::session::{rime::session::Signer}::add_masks]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.Signer.add_masks_loop.body
  (self : session.Signer) (s : Std.U16) (label : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.U16) (z : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done z)
  | some j =>
    let z1 ← session.Signer.mask_with self s j label z
    ok (cont (iter1, z1))

/-- [rime::session::{rime::session::Signer}::add_masks]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.Signer.add_masks_loop
  (iter : core.ops.range.Range Std.U16) (self : session.Signer) (s : Std.U16)
  (label : Array Std.U8 64#usize) (z : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, z1) => session.Signer.add_masks_loop.body self s label iter1
      z1)
    (iter, z)

/-- [rime::session::{rime::session::Signer}::add_masks]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.add_masks
  (self : session.Signer) (s : Std.U16) (n : Std.U16)
  (label : Array Std.U8 64#usize) (z : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i ← n + 1#u16
  session.Signer.add_masks_loop { start := 1#u16, «end» := i } self s label z

/-- [rime::session::{rime::session::Signer}::respond]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.respond
  (self : session.Signer) (share1 : arith.Pair) (s : Std.U16)
  (lb : Array Std.U8 64#usize) (k : Std.Usize) (c : Array Std.I32 256#usize)
  (y : arith.Pair) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ← arith.zeros self.g.row.level.l
  let w ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let s1 := alloc.vec.Vec.deref share1.one
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
  let s3 ← arith.scale c s1 s2
  let s4 := alloc.vec.Vec.deref y.one
  let v1 := deref_mut_back s3
  let s5 := alloc.vec.Vec.deref v1
  let i ← fips.inverse self.g.row.d
  let z ← arith.respond s4 s5 i
  let s6 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 109#u8, 97#u8, 115#u8, 107#u8 ]))
  let f ← frame.h self.g.row s6
  let s7 ← lift (Array.to_slice lb)
  let f1 ← frame.Framed.part f s7
  let i1 ← lift (UScalar.cast .U16 k)
  let f2 ← frame.Framed.word f1 i1
  let label ← frame.Framed.public 64#usize f2
  let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut z)
  let s9 ← session.Signer.add_masks self s self.g.row.n label s8
  let v2 := deref_mut_back1 s9
  let s10 := alloc.vec.Vec.deref v2
  pack.put out s10 23#u32

/-- [rime::session::{rime::session::Signer}::serves]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.serves
  (self : session.Signer) (gid : Array Std.U8 64#usize) (o : session.Owner) :
  Result Bool
  := do
  let s ← lift (Array.to_slice gid)
  let s1 ← lift (Array.to_slice self.g.gid)
  let b ← wipe.same s s1
  let b1 ← session.Signer.owns self o
  ok (b && b1)

/-- [rime::session::approves]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.approves
  (signers : Std.U16) (ctx : Slice Std.U8) (msg : Slice Std.U8) (s : Std.U16)
  (c : Slice Std.U8) (m : Slice Std.U8) :
  Result Bool
  := do
  let b ← wipe.same ctx c
  let b1 ← wipe.same msg m
  ok (((signers = s) && b) && b1)

/-- [rime::session::put_hash]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.put_hash
  (p : Option steer.Pick) (len : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match p with
  | none =>
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
    let s := alloc.vec.Vec.deref v
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  | some p1 =>
    let s := alloc.vec.Vec.deref p1.ctilde
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [rime::session::hashes]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.hashes_loop.body
  (picks : Slice (Option steer.Pick)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let o1 ← Slice.index_usize picks k
    let all1 ← session.put_hash o1 len all
    ok (cont (iter1, all1))

/-- [rime::session::hashes]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.hashes_loop
  (iter : core.ops.range.Range Std.Usize) (picks : Slice (Option steer.Pick))
  (len : Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => session.hashes_loop.body picks len iter1 all1)
    (iter, all)

/-- [rime::session::hashes]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.hashes
  (picks : Slice (Option steer.Pick)) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len picks
  session.hashes_loop { start := 0#usize, «end» := i } picks len
    (alloc.vec.Vec.new Std.U8)

/-- [rime::session::challenges]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.challenges
  (g : group.Group) (ssid : Array Std.U8 64#usize)
  (picks : Slice (Option steer.Pick)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        99#u8, 104#u8, 97#u8, 108#u8, 108#u8, 101#u8, 110#u8, 103#u8, 101#u8,
        115#u8
        ]))
  let f ← frame.h g.row s
  let s1 ← lift (Array.to_slice ssid)
  let f1 ← frame.Framed.part f s1
  let v ← session.hashes picks g.row.level.hash
  let s2 := alloc.vec.Vec.deref v
  let f2 ← frame.Framed.part f1 s2
  frame.Framed.public 64#usize f2

/-- [rime::session::{rime::session::Signer}::names]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.names
  (self : session.Signer) (c : session.Committed) (hd : Array Std.U8 64#usize)
  (signers : Std.U16) :
  Result Bool
  := do
  let s ← lift (Array.to_slice hd)
  let s1 ← lift (Array.to_slice c.hd)
  let b ← wipe.same s s1
  let b1 ← session.Signer.owns self c.owner
  let b2 ← alloc.vec.Vec.is_empty Global c.handles
  ok ((b && b1) && (b2 || (signers = c.s)))

/-- [rime::session::read_pending]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.read_pending
  (row : params.Row) (c : session.Committed) (request : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × session.Pending) Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 64#usize r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pack.Reader.word r2 request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← lift (core.convert.num.FromUsizeU16.from row.t)
      let i1 ← 64#usize * i
      let (r5, r6) ← pack.Reader.take r4 request i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i2 ← params.Row.part_len row
        let i3 ← i2 * row.attempts
        let (r7, r8) ← pack.Reader.take r6 request i3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r9, r10) ← pack.Reader.byte r8 request
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let i4 ← lift (core.convert.num.FromUsizeU8.from val4)
            let (r11, r12) ← pack.Reader.take r10 request i4
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let (r13, _) ← pack.Reader.rest r12 request
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r13
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                ok (core.result.Result.Ok (val,
                  {
                    c,
                    signers := val1,
                    cms := val2,
                    sum := val3,
                    ctx := val5,
                    msg := val6
                  }))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((Array Std.U8 64#usize) × session.Pending)
                  (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((Array Std.U8 64#usize) × session.Pending)
                (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Array Std.U8 64#usize) × session.Pending)
              (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array Std.U8 64#usize) × session.Pending) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 64#usize) × session.Pending) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × session.Pending) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × session.Pending) (core.convert.FromSame Abort)
      residual

/-- [rime::session::{rime::session::Signer}::read_reveal]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.read_reveal
  (self : session.Signer) (c : session.Committed) (request : Slice Std.U8) :
  Result (core.result.Result session.Pending Abort)
  := do
  let r ← session.read_pending self.g.row c request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (hd, q) := val
    let b ← sets.quorum self.g.row.t self.g.row.n q.signers self.share.i
    if b
    then
      let b1 ← session.Signer.names self q.c hd q.signers
      if b1
      then
        let i ← sets.place q.signers self.share.i
        let «at» ← 64#usize * i
        let i1 ← «at» + 64#usize
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) q.cms { start := «at», «end» := i1 }
        let s1 ← lift (Array.to_slice q.c.cm)
        let b2 ← wipe.same s s1
        if b2
        then ok (core.result.Result.Ok q)
        else ok (core.result.Result.Err Abort.Coordinator)
      else ok (core.result.Result.Err Abort.Refused)
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      session.Pending (core.convert.FromSame Abort) residual

/-- [rime::session::{rime::session::Signer}::handle]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.handle
  (self : session.Signer) (r : session.Revealed) :
  Result (Array Std.U8 64#usize)
  := do
  ok r.c.hd

/-- [rime::session::{rime::session::Signer}::pass]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.pass
  (self : session.Signer) («from» : Std.U16) («to» : Std.U16)
  (ssid : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 80#usize))
  := do
  let other ← if «from» = self.share.i
              then ok «to»
              else ok «from»
  let a ← share.Share.pair self.share other
  let i ← lift (core.convert.num.FromU32U16.from «from»)
  let w ← hash.f a frame.TAG i 1#usize ssid
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      136#usize)) w 0#usize
  let s ← lift (Array.to_slice a1)
  wipe.cut 80#usize s 0#usize

/-- [rime::session::{rime::session::Signer}::put_passes]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.Signer.put_passes_loop.body
  (self : session.Signer) (i : Std.U16) (others : Slice Std.U16)
  (ssid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i1 ← Slice.index_usize others m
    let w ← session.Signer.pass self i i1 ssid
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime::session::{rime::session::Signer}::put_passes]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.Signer.put_passes_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Signer) (i : Std.U16)
  (others : Slice Std.U16) (ssid : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.Signer.put_passes_loop.body self i others
      ssid iter1 out1)
    (iter, out)

/-- [rime::session::{rime::session::Signer}::put_passes]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.put_passes
  (self : session.Signer) (i : Std.U16) (others : Slice Std.U16)
  (ssid : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i1 := Slice.len others
  session.Signer.put_passes_loop { start := 0#usize, «end» := i1 } self i
    others ssid out

/-- [rime::session::{rime::session::Signer}::add_gates]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.Signer.add_gates_loop.body
  (self : session.Signer) (i : Std.U16) (others : Slice Std.U16)
  (ssid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (sd : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sd)
  | some m =>
    let i1 ← Slice.index_usize others m
    let w ← session.Signer.pass self i1 i ssid
    let i2 ← gate.PASS - gate.GATE
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) w
        { start := i2 }
    let sd1 ← wipe.xor sd s
    ok (cont (iter1, sd1))

/-- [rime::session::{rime::session::Signer}::add_gates]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.Signer.add_gates_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Signer) (i : Std.U16)
  (others : Slice Std.U16) (ssid : Array Std.U8 64#usize) (sd : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, sd1) => session.Signer.add_gates_loop.body self i others ssid
      iter1 sd1)
    (iter, sd)

/-- [rime::session::{rime::session::Signer}::add_gates]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.add_gates
  (self : session.Signer) (i : Std.U16) (others : Slice Std.U16)
  (ssid : Array Std.U8 64#usize) (sd : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i1 := Slice.len others
  session.Signer.add_gates_loop { start := 0#usize, «end» := i1 } self i others
    ssid sd

/-- [rime::session::{rime::session::Signer}::gate]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.gate
  (self : session.Signer) (signers : Std.U16) (ssid : Array Std.U8 64#usize)
  (value : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let others ← sets.others_in signers self.share.i
  let i := alloc.vec.Vec.len others
  let i1 ← gate.PASS * i
  let i2 ← gate.GATE + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let s := alloc.vec.Vec.deref value
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) value
  let s1 := alloc.vec.Vec.deref others
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
  let s3 ← session.Signer.add_gates self self.share.i s1 ssid s2
  let s4 := alloc.vec.Vec.deref others
  let out2 := deref_mut_back s3
  session.Signer.put_passes self self.share.i s4 ssid out2

/-- [rime::session::{rime::session::Signer}::session_id]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.session_id
  (self : session.Signer) (q : session.Pending) (mu : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        115#u8, 101#u8, 115#u8, 115#u8, 105#u8, 111#u8, 110#u8
        ]))
  let f ← frame.h self.g.row s
  let s1 ← lift (Array.to_slice self.g.gid)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice mu)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 q.signers
  let s3 := alloc.vec.Vec.deref q.cms
  let f4 ← frame.Framed.part f3 s3
  let s4 := alloc.vec.Vec.deref q.sum
  let frame1 ← frame.Framed.part f4 s4
  let b ← alloc.vec.Vec.is_empty Global q.c.handles
  if b
  then frame.Framed.public 64#usize frame1
  else
    let s5 := alloc.vec.Vec.deref q.c.handles
    let f5 ← frame.Framed.part frame1 s5
    frame.Framed.public 64#usize f5

/-- [rime::session::{rime::session::Signer}::reveal]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.reveal
  (self : session.Signer) (q : session.Pending) (gid : Array Std.U8 64#usize)
  (signers : Std.U16) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (session.Revealed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← session.Signer.serves self gid q.c.owner
  if b
  then
    let s := alloc.vec.Vec.deref q.ctx
    let s1 := alloc.vec.Vec.deref q.msg
    let b1 ← session.approves signers ctx msg q.signers s s1
    if b1
    then
      let s2 := alloc.vec.Vec.deref q.ctx
      let s3 := alloc.vec.Vec.deref q.msg
      let mu ← group.Group.mu self.g s2 s3
      let ssid ← session.Signer.session_id self q mu
      let a := q.c.sd
      let s4 ← lift (Array.to_slice a)
      let value ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
      let b2 ← alloc.vec.Vec.is_empty Global q.c.handles
      let value1 ←
        if b2
        then ok value
        else session.Signer.gate self q.signers ssid value
      let s5 := alloc.vec.Vec.deref value1
      ct.open_slice core.marker.CopyU8 s5
      ok (core.result.Result.Ok
        ({ c := q.c, s := q.signers, mu, ssid, cms := q.cms, sum := q.sum },
        value1))
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime::session::{rime::session::Pending}::signers]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Pending.impl.signers
  (self : session.Pending) : Result Std.U16 := do
  ok self.signers

/-- [rime::session::{rime::session::Signer}::answer]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.answer
  (self : session.Signer) (share1 : arith.Pair) (s : Std.U16)
  (lb : Array Std.U8 64#usize) (k : Std.Usize) (p : Option steer.Pick)
  (y : arith.Pair) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match p with
  | none => ok out
  | some p1 => session.Signer.respond self share1 s lb k p1.c y out

/-- [rime::session::{rime::session::Signer}::answers]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.Signer.answers_loop.body
  (self : session.Signer) (share1 : arith.Pair) (s : Std.U16)
  (lb : Array Std.U8 64#usize) (bits : Slice Std.U8)
  (picks : Slice (Option steer.Pick)) (nonces : Slice (wipe.Wiped arith.Pair))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize bits k
    if i = 1#u8
    then
      let o1 ← Slice.index_usize picks k
      let w ← Slice.index_usize nonces k
      let out1 ← session.Signer.answer self share1 s lb k o1 w out
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime::session::{rime::session::Signer}::answers]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.Signer.answers_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Signer)
  (share1 : arith.Pair) (s : Std.U16) (lb : Array Std.U8 64#usize)
  (bits : Slice Std.U8) (picks : Slice (Option steer.Pick))
  (nonces : Slice (wipe.Wiped arith.Pair)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.Signer.answers_loop.body self share1 s lb
      bits picks nonces iter1 out1)
    (iter, out)

/-- [rime::session::{rime::session::Signer}::answers]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.answers
  (self : session.Signer) (share1 : arith.Pair) (s : Std.U16)
  (lb : Array Std.U8 64#usize) (bits : Slice Std.U8)
  (picks : Slice (Option steer.Pick)) (nonces : Slice (wipe.Wiped arith.Pair))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len picks
  session.Signer.answers_loop { start := 0#usize, «end» := i } self share1 s lb
    bits picks nonces out

/-- [rime::session::{rime::session::Signer}::bit]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.bit
  (self : session.Signer) (rest : arith.Pair) (r : session.Revealed)
  (lb : Array Std.U8 64#usize) (k : Std.Usize) (p : Option steer.Pick) :
  Result Std.U8
  := do
  match p with
  | none => ok 0#u8
  | some p1 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        arith.Pair)) r.c.nonces k
    session.Signer.accept self rest r.c.tk lb k p1 w

/-- [rime::session::{rime::session::Signer}::all_bits]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.Signer.all_bits_loop.body
  (self : session.Signer) (rest : arith.Pair) (r : session.Revealed)
  (lb : Array Std.U8 64#usize) (picks : Slice (Option steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (bits : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some k =>
    let o1 ← Slice.index_usize picks k
    let i ← session.Signer.bit self rest r lb k o1
    let bits1 ← alloc.vec.Vec.push bits i
    ok (cont (iter1, bits1))

/-- [rime::session::{rime::session::Signer}::all_bits]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.Signer.all_bits_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Signer)
  (rest : arith.Pair) (r : session.Revealed) (lb : Array Std.U8 64#usize)
  (picks : Slice (Option steer.Pick)) (bits : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bits1) => session.Signer.all_bits_loop.body self rest r lb
      picks iter1 bits1)
    (iter, bits)

/-- [rime::session::{rime::session::Signer}::all_bits]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.all_bits
  (self : session.Signer) (rest : arith.Pair) (r : session.Revealed)
  (lb : Array Std.U8 64#usize) (picks : Slice (Option steer.Pick)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len picks
  session.Signer.all_bits_loop { start := 0#usize, «end» := i } self rest r lb
    picks (alloc.vec.Vec.new Std.U8)

/-- [rime::session::{rime::session::Signer}::bits]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.bits
  (self : session.Signer) (r : session.Revealed) (lb : Array Std.U8 64#usize)
  (picks : Slice (Option steer.Pick)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let rest ← share.Share.rest self.share self.g.row r.s
  let bits ← session.Signer.all_bits self rest r lb picks
  let s := alloc.vec.Vec.deref bits
  ct.open_slice core.marker.CopyU8 s
  ok bits

/-- [rime::session::{rime::session::Signer}::signed]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.signed
  (self : session.Signer) (r : session.Revealed) (lb : Array Std.U8 64#usize)
  (picks : Slice (Option steer.Pick)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let bits ← session.Signer.bits self r lb picks
  let share1 ← share.Share.scaled self.share self.g.row r.s
  let i ← core.num.Usize.div_ceil self.g.row.attempts 8#usize
  let i1 ← params.Row.response_len self.g.row
  let i2 ← i1 * self.g.row.attempts
  let i3 ← i + i2
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let s := alloc.vec.Vec.deref bits
  let v ← pack.put_codes s 1#usize
  let s1 := alloc.vec.Vec.deref v
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 := alloc.vec.Vec.deref bits
  let s3 := alloc.vec.Vec.deref r.c.nonces
  session.Signer.answers self share1 r.s lb s2 picks s3 out1

/-- [rime::session::{rime::session::Signer}::taggers]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.taggers
  (self : session.Signer) (r : session.Revealed) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let b ← alloc.vec.Vec.is_empty Global r.c.handles
  if b
  then ok (alloc.vec.Vec.new Std.U16)
  else sets.others_in r.s self.share.i

/-- [rime::session::{rime::session::Signer}::untagged]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.Signer.untagged_loop.body
  (self : session.Signer) (i : Std.U16) (others : Slice Std.U16)
  (listed : Slice Std.U8) (ssid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some m =>
    let i1 ← 32#usize * m
    let i2 ← 32#usize * m
    let i3 ← i2 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) listed { start := i1, «end» := i3 }
    let i4 ← Slice.index_usize others m
    let w ← session.Signer.pass self i4 i ssid
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) w
        { «end» := 32#usize }
    let holds ← wipe.same s s1
    if (bad = 0#u16) && (¬ holds)
    then let bad1 ← Slice.index_usize others m
         ok (cont (iter1, bad1))
    else ok (cont (iter1, bad))

/-- [rime::session::{rime::session::Signer}::untagged]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.Signer.untagged_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Signer) (i : Std.U16)
  (others : Slice Std.U16) (listed : Slice Std.U8)
  (ssid : Array Std.U8 64#usize) (bad : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, bad1) => session.Signer.untagged_loop.body self i others
      listed ssid iter1 bad1)
    (iter, bad)

/-- [rime::session::{rime::session::Signer}::untagged]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.untagged
  (self : session.Signer) (i : Std.U16) (others : Slice Std.U16)
  (listed : Slice Std.U8) (ssid : Array Std.U8 64#usize) :
  Result Std.U16
  := do
  let i1 := Slice.len others
  session.Signer.untagged_loop { start := 0#usize, «end» := i1 } self i others
    listed ssid 0#u16

/-- [rime::session::unopened]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.unopened (plain : Bool) : Result Abort := do
  if plain
  then ok Abort.Coordinator
  else ok Abort.Nobody

/-- [rime::session::open_seeds]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.open_seeds_loop.body
  (g : group.Group) (members : Slice Std.U16) (sds : Slice Std.U8)
  (cms : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (pads : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) (bad : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (wipe.Wiped (alloc.vec.Vec Std.U8))) × Std.U16) ((alloc.vec.Vec (wipe.Wiped
    (alloc.vec.Vec Std.U8))) × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, bad))
  | some m =>
    let i ← Slice.index_usize members m
    let i1 ← 48#usize * m
    let i2 ← 48#usize * m
    let i3 ← i2 + 48#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sds { start := i1, «end» := i3 }
    let stream ← session.opened g i s
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        stream { «end» := 64#usize }
    let i4 ← 64#usize * m
    let i5 ← 64#usize * m
    let i6 ← i5 + 64#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) cms { start := i4, «end» := i6 }
    let opens ← wipe.same s1 s2
    let bad1 ←
      if (bad = 0#u16) && (¬ opens)
      then Slice.index_usize members m
      else ok bad
    let pads1 ← alloc.vec.Vec.push pads stream
    ok (cont (iter1, pads1, bad1))

/-- [rime::session::open_seeds]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.open_seeds_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (members : Slice Std.U16) (sds : Slice Std.U8) (cms : Slice Std.U8)
  (pads : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) (bad : Std.U16) :
  Result ((alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) × Std.U16)
  := do
  loop
    (fun (iter1, pads1, bad1) => session.open_seeds_loop.body g members sds cms
      iter1 pads1 bad1)
    (iter, pads, bad)

/-- [rime::session::open_seeds]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.open_seeds
  (g : group.Group) (members : Slice Std.U16) (sds : Slice Std.U8)
  (cms : Slice Std.U8) :
  Result ((alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) × Std.U16)
  := do
  let i := Slice.len members
  session.open_seeds_loop { start := 0#usize, «end» := i } g members sds cms
    (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec Std.U8))) 0#u16

/-- [rime::session::read_sign]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.read_sign
  (seeds : Std.Usize) (tags : Std.Usize) (request : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 64#usize r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← 48#usize * seeds
    let (r3, r4) ← pack.Reader.take r2 request i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let sds ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val1
      let i1 ← 32#usize * tags
      let (r5, r6) ← pack.Reader.take r4 request i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r7 ← pack.Reader.done r6 request
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (val, sds, val2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array Std.U8 64#usize) × (wipe.Wiped (alloc.vec.Vec Std.U8)) ×
            (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 64#usize) × (wipe.Wiped (alloc.vec.Vec Std.U8)) ×
          (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × (wipe.Wiped (alloc.vec.Vec Std.U8)) ×
        (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × (wipe.Wiped (alloc.vec.Vec Std.U8)) ×
      (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual

/-- [rime::session::{rime::session::Signer}::pads]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.pads
  (self : session.Signer) (r : session.Revealed) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec
    Std.U8))) Abort)
  := do
  let members ← sets.members r.s
  let others ← session.Signer.taggers self r
  let i := alloc.vec.Vec.len members
  let i1 := alloc.vec.Vec.len others
  let r1 ← session.read_sign i i1 request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (hd, sds, listed) := val
    let s ← lift (Array.to_slice hd)
    let s1 ← lift (Array.to_slice r.c.hd)
    let b ← wipe.same s s1
    let b1 ← session.Signer.owns self r.c.owner
    if b && b1
    then
      let s2 := alloc.vec.Vec.deref members
      let s3 := alloc.vec.Vec.deref sds
      let s4 := alloc.vec.Vec.deref r.cms
      let (pads, bad) ← session.open_seeds self.g s2 s3 s4
      if bad != 0#u16
      then
        let b2 ← alloc.vec.Vec.is_empty Global r.c.handles
        let a ← session.unopened b2
        ok (core.result.Result.Err a)
      else
        let s5 := alloc.vec.Vec.deref others
        let s6 := alloc.vec.Vec.deref listed
        let i2 ← session.Signer.untagged self self.share.i s5 s6 r.ssid
        if i2 = 0#u16
        then ok (core.result.Result.Ok pads)
        else ok (core.result.Result.Err Abort.Nobody)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame Abort) residual

/-- [rime::session::open_pads]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.open_pads_loop.body
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some m =>
    let w ← Slice.index_usize pads m
    let s := alloc.vec.Vec.deref w
    ct.open_slice core.marker.CopyU8 s
    ok (cont iter1)

/-- [rime::session::open_pads]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.open_pads_loop
  (iter : core.ops.range.Range Std.Usize)
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) :
  Result Unit
  := do
  loop
    (fun iter1 => session.open_pads_loop.body pads iter1)
    iter

/-- [rime::session::open_pads]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.open_pads
  (pads : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) : Result Unit := do
  let i := Slice.len pads
  session.open_pads_loop { start := 0#usize, «end» := i } pads

/-- [rime::session::{rime::session::Signer}::steer]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.steer
  (self : session.Signer) (r : session.Revealed) (request : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec (Option steer.Pick)) × (Array
    Std.U8 64#usize)) Abort)
  := do
  let r1 ← session.Signer.pads self r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    session.open_pads s
    let s1 := alloc.vec.Vec.deref r.sum
    let s2 := alloc.vec.Vec.deref val
    let picks ← session.steer_all self.g r.mu s1 s2
    let s3 := alloc.vec.Vec.deref picks
    let b ← session.some s3
    if b
    then
      let s4 := alloc.vec.Vec.deref picks
      let lb ← session.challenges self.g r.ssid s4
      ok (core.result.Result.Ok (picks, lb))
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec (Option steer.Pick)) × (Array Std.U8 64#usize))
      (core.convert.FromSame Abort) residual

/-- [rime::session::{rime::session::Signer}::sign]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.sign
  (self : session.Signer) (r : session.Revealed) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let f ← params.Row.form self.g.row
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      f params.Form.Masked
  let b1 ← params.Suite.shaped self.g.row.suite
  if (b || self.g.row.wanted) || b1
  then ok (core.result.Result.Err Abort.Refused)
  else
    let r1 ← session.Signer.steer self r request
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (picks, lb) := val
      let s := alloc.vec.Vec.deref picks
      let v ← session.Signer.signed self r lb s
      ok (core.result.Result.Ok v)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::session::{rime::session::Signer}::flag]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.flag
  (self : session.Signer) (r : session.Revealed) (request : Slice Std.U8) :
  Result (core.result.Result (session.Flagged × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let f ← params.Row.form self.g.row
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      f params.Form.Flags
  let b1 ← params.Suite.shaped self.g.row.suite
  if b || b1
  then ok (core.result.Result.Err Abort.Refused)
  else
    let r1 ← session.Signer.steer self r request
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (picks, lb) := val
      let s := alloc.vec.Vec.deref picks
      let bits ← session.Signer.bits self r lb s
      let s1 := alloc.vec.Vec.deref bits
      let out ← pack.put_codes s1 1#usize
      ok (core.result.Result.Ok
        ({
           owner := r.c.owner,
           hd := r.c.hd,
           s := r.s,
           lb,
           nonces := r.c.nonces,
           picks,
           bits
         }, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual

/-- [rime::session::{impl core::clone::Clone for rime::session::Owner}::clone]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Owner.Insts.CoreCloneClone.clone
  (self : session.Owner) : Result session.Owner := do
  ok self

/-- Trait implementation: [rime::session::{impl core::clone::Clone for rime::session::Owner}]
    Source: 'rime/src/session.rs' -/
@[reducible]
def _root_.rime.session.Owner.Insts.CoreCloneClone : core.clone.Clone session.Owner := {
  clone := session.Owner.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime::session::{impl core::marker::Copy for rime::session::Owner}]
    Source: 'rime/src/session.rs' -/
@[reducible]
def _root_.rime.session.Owner.Insts.CoreMarkerCopy : core.marker.Copy session.Owner := {
  cloneInst := session.Owner.Insts.CoreCloneClone
}

/-- [rime::session::{rime::session::Pending}::ctx]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Pending.impl.ctx
  (self : session.Pending) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.ctx)

/-- [rime::session::{rime::session::Pending}::msg]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Pending.impl.msg
  (self : session.Pending) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.msg)

/-- [rime::session::read_listed]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.read_listed
  (t : Std.U16) (r : pack.Reader) (request : Slice Std.U8) :
  Result ((core.result.Result (Std.U16 × (alloc.vec.Vec Std.U8)) Abort) ×
    pack.Reader)
  := do
  let (r1, r2) ← pack.Reader.word r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.convert.num.FromUsizeU16.from t)
    let i1 ← 64#usize * i
    let (r3, r4) ← pack.Reader.take r2 request i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pack.Reader.done r4 request
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (val, val1), r4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Std.U16 × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r6, r4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.U16 × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.U16 × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r3, r2)

/-- [rime::session::read_commit]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.read_commit
  (t : Std.U16) (request : Slice Std.U8) :
  Result (core.result.Result session.CommitRequest Abort)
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
      let i := Slice.len request
      if i = 96#usize
      then
        ok (core.result.Result.Ok
          {
            hd := val,
            salt := val1,
            bound := false,
            s := 0#u16,
            handles := (alloc.vec.Vec.new Std.U8)
          })
      else
        let (r5, _) ← session.read_listed t r4 request
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (s, handles) := val2
          ok (core.result.Result.Ok
            { hd := val, salt := val1, bound := true, s, handles })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            session.CommitRequest (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.CommitRequest (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      session.CommitRequest (core.convert.FromSame Abort) residual

/-- [rime::session::read_respond]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.read_respond
  (attempts : Std.Usize) (request : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 64#usize r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pack.Reader.codes r2 request 1#usize attempts
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pack.Reader.done r4 request
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (val, val1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [rime::session::ones]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.ones_loop.body
  (bits : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some k =>
    let i ← Slice.index_usize bits k
    let i1 ← lift (core.convert.num.FromUsizeU8.from i)
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [rime::session::ones]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.ones_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => session.ones_loop.body bits iter1 count1)
    (iter, count)

/-- [rime::session::ones]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.ones (bits : Slice Std.U8) : Result Std.Usize := do
  let i := Slice.len bits
  session.ones_loop { start := 0#usize, «end» := i } bits 0#usize

/-- [rime::session::both]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.both_loop.body
  (want : Slice Std.U8) (bits : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize want k
    let i1 ← Slice.index_usize bits k
    let i2 ← lift (i &&& i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [rime::session::both]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.both_loop
  (iter : core.ops.range.Range Std.Usize) (want : Slice Std.U8)
  (bits : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.both_loop.body want bits iter1 out1)
    (iter, out)

/-- [rime::session::both]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.both
  (want : Slice Std.U8) (bits : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len want
  session.both_loop { start := 0#usize, «end» := i } want bits
    (alloc.vec.Vec.new Std.U8)

/-- [rime::session::{rime::session::Signer}::group]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.group (self : session.Signer) : Result group.Group := do
  ok self.g

/-- [rime::session::{rime::session::Signer}::party]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.party (self : session.Signer) : Result Std.U16 := do
  ok self.share.i

/-- [rime::session::{rime::session::Signer}::listed]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.listed
  (self : session.Signer) (q : session.CommitRequest) : Result Bool := do
  if q.bound
  then
    let i ← sets.place q.s self.share.i
    let «at» ← 64#usize * i
    let b ← sets.quorum self.g.row.t self.g.row.n q.s self.share.i
    if b
    then
      let i1 ← «at» + 64#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          q.handles { start := «at», «end» := i1 }
      let s1 ← lift (Array.to_slice q.hd)
      wipe.same s s1
    else ok false
  else ok true

/-- [rime::session::{rime::session::Signer}::takes]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.takes
  (self : session.Signer) (o : session.Offer) (q : session.CommitRequest) :
  Result Bool
  := do
  let s ← lift (Array.to_slice q.hd)
  let s1 ← lift (Array.to_slice o.hd)
  let b ← wipe.same s s1
  let b1 ← session.Signer.owns self o.owner
  let b2 ← session.Signer.listed self q
  ok (((b && b1) && b2) && (self.g.row.bound = q.bound))

/-- [rime::session::{rime::session::Signer}::fits]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.fits
  (self : session.Signer) (o : session.Offer) (q : session.CommitRequest) :
  Result Bool
  := do
  let form ← params.Row.form self.g.row
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Masked
  let b1 ← params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Flags
  let b2 ← params.Suite.shaped self.g.row.suite
  let b3 ← session.Signer.takes self o q
  ok (b3 && ((b || b1) && (¬ b2)))

/-- [rime::session::{rime::session::Signer}::commit_token]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.commit_token
  (self : session.Signer) (q : session.CommitRequest)
  (fresh : Array Std.U8 48#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 116#u8, 111#u8, 107#u8, 101#u8, 110#u8 ]))
  let f ← frame.h self.g.row s
  let s1 ← lift (Array.to_slice self.g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 self.share.i
  let s2 ← lift (Array.to_slice q.hd)
  let f3 ← frame.Framed.part f2 s2
  let s3 ← lift (Array.to_slice q.salt)
  let token ← frame.Framed.part f3 s3
  if q.bound
  then
    let f4 ← frame.Framed.word token q.s
    let s4 := alloc.vec.Vec.deref q.handles
    let f5 ← frame.Framed.part f4 s4
    let s5 ← lift (Array.to_slice fresh)
    let f6 ← frame.Framed.part f5 s5
    frame.Framed.public 64#usize f6
  else frame.Framed.public 64#usize token

/-- [rime::session::{rime::session::Signer}::nonce]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.nonce
  (self : session.Signer) (tk : Array Std.U8 64#usize) (k : Std.Usize)
  (highs : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (((wipe.Wiped arith.Pair) × Bool) × (alloc.vec.Vec (Array Std.I32
    256#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
  let f ← frame.h self.g.row s
  let s1 ← lift (Array.to_slice tk)
  let f1 ← frame.Framed.part f s1
  let i ← lift (UScalar.cast .U16 k)
  let f2 ← frame.Framed.word f1 i
  let label ← frame.Framed.public 64#usize f2
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
      self.g.nonce 0#usize
  let a := self.share.key
  let (x, good) ← sample.gaussian self.g.row.level s2 a frame.NONCE label
  let highs1 ← session.put_highs self.g x highs
  ok ((x, good), highs1)

/-- [rime::session::{rime::session::Signer}::nonces]: loop body 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop_body]
def _root_.rime.session.Signer.nonces_loop.body
  (self : session.Signer) (tk : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (highs : alloc.vec.Vec (Array Std.I32 256#usize))
  (all : alloc.vec.Vec (wipe.Wiped arith.Pair)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize)) × (alloc.vec.Vec (wipe.Wiped arith.Pair)) × Bool)
    ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec (wipe.Wiped
    arith.Pair)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (highs, all, good))
  | some k =>
    let ((x, drawn), highs1) ← session.Signer.nonce self tk k highs
    let all1 ← alloc.vec.Vec.push all x
    ok (cont (iter1, highs1, all1, good && drawn))

/-- [rime::session::{rime::session::Signer}::nonces]: loop 0:
    Source: 'rime/src/session.rs' -/
@[rust_loop]
def _root_.rime.session.Signer.nonces_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Signer)
  (tk : Array Std.U8 64#usize)
  (highs : alloc.vec.Vec (Array Std.I32 256#usize))
  (all : alloc.vec.Vec (wipe.Wiped arith.Pair)) (good : Bool) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec
    (wipe.Wiped arith.Pair)) × Bool)
  := do
  loop
    (fun (iter1, highs1, all1, good1) => session.Signer.nonces_loop.body self
      tk iter1 highs1 all1 good1)
    (iter, highs, all, good)

/-- [rime::session::{rime::session::Signer}::nonces]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.nonces
  (self : session.Signer) (tk : Array Std.U8 64#usize) (count : Std.Usize)
  (highs : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (((alloc.vec.Vec (wipe.Wiped arith.Pair)) × Bool) × (alloc.vec.Vec
    (Array Std.I32 256#usize)))
  := do
  let (highs1, all, good) ←
    session.Signer.nonces_loop { start := 0#usize, «end» := count } self tk
      highs (alloc.vec.Vec.new (wipe.Wiped arith.Pair)) true
  ok ((all, good), highs1)

/-- [rime::session::{rime::session::Signer}::padded]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.padded
  (self : session.Signer) (sd : Slice Std.U8)
  (highs : Slice (Array Std.I32 256#usize)) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
  := do
  let bits ← params.Row.bits self.g.row
  let stream ← session.opened self.g self.share.i sd
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      stream { start := 64#usize }
  let i := Slice.len highs
  let v ← pack.take s bits i
  let sw ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sw)
  let s2 ← pack.add_wrapped 1#i32 highs bits s1
  let cm := Array.repeat 64#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut cm)
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      stream { «end» := 64#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let cm1 := to_slice_mut_back s5
  let s6 ← lift (Array.to_slice cm1)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
  let v1 := deref_mut_back s2
  let s7 := alloc.vec.Vec.deref v1
  let out1 ← pack.put out s7 bits
  ok (cm1, out1)

/-- [rime::session::{rime::session::Signer}::commit]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.commit
  (self : session.Signer) (o : session.Offer) (request : Slice Std.U8)
  (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (session.Committed × session.Offer ×
    (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← session.read_commit self.g.row.t request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← session.Signer.fits self o val
    if b
    then
      let tk ← session.Signer.commit_token self val fresh
      let i ← self.g.row.level.k * self.g.row.attempts
      let v := alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) i
      let highs ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))) v
      let ((nonces, good), v1) ←
        session.Signer.nonces self tk self.g.row.attempts highs
      let b1 ← ct.open core.core.marker.CopyBool good
      if b1
      then
        let a := self.share.key
        let w ← hash.f a frame.TAG 2#u32 1#usize tk
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 136#usize)) w 0#usize
        let s ← lift (Array.to_slice a1)
        let sd ← wipe.cut 48#usize s 0#usize
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) sd ()
        let s2 := alloc.vec.Vec.deref v1
        let (cm, out) ← session.Signer.padded self s1 s2
        let (next, hd) ← session.Signer.offer self fresh
        let s3 := alloc.vec.Vec.deref hd
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
        ok (core.result.Result.Ok
          ({
             owner := o.owner,
             hd := val.hd,
             s := val.s,
             handles := val.handles,
             tk,
             nonces,
             sd := sd,
             cm
           }, next, out1))
      else ok (core.result.Result.Err Abort.Nobody)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (session.Committed × session.Offer × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [rime::session::{rime::session::Signer}::respond_to]:
    Source: 'rime/src/session.rs' -/
def _root_.rime.session.Signer.respond_to
  (self : session.Signer) (fl : session.Flagged) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← session.read_respond self.g.row.attempts request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (hd, want) := val
    let s := alloc.vec.Vec.deref want
    let count ← session.ones s
    let s1 ← lift (Array.to_slice hd)
    let s2 ← lift (Array.to_slice fl.hd)
    let b ← wipe.same s1 s2
    let b1 ← session.Signer.owns self fl.owner
    if (b && b1) && (count <= 4#usize)
    then
      let share1 ← share.Share.scaled self.share self.g.row fl.s
      let s3 := alloc.vec.Vec.deref want
      let s4 := alloc.vec.Vec.deref fl.bits
      let bits ← session.both s3 s4
      let i ← params.Row.response_len self.g.row
      let i1 ← i * count
      let out := alloc.vec.Vec.with_capacity Std.U8 i1
      let s5 := alloc.vec.Vec.deref bits
      let s6 := alloc.vec.Vec.deref fl.picks
      let s7 := alloc.vec.Vec.deref fl.nonces
      let out1 ← session.Signer.answers self share1 fl.s fl.lb s5 s6 s7 out
      ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

end rime
