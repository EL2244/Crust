-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
import Rust.RimeEarnedHeld.Funs.FixedSetPiece
import Rust.RimeEarnedHeld.Funs.PiecesShares
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::fixed_set::recover::brief]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.brief
  (g : group.Group) (i : Std.U16) (key : Array Std.U8 32#usize) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 112#u8, 97#u8, 105#u8, 114#u8, 101#u8, 100#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 i
  let s2 ← lift (Array.to_slice key)
  let f3 ← frame.Framed.part f2 s2
  let v ← params.Row.record g.row
  let s3 := alloc.vec.Vec.deref v
  let f4 ← frame.Framed.part f3 s3
  frame.Framed.secret 32#usize f4

/-- [rime_earned::fixed_set::recover::held]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.held
  (g : group.Group) (i : Std.U16) (key : Array Std.U8 32#usize)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 104#u8, 101#u8, 108#u8, 100#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 i
  let s2 ← lift (Array.to_slice key)
  let f3 ← frame.Framed.part f2 s2
  let w ← pieces.shares.words x
  let s3 := alloc.vec.Vec.deref w
  let f4 ← frame.Framed.part f3 s3
  frame.Framed.secret 32#usize f4

/-- [rime_earned::fixed_set::recover::{rime_earned::fixed_set::recover::Piece}::own]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.Piece.own
  (self : fixed_set.recover.Piece) : Result (Array Std.U8 32#usize) := do
  let a := self.key
  ok a

/-- [rime_earned::fixed_set::recover::{rime_earned::fixed_set::recover::Piece}::paired]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.Piece.paired
  (self : fixed_set.recover.Piece) (g : group.Group) (i : Std.U16) :
  Result Bool
  := do
  let a := self.key
  let w ← fixed_set.recover.brief g i a
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let a1 := self.short
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  capped.wipe.same s s1

/-- [rime_earned::fixed_set::recover::{rime_earned::fixed_set::recover::Piece}::holds]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.Piece.holds
  (self : fixed_set.recover.Piece) (g : group.Group) (i : Std.U16) :
  Result Bool
  := do
  let a := self.key
  let v := self.x
  let s := alloc.vec.Vec.deref v
  let w ← fixed_set.recover.held g i a s
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let a1 := self.seal
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  capped.wipe.same s1 s2

/-- [rime_earned::fixed_set::recover::{rime_earned::fixed_set::recover::Piece}::parts]: loop body 0:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.recover.Piece.parts_loop.body
  (v : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (rest : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some p =>
    let i ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v i
    let i1 ← p % 256#usize
    let i2 ← Array.index_usize a i1
    let i3 ← lift (core.convert.num.FromI64I32.from i2)
    let i4 ← p / 256#usize
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) rest i4
    let i5 ← p % 256#usize
    let a2 ← Array.update a1 i5 i3
    let v1 := index_mut_back a2
    ok (cont (iter1, v1))

/-- [rime_earned::fixed_set::recover::{rime_earned::fixed_set::recover::Piece}::parts]: loop 0:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.recover.Piece.parts_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I32 256#usize))
  (rest : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, rest1) => fixed_set.recover.Piece.parts_loop.body v iter1
      rest1)
    (iter, rest)

/-- [rime_earned::fixed_set::recover::{rime_earned::fixed_set::recover::Piece}::parts]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.Piece.parts
  (self : fixed_set.recover.Piece) (g : group.Group) :
  Result signer.Formed
  := do
  let a := Array.repeat 256#usize 0#i64
  let v := self.x
  let i := alloc.vec.Vec.len v
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  let rest ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v1
  let i1 := alloc.vec.Vec.len v
  let i2 ← 256#usize * i1
  let rest1 ←
    fixed_set.recover.Piece.parts_loop { start := 0#usize, «end» := i2 } v rest
  let s := alloc.vec.Vec.deref v
  let i3 ← params.Row.l1 g.row
  let w ← fixed_set.piece.key_part s 0#usize i3
  ok { rest := rest1, answer := w }

/-- [rime_earned::fixed_set::recover::{rime_earned::fixed_set::recover::Piece}::form]:
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
def _root_.rime_earned.fixed_set.recover.Piece.form
  (self : fixed_set.recover.Piece) (g : group.Group) (i : Std.U16) :
  Result (core.result.Result signer.Formed Abort)
  := do
  let b ← fixed_set.recover.Piece.paired self g i
  if b
  then
    let b1 ← fixed_set.recover.Piece.holds self g i
    if b1
    then
      let f ← fixed_set.recover.Piece.parts self g
      ok (core.result.Result.Ok f)
    else ok (core.result.Result.Err Abort.Nobody)
  else ok (core.result.Result.Err Abort.Nobody)

end rime_earned
