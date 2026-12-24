-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Channel
import Rust.MoulinMPC.Funs.Coins
import Rust.MoulinMPC.Funs.Commitment
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Labels
import Rust.MoulinMPC.Funs.Parties
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::toss::{moulin_mpc::toss::Coin}::stream]:
    Source: 'moulin/mpc/src/toss.rs' -/
def _root_.moulin_mpc.toss.Coin.stream
  (self : toss.Coin) (i : Std.Usize) (r : Std.Usize) :
  Result moulin_core.hash.Stream
  := do
  let i1 ← 1#usize <<< 16#i32
  massert (i < i1)
  let i2 ← 1#usize <<< 16#i32
  massert (r < i2)
  let number ← lift (core.num.U16.to_le_bytes self.number)
  let i3 ← lift (UScalar.cast .U16 i)
  let i4 ← lift (core.num.U16.to_le_bytes i3)
  let i5 ← lift (UScalar.cast .U16 r)
  let r1 ← lift (core.num.U16.to_le_bytes i5)
  let s ← lift (Array.to_slice self.sid)
  let s1 ← lift (Array.to_slice number)
  let s2 ← lift (Array.to_slice self.sum)
  let s3 ← lift (Array.to_slice i4)
  let s4 ← lift (Array.to_slice r1)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  moulin_core.hash.g labels.TOSS s5

/-- [moulin_mpc::toss::{impl core::clone::Clone for moulin_mpc::toss::Coin}::clone]:
    Source: 'moulin/mpc/src/toss.rs' -/
def _root_.moulin_mpc.toss.Coin.Insts.CoreCloneClone.clone
  (self : toss.Coin) : Result toss.Coin := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.sid
  let i ← lift (core.clone.impls.CloneU16.clone self.number)
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.sum
  ok { sid := a, number := i, sum := a1 }

/-- [moulin_mpc::toss::{moulin_mpc::toss::Tosses}::new]:
    Source: 'moulin/mpc/src/toss.rs' -/
def _root_.moulin_mpc.toss.Tosses.new
  (first : Std.U8) (count : Std.Usize) : Result toss.Tosses := do
  ok
    {
      first,
      count,
      openings :=
        (alloc.vec.Vec.new (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))),
      listed := (alloc.vec.Vec.new Std.U8),
      start := 0#usize,
      places := 0#usize
    }

/-- [moulin_mpc::toss::{moulin_mpc::toss::Tosses}::draw_one]:
    Source: 'moulin/mpc/src/toss.rs' -/
def _root_.moulin_mpc.toss.Tosses.draw_one
  (self : toss.Tosses) (channel1 : channel.Channel) (coins1 : coins.Coins)
  (toss1 : Std.U8) (entry : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit error.Abort) × toss.Tosses × (alloc.vec.Vec
    Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 105#u8, 101#u8, 99#u8, 101#u8 ]))
  let i ← lift (UScalar.cast .U16 toss1)
  let r ← coins.Coins.impl.early coins1 s i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (a, _) ← moulin_core.hash.Stream.bytes 64#usize val
    let piece ←
      moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let s1 ←
      lift (Array.to_slice
        (Array.make 8#usize [
          116#u8, 111#u8, 115#u8, 115#u8, 45#u8, 114#u8, 110#u8, 100#u8
          ]))
    let i1 ← lift (UScalar.cast .U16 toss1)
    let r1 ← coins.Coins.impl.early coins1 s1 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) piece
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let ((commitment1, opening), _) ←
        commitment.commit channel1 (labels.Echo.Toss toss1) s2 val1
      let s3 := alloc.vec.Vec.deref commitment1
      let entry1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry s3
      let v ← alloc.vec.Vec.push self.openings opening
      ok (core.result.Result.Ok (), { self with openings := v }, entry1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
      ok (r2, self, entry)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, self, entry)

/-- [moulin_mpc::toss::{moulin_mpc::toss::Tosses}::draw]: loop body 0:
    Source: 'moulin/mpc/src/toss.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.toss.Tosses.draw_loop.body
  (channel1 : channel.Channel) (coins1 : coins.Coins)
  (iter : core.ops.range.Range Std.Usize) (self : toss.Tosses)
  (entry : alloc.vec.Vec Std.U8) (drawn : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × toss.Tosses ×
    (alloc.vec.Vec Std.U8) × Bool) (toss.Tosses × (alloc.vec.Vec Std.U8) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, entry, drawn))
  | some k =>
    let i ← lift (UScalar.cast .U8 k)
    let i1 ← self.first + i
    let (r, self1, entry1) ← toss.Tosses.draw_one self channel1 coins1 i1 entry
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, self1, entry1, drawn && b))

/-- [moulin_mpc::toss::{moulin_mpc::toss::Tosses}::draw]: loop 0:
    Source: 'moulin/mpc/src/toss.rs' -/
@[rust_loop]
def _root_.moulin_mpc.toss.Tosses.draw_loop
  (iter : core.ops.range.Range Std.Usize) (self : toss.Tosses)
  (channel1 : channel.Channel) (coins1 : coins.Coins)
  (entry : alloc.vec.Vec Std.U8) (drawn : Bool) :
  Result (toss.Tosses × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, self1, entry1, drawn1) => toss.Tosses.draw_loop.body channel1
      coins1 iter1 self1 entry1 drawn1)
    (iter, self, entry, drawn)

/-- [moulin_mpc::toss::{moulin_mpc::toss::Tosses}::draw]:
    Source: 'moulin/mpc/src/toss.rs' -/
def _root_.moulin_mpc.toss.Tosses.draw
  (self : toss.Tosses) (channel1 : channel.Channel) (coins1 : coins.Coins) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    toss.Tosses)
  := do
  let (self1, entry, drawn) ←
    toss.Tosses.draw_loop { start := 0#usize, «end» := self.count } self
      channel1 coins1 (alloc.vec.Vec.new Std.U8) true
  let r ← error.check error.Abort.OutOfTurn drawn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok entry, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [moulin_mpc::toss::{moulin_mpc::toss::Tosses}::opening]:
    Source: 'moulin/mpc/src/toss.rs' -/
def _root_.moulin_mpc.toss.Tosses.opening
  (self : toss.Tosses) (toss1 : Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i ← toss1 - self.first
  let i1 ← lift (UScalar.cast .Usize i)
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) self.openings i1
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v
  alloc.slice.Slice.to_vec core.clone.CloneU8 s1

/-- [moulin_mpc::toss::add]: loop body 0:
    Source: 'moulin/mpc/src/toss.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.toss.add_loop.body
  (piece : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U8 64#usize) (carry : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × Std.U32) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Array.index_usize sum k
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Slice.index_usize piece k
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← i1 + i3
    let carry1 ← carry + i4
    let i5 ← lift (UScalar.cast .U8 carry1)
    let a ← Array.update sum k i5
    let carry2 ← carry1 >>> 8#i32
    ok (cont (iter1, a, carry2))

/-- [moulin_mpc::toss::add]: loop 0:
    Source: 'moulin/mpc/src/toss.rs' -/
@[rust_loop]
def _root_.moulin_mpc.toss.add_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U8 64#usize)
  (piece : Slice Std.U8) (carry : Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, sum1, carry1) => toss.add_loop.body piece iter1 sum1 carry1)
    (iter, sum, carry)

/-- [moulin_mpc::toss::add]:
    Source: 'moulin/mpc/src/toss.rs' -/
@[reducible]
def _root_.moulin_mpc.toss.add
  (sum : Array Std.U8 64#usize) (piece : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  toss.add_loop { start := 0#usize, «end» := 64#usize } sum piece 0#u32

/-- [moulin_mpc::toss::{moulin_mpc::toss::Tosses}::open]: loop body 0:
    Source: 'moulin/mpc/src/toss.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.toss.Tosses.open_loop.body
  (i : Std.U8) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U8) (i2 : Std.Usize)
  (channel1 : channel.Channel) (landed : channel.Landed) (toss1 : Std.U8)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U8 64#usize) (opens : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × Bool) ((Array Std.U8 64#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, opens))
  | some k =>
    let i3 ← i1 * k
    let i4 ← toss1 - i
    let i5 ← lift (UScalar.cast .Usize i4)
    let i6 ← i3 + i5
    let «at» ← size * i6
    let place ← i2 + k
    let i7 ← «at» + size
    let listed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i7 }
    let opening ← channel.Landed.entry landed 0#usize place
    let (piece, holds) ←
      commitment.open channel1 place (labels.Echo.Toss toss1) listed opening
        64#usize
    let s := alloc.vec.Vec.deref piece
    let sum1 ← toss.add sum s
    ok (cont (iter1, sum1, opens && holds))

/-- [moulin_mpc::toss::{moulin_mpc::toss::Tosses}::open]: loop 0:
    Source: 'moulin/mpc/src/toss.rs' -/
@[rust_loop]
def _root_.moulin_mpc.toss.Tosses.open_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (i2 : Std.Usize) (channel1 : channel.Channel)
  (landed : channel.Landed) (toss1 : Std.U8) (size : Std.Usize)
  (sum : Array Std.U8 64#usize) (opens : Bool) :
  Result ((Array Std.U8 64#usize) × Bool)
  := do
  loop
    (fun (iter1, sum1, opens1) => toss.Tosses.open_loop.body i i1 v i2 channel1
      landed toss1 size iter1 sum1 opens1)
    (iter, sum, opens)

/-- [moulin_mpc::toss::{moulin_mpc::toss::Tosses}::open]:
    Source: 'moulin/mpc/src/toss.rs' -/
def _root_.moulin_mpc.toss.Tosses.open
  (self : toss.Tosses) (channel1 : channel.Channel) (landed : channel.Landed)
  (toss1 : Std.U8) :
  Result (core.result.Result toss.Coin error.Abort)
  := do
  let v ← commitment.form 64#usize
  let s := alloc.vec.Vec.deref v
  let size ← moulin_core.pack.len s
  let sum := Array.repeat 64#usize 0#u8
  let (sum1, opens) ←
    toss.Tosses.open_loop { start := 0#usize, «end» := self.places } 
      self.first self.count self.listed self.start channel1 landed toss1 size
      sum true
  let r ← error.check error.Abort.Opening opens
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← lift (UScalar.cast .U16 toss1)
    ok (core.result.Result.Ok
      { sid := channel1.sid, number := i, sum := sum1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      toss.Coin (core.convert.FromSame error.Abort) residual

/-- [moulin_mpc::toss::{moulin_mpc::toss::Coin}::sum]:
    Source: 'moulin/mpc/src/toss.rs' -/
def _root_.moulin_mpc.toss.Coin.impl.sum
  (self : toss.Coin) : Result (Array Std.U8 64#usize) := do
  ok self.sum

/-- Trait implementation: [moulin_mpc::toss::{impl core::clone::Clone for moulin_mpc::toss::Coin}]
    Source: 'moulin/mpc/src/toss.rs' -/
@[reducible]
def _root_.moulin_mpc.toss.Coin.Insts.CoreCloneClone : core.clone.Clone toss.Coin := {
  clone := toss.Coin.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::toss::{moulin_mpc::toss::Coin}::on]:
    Source: 'moulin/mpc/src/toss.rs' -/
def _root_.moulin_mpc.toss.Coin.on
  (sid : Array Std.U8 64#usize) (number : Std.U16)
  (sum : Array Std.U8 64#usize) :
  Result toss.Coin
  := do
  ok { sid, number, sum }

/-- [moulin_mpc::toss::{moulin_mpc::toss::Tosses}::keep]:
    Source: 'moulin/mpc/src/toss.rs' -/
def _root_.moulin_mpc.toss.Tosses.keep
  (self : toss.Tosses) (landed : channel.Landed) (i : Std.Usize) :
  Result toss.Tosses
  := do
  let s ← channel.Landed.impl.common landed i
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let p ← channel.Landed.impl.parties landed
  let f ← channel.Landed.field landed i
  let r ← parties.Parties.places p f.from
  let i1 ← channel.Landed.senders landed i
  ok { self with listed := v, start := r.start, places := i1 }

end moulin_mpc
