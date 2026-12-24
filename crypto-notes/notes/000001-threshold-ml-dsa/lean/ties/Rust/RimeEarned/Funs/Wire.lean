-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.Frame
import Rust.RimeEarned.Funs.Pack
import Rust.RimeEarned.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::wire::COMMIT]
    Source: 'rime-earned/src/wire.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.wire.COMMIT : Std.U8 := 1#u8

/-- [rime_earned::wire::OPEN]
    Source: 'rime-earned/src/wire.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.wire.OPEN : Std.U8 := 2#u8

/-- [rime_earned::wire::REFINE]
    Source: 'rime-earned/src/wire.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.wire.REFINE : Std.U8 := 3#u8

/-- [rime_earned::wire::REVEAL]
    Source: 'rime-earned/src/wire.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.wire.REVEAL : Std.U8 := 4#u8

/-- [rime_earned::wire::SIGN]
    Source: 'rime-earned/src/wire.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.wire.SIGN : Std.U8 := 5#u8

/-- [rime_earned::wire::RESPOND]
    Source: 'rime-earned/src/wire.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.wire.RESPOND : Std.U8 := 6#u8

/-- [rime_earned::wire::NAMED]
    Source: 'rime-earned/src/wire.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.wire.NAMED : Std.Usize := 65#usize

/-- [rime_earned::wire::HEAD]
    Source: 'rime-earned/src/wire.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.wire.HEAD : Result Std.Usize := wire.NAMED + 8#usize

/-- [rime_earned::wire::ECHO]
    Source: 'rime-earned/src/wire.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.wire.ECHO : Std.Usize := 16#usize

/-- [rime_earned::wire::head]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.head
  (request : Slice Std.U8) :
  Result (Option (Std.U8 × (Array Std.U8 64#usize)))
  := do
  let i := Slice.len request
  let i1 ← wire.HEAD
  if i < i1
  then ok none
  else
    let i2 ← Slice.index_usize request 0#usize
    if i2 < wire.COMMIT
    then ok none
    else
      let i3 ← Slice.index_usize request 0#usize
      if i3 > wire.RESPOND
      then ok none
      else
        let «name» := Array.repeat 64#usize 0#u8
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
            { start := 1#usize, «end» := wire.NAMED }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let i4 ← Slice.index_usize request 0#usize
        let name1 := to_slice_mut_back s2
        ok (some (i4, name1))

/-- [rime_earned::wire::handle_named]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.handle_named
  (reply : Slice Std.U8) : Result (Option (Array Std.U8 64#usize)) := do
  let i := Slice.len reply
  let i1 ← wire.ECHO + 64#usize
  if i < i1
  then ok none
  else let a ← pack.digest_at reply wire.ECHO
       ok (some a)

/-- [rime_earned::wire::file_named]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.file_named
  (request : Slice Std.U8) : Result (Option (Array Std.U8 64#usize)) := do
  let i := Slice.len request
  let i1 ← wire.HEAD
  let i2 ← i1 + 64#usize
  if i < i2
  then ok none
  else
    let i3 ← Slice.index_usize request 0#usize
    if i3 != wire.OPEN
    then ok none
    else
      let fd := Array.repeat 64#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut fd)
      let i4 ← wire.HEAD
      let i5 ← i4 + 64#usize
      let i6 ← wire.HEAD
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
          { start := i6, «end» := i5 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let fd1 := to_slice_mut_back s2
      ok (some fd1)

/-- [rime_earned::wire::set_named]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.set_named
  (row : params.Row) (request : Slice Std.U8) : Result (Option Std.U64) := do
  let i := Slice.len request
  let i1 ← wire.HEAD
  let i2 ← i1 + 64#usize
  let i3 ← params.Row.set_len row
  let i4 ← i2 + i3
  if i < i4
  then ok none
  else
    let i5 ← Slice.index_usize request 0#usize
    if i5 != wire.OPEN
    then ok none
    else
      let i6 ← params.Row.set_len row
      if i6 = 0#usize
      then let i7 ← params.Row.everyone row
           ok (some i7)
      else
        let i7 ← wire.HEAD
        let i8 ← i7 + 64#usize
        let i9 ← pack.number request i8
        ok (some i9)

/-- [rime_earned::wire::message_named]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.message_named
  (row : params.Row) (request : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let i ← pack.bits_len row.k
  let i1 ← wire.HEAD
  let sums_at ← i1 + i
  let i2 := Slice.len request
  if i2 < sums_at
  then ok none
  else
    let i3 ← Slice.index_usize request 0#usize
    if i3 != wire.REVEAL
    then ok none
    else
      let i4 ← wire.HEAD
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
          { start := i4, «end» := sums_at }
      let r ← pack.take_bits s row.k
      let o ← core.result.Result.ok r
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i5 ← pack.fine_len row
        let s1 := alloc.vec.Vec.deref val
        let i6 ← pack.ones s1
        let i7 ← i5 * i6
        let «at» ← sums_at + i7
        let i8 := Slice.len request
        if i8 <= «at»
        then ok none
        else
          let i9 := Slice.len request
          let i10 ← i9 - «at»
          let i11 ← i10 - 1#usize
          let i12 ← Slice.index_usize request «at»
          let i13 ← lift (core.convert.num.FromUsizeU8.from i12)
          if i11 < i13
          then ok none
          else
            let i14 ← «at» + 1#usize
            let i15 ← Slice.index_usize request «at»
            let i16 ← lift (core.convert.num.FromUsizeU8.from i15)
            let «end» ← i14 + i16
            let i17 ← «at» + 1#usize
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                { start := i17, «end» }
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
            let s3 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
                { start := «end» }
            let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
            ok (some (v, v1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)) residual

/-- [rime_earned::wire::fresh]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.fresh
  (seed : Array Std.U8 32#usize) (round1 : Std.U16) (place : Std.Usize) :
  Result (Array Std.U8 8#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 102#u8, 114#u8, 101#u8, 115#u8, 104#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 round1
  let i ← lift (UScalar.cast .U16 place)
  let f3 ← frame.Framed.word f2 i
  let a ← frame.Framed.public 8#usize f3
  ct.open (Array.Insts.CoreMarkerCopy 8#usize core.marker.CopyU8) a

/-- [rime_earned::wire::request]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.request
  (step : Std.U8) («name» : Slice Std.U8) (fresh : Array Std.U8 8#usize)
  (body : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len body
  let i1 ← wire.HEAD
  let i2 ← i1 + i
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.push out step
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 «name»
  let s ← lift (Array.to_slice fresh)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 body

/-- [rime_earned::wire::echo]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.echo
  (request : Slice Std.U8) (x : Slice Std.U8) :
  Result (Array Std.U8 16#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 101#u8, 99#u8, 104#u8, 111#u8 ]))
  let f ← frame.h s
  let f1 ← frame.Framed.part f request
  let f2 ← frame.Framed.part f1 x
  frame.Framed.public 16#usize f2

/-- [rime_earned::wire::wait]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.wait (request : Slice Std.U8) : Result (Array Std.U8 16#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 119#u8, 97#u8, 105#u8, 116#u8 ]))
  let f ← frame.h s
  let f1 ← frame.Framed.part f request
  frame.Framed.public 16#usize f1

/-- [rime_earned::wire::reply]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.reply
  (request : Slice Std.U8) (x : Slice Std.U8) (room : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← wire.ECHO + room
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let a ← wire.echo request x
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [rime_earned::wire::put_pick]: loop body 0:
    Source: 'rime-earned/src/wire.rs' -/
@[rust_loop_body]
def _root_.rime_earned.wire.put_pick_loop.body
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize c i
    let i2 ← mldsa.ring.centre i1
    let i3 ← lift (IScalar.hcast .U8 i2)
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [rime_earned::wire::put_pick]: loop 0:
    Source: 'rime-earned/src/wire.rs' -/
@[rust_loop]
def _root_.rime_earned.wire.put_pick_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => wire.put_pick_loop.body c iter1 out1)
    (iter, out)

/-- [rime_earned::wire::put_pick]:
    Source: 'rime-earned/src/wire.rs' -/
def _root_.rime_earned.wire.put_pick
  (ctilde : Slice Std.U8) (c : Array Std.U32 256#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out ctilde
  wire.put_pick_loop { start := 0#usize, «end» := 256#usize } c out1

end rime_earned
