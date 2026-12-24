-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Circuit
import Rust.Ogive.Funs.Describe
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Pool
import Rust.Ogive.Funs.Prove
import Rust.Ogive.Funs.Sets
import Rust.Ogive.Funs.Signer
import Rust.Ogive.Funs.Switch
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.Wires
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::making::MAC]
    Source: 'ogive/src/making.rs' -/
@[global_simps, irreducible] def _root_.ogive.making.MAC : Std.Usize := 32#usize

/-- [ogive::making::{impl core::clone::Clone for ogive::making::Order}::clone]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Order.Insts.CoreCloneClone.clone
  (self : making.Order) : Result making.Order := do
  let f ← params.Form.Insts.CoreCloneClone.clone self.form
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.gid
  let i ← lift (core.clone.impls.CloneU16.clone self.set)
  let i1 ← lift (core.clone.impls.CloneU16.clone self.attempts)
  let i2 ← lift (core.clone.impls.CloneU16.clone self.kits)
  ok { form := f, gid := a, set := i, attempts := i1, kits := i2 }

/-- Trait implementation: [ogive::making::{impl core::clone::Clone for ogive::making::Order}]
    Source: 'ogive/src/making.rs' -/
@[reducible]
def _root_.ogive.making.Order.Insts.CoreCloneClone : core.clone.Clone making.Order := {
  clone := making.Order.Insts.CoreCloneClone.clone
}

/-- [ogive::making::{ogive::making::Order}::bytes]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Order.bytes
  (self : making.Order) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.gid)
  let a ← lift (core.num.U16.to_le_bytes self.set)
  let s1 ← lift (Array.to_slice a)
  let v ← pack.join s s1
  let s2 := alloc.vec.Vec.deref v
  let a1 ← lift (core.num.U16.to_le_bytes self.attempts)
  let s3 ← lift (Array.to_slice a1)
  let head ← pack.join s2 s3
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq self.form params.Form.Three
  if b
  then
    let s4 := alloc.vec.Vec.deref head
    let a2 ← lift (core.num.U16.to_le_bytes self.kits)
    let s5 ← lift (Array.to_slice a2)
    pack.join s4 s5
  else ok head

/-- [ogive::making::{ogive::making::Order}::read]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Order.read
  (form : params.Form) (b : Slice Std.U8) :
  Result (core.result.Result making.Order Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 64#usize r b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pack.Reader.word r2 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pack.Reader.word r4 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let b1 ←
          params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Three
        if b1
        then
          let (r7, r8) ← pack.Reader.word r6 b
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let r9 ← pack.Reader.done r8 b
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok
                { form, gid := val, set := val1, attempts := val2, kits := val3
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                making.Order (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              making.Order (core.convert.FromSame Abort) residual
        else
          let r7 ← pack.Reader.done r6 b
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok
              { form, gid := val, set := val1, attempts := val2, kits := 0#u16
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              making.Order (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          making.Order (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        making.Order (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      making.Order (core.convert.FromSame Abort) residual

/-- [ogive::making::{ogive::making::Order}::fits]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Order.fits
  (self : making.Order) (terms : describe.Terms) : Result Bool := do
  let j ← lift (core.convert.num.FromUsizeU16.from self.attempts)
  let kits ← lift (core.convert.num.FromUsizeU16.from self.kits)
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      self.form params.Form.Three
  let counts : Bool ←
    if b
    then ok true
    else
      do
      let i ← j % 16#usize
      if i = 0#usize
      then
        let i1 ← kits % 16#usize
        if i1 = 0#usize
        then if j <= kits
             then ok (kits <= params.POOL)
             else ok false
        else ok false
      else ok false
  let b1 ← describe.Terms.serves terms self.set
  if b1
  then
    if j >= 1#usize
    then if j <= params.POOL
         then ok counts
         else ok false
    else ok false
  else ok false

/-- [ogive::making::{ogive::making::Order}::digest]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Order.digest
  (self : making.Order) (i : Std.U16) (toss : Std.U8) (r : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 116#u8, 111#u8, 115#u8, 115#u8 ]))
  let f ← frame.h self.form s
  let s1 ← lift (Array.to_slice self.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 self.set
  let f3 ← frame.Framed.word f2 self.attempts
  let head ← frame.Framed.word f3 self.kits
  let f4 ← frame.Framed.word head i
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ toss ]))
  let f5 ← frame.Framed.part f4 s2
  let f6 ← frame.Framed.part f5 r
  frame.Framed.public 64#usize f6

/-- [ogive::making::{ogive::making::Order}::pid]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Order.pid
  (self : making.Order) (digests : Slice Std.U8) (strings : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 112#u8, 111#u8, 111#u8, 108#u8 ]))
  let f ← frame.h self.form s
  let s1 ← lift (Array.to_slice self.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 self.set
  let f3 ← frame.Framed.word f2 self.attempts
  let head ← frame.Framed.word f3 self.kits
  let f4 ← frame.Framed.part head digests
  let f5 ← frame.Framed.part f4 strings
  frame.Framed.public 64#usize f5

/-- [ogive::making::{ogive::making::Order}::opens]: loop body 0:
    Source: 'ogive/src/making.rs' -/
@[rust_loop_body]
def _root_.ogive.making.Order.opens_loop.body
  (self : making.Order) (places : Slice Std.U16) (toss : Std.U8)
  (digests : Slice Std.U8) (strings : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some a =>
    let i ← 128#usize * a
    let i1 ← lift (core.convert.num.FromUsizeU8.from toss)
    let i2 ← 64#usize * i1
    let «at» ← i + i2
    let i3 ← params.SEED * a
    let i4 ← a + 1#usize
    let i5 ← params.SEED * i4
    let r ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) strings { start := i3, «end» := i5 }
    let i6 ← Slice.index_usize places a
    let a1 ← making.Order.digest self i6 toss r
    let s ← lift (Array.to_slice a1)
    let i7 ← «at» + 64#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) digests { start := «at», «end» := i7 }
    let b ← wipe.same s s1
    ok (cont (iter1, fine && b))

/-- [ogive::making::{ogive::making::Order}::opens]: loop 0:
    Source: 'ogive/src/making.rs' -/
@[rust_loop]
def _root_.ogive.making.Order.opens_loop
  (iter : core.ops.range.Range Std.Usize) (self : making.Order)
  (places : Slice Std.U16) (toss : Std.U8) (digests : Slice Std.U8)
  (strings : Slice Std.U8) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => making.Order.opens_loop.body self places toss
      digests strings iter1 fine1)
    (iter, fine)

/-- [ogive::making::{ogive::making::Order}::opens]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Order.opens
  (self : making.Order) (places : Slice Std.U16) (toss : Std.U8)
  (digests : Slice Std.U8) (strings : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len places
  making.Order.opens_loop { start := 0#usize, «end» := i } self places toss
    digests strings true

/-- [ogive::making::{ogive::signer::Signer}::toss]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Signer.toss
  (self : signer.Signer) (request : Slice Std.U8)
  (fresh : Array Std.U8 96#usize) :
  Result (core.result.Result (making.Making × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← making.Order.read self.g.terms.form request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.gid
        self.g.gid
    if b
    then ok (core.result.Result.Err Abort.Refused)
    else
      let b1 ← making.Order.fits val self.g.terms
      if b1
      then
        let b2 ← sets.has val.set self.i
        if b2
        then
          let first ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) fresh
              { «end» := params.SEED }
          let second ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) fresh
              { start := params.SEED }
          let both ←
            params.Form.Insts.CoreCmpPartialEqForm.eq self.g.terms.form
              params.Form.Three
          let a := Array.repeat 48#usize 0#u8
          let s ← lift (Array.to_slice a)
          let b3 ← wipe.same first s
          if b3
          then ok (core.result.Result.Err Abort.Refused)
          else
            if both
            then
              let a1 := Array.repeat 48#usize 0#u8
              let s1 ← lift (Array.to_slice a1)
              let b4 ← wipe.same second s1
              if b4
              then ok (core.result.Result.Err Abort.Refused)
              else
                let b5 ← wipe.same first second
                if b5
                then ok (core.result.Result.Err Abort.Refused)
                else
                  let b6 ←
                    params.Form.Insts.CoreCmpPartialEqForm.eq self.g.terms.form
                      params.Form.Three
                  let message ←
                    if b6
                    then
                      do
                      let s2 ←
                        core.array.Array.index (core.ops.index.IndexSlice
                          (core.slice.index.SliceIndexRangeToUsizeSlice
                          Std.U8)) fresh { «end» := params.SEED }
                      let a2 ← making.Order.digest val self.i 0#u8 s2
                      let s3 ← lift (Array.to_slice a2)
                      let s4 ←
                        core.array.Array.index (core.ops.index.IndexSlice
                          (core.slice.index.SliceIndexRangeFromUsizeSlice
                          Std.U8)) fresh { start := params.SEED }
                      let a3 ← making.Order.digest val self.i 1#u8 s4
                      let s5 ← lift (Array.to_slice a3)
                      pack.join s3 s5
                    else
                      do
                      let s2 ←
                        core.array.Array.index (core.ops.index.IndexSlice
                          (core.slice.index.SliceIndexRangeToUsizeSlice
                          Std.U8)) fresh { «end» := params.SEED }
                      alloc.slice.Slice.to_vec core.clone.CloneU8 s2
                  let list1 ← link.places self.g.terms val.set
                  let s2 := alloc.vec.Vec.deref list1
                  let «at» ← link.place_of s2 self.i
                  let s3 ← lift (Array.to_slice fresh)
                  let fresh1 ← wipe.cut 96#usize s3 0#usize
                  ok (core.result.Result.Ok
                    ({
                       order := val,
                       i := self.i,
                       places := list1,
                       «at»,
                       round := 1#usize,
                       fresh := fresh1,
                       digests := (alloc.vec.Vec.new Std.U8),
                       run := none
                     }, message))
            else
              let b4 ←
                params.Form.Insts.CoreCmpPartialEqForm.eq self.g.terms.form
                  params.Form.Three
              let message ←
                if b4
                then
                  do
                  let s1 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
                      fresh { «end» := params.SEED }
                  let a1 ← making.Order.digest val self.i 0#u8 s1
                  let s2 ← lift (Array.to_slice a1)
                  let s3 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
                      fresh { start := params.SEED }
                  let a2 ← making.Order.digest val self.i 1#u8 s3
                  let s4 ← lift (Array.to_slice a2)
                  pack.join s2 s4
                else
                  do
                  let s1 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
                      fresh { «end» := params.SEED }
                  alloc.slice.Slice.to_vec core.clone.CloneU8 s1
              let list1 ← link.places self.g.terms val.set
              let s1 := alloc.vec.Vec.deref list1
              let «at» ← link.place_of s1 self.i
              let s2 ← lift (Array.to_slice fresh)
              let fresh1 ← wipe.cut 96#usize s2 0#usize
              ok (core.result.Result.Ok
                ({
                   order := val,
                   i := self.i,
                   places := list1,
                   «at»,
                   round := 1#usize,
                   fresh := fresh1,
                   digests := (alloc.vec.Vec.new Std.U8),
                   run := none
                 }, message))
        else ok (core.result.Result.Err Abort.Refused)
      else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (making.Making × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [ogive::making::{ogive::making::Run}::mac]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Run.mac
  (self : making.Run) (side : Std.Usize) (round1 : Std.Usize)
  (sender : Std.U16) (message : Slice Std.U8) (more : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link)
      self.links side
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        112#u8, 111#u8, 111#u8, 108#u8, 47#u8, 109#u8, 97#u8, 99#u8
        ]))
  let f ← link.Link.stream l s
  let i ← lift (UScalar.cast .U16 round1)
  let f1 ← frame.Framed.word f i
  let head ← frame.Framed.word f1 sender
  let a ← Array.index_usize self.seen side
  let s1 ← lift (Array.to_slice a)
  let f2 ← frame.Framed.part head s1
  let f3 ← frame.Framed.part f2 message
  let f4 ← frame.Framed.part f3 more
  frame.Framed.secret 32#usize f4

/-- [ogive::making::{ogive::making::Run}::padded]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Run.padded
  (self : making.Run) (side : Std.Usize) (round1 : Std.Usize)
  (sender : Std.U16) (x : Slice Std.U8) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link)
      self.links side
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        112#u8, 111#u8, 111#u8, 108#u8, 47#u8, 112#u8, 97#u8, 100#u8
        ]))
  let f ← link.Link.stream l s
  let i ← lift (UScalar.cast .U16 round1)
  let f1 ← frame.Framed.word f i
  let f2 ← frame.Framed.word f1 sender
  let i1 := Slice.len x
  let out ← frame.Framed.stream f2 i1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s2 ← wipe.xor s1 x
  let v := deref_mut_back s2
  ok v

/-- [ogive::making::{ogive::making::Run}::close]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Run.close
  (self : making.Run) (side : Std.Usize) (round1 : Std.Usize)
  (sender : Std.U16) (x : Slice Std.U8) (more : Slice Std.U8) :
  Result making.Run
  := do
  let hidden ← making.Run.padded self side round1 sender x
  let s := alloc.vec.Vec.deref hidden
  let s1 := alloc.vec.Vec.deref hidden
  let w ← making.Run.mac self side round1 sender s1 more
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let v ← pack.join s s2
  massert (side < 2#usize)
  let (v1, index_mut_back) ← Array.index_mut_usize self.last side
  let a := index_mut_back v1
  let a1 ← Array.update a side v
  ok { self with last := a1 }

/-- [ogive::making::{ogive::making::Run}::holds]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Run.holds
  (self : making.Run) (side : Std.Usize) (round1 : Std.Usize)
  (sender : Std.U16) (b : Slice Std.U8) (more : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len b
  let «at» ← i - making.MAC
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := «at» }
  let w ← making.Run.mac self side round1 sender s more
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
      { start := «at» }
  wipe.same s1 s2

/-- [ogive::making::{ogive::making::Run}::fold]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Run.fold
  (self : making.Run) (side : Std.Usize) (round1 : Std.Usize) (lower : Bool)
  (theirs : Slice Std.U8) :
  Result making.Run
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        112#u8, 111#u8, 111#u8, 108#u8, 47#u8, 115#u8, 101#u8, 101#u8, 110#u8
        ]))
  let f ← frame.h params.Form.Three s
  let a ← Array.index_usize self.seen side
  let s1 ← lift (Array.to_slice a)
  let f1 ← frame.Framed.part f s1
  let i ← lift (UScalar.cast .U16 round1)
  let head ← frame.Framed.word f1 i
  let mine ← Array.index_usize self.last side
  let all ←
    if lower
    then
      do
      let s2 := alloc.vec.Vec.deref mine
      let f2 ← frame.Framed.part head s2
      frame.Framed.part f2 theirs
    else
      do
      let f2 ← frame.Framed.part head theirs
      let s2 := alloc.vec.Vec.deref mine
      frame.Framed.part f2 s2
  let a1 ← frame.Framed.public 64#usize all
  let a2 ← Array.update self.seen side a1
  massert (side < 2#usize)
  let (v, index_mut_back) ← Array.index_mut_usize self.last side
  let a3 := index_mut_back v
  let a4 ← Array.update a3 side (alloc.vec.Vec.new Std.U8)
  ok { self with seen := a2, last := a4 }

/-- [ogive::making::{ogive::making::Run}::chain]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Run.chain
  (self : making.Run) (side : Std.Usize) : Result (Slice Std.U8) := do
  let w ← Array.index_usize self.chains side
  let b ← switch.kept switch.Rule.Chains
  let i ← if b
          then ok (alloc.vec.Vec.len w)
          else ok 0#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) w
    { «end» := i }

/-- [ogive::making::{ogive::making::Run}::both]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Run.both (self : making.Run) : Result (alloc.vec.Vec Std.U8) := do
  let v ← Array.index_usize self.last 0#usize
  let s := alloc.vec.Vec.deref v
  let v1 ← Array.index_usize self.last 1#usize
  let s1 := alloc.vec.Vec.deref v1
  pack.join s s1

/-- [ogive::making::{ogive::making::Making}::beside]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.beside
  (self : making.Making) (side : Std.Usize) : Result Std.Usize := do
  let i ← self.at + 1#usize
  let i1 ← i + side
  i1 % 3#usize

/-- [ogive::making::{ogive::making::Making}::party]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.party
  (self : making.Making) (side : Std.Usize) : Result Std.U16 := do
  let i ← making.Making.beside self side
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
    self.places i

/-- [ogive::making::{ogive::making::Making}::next]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.next
  (self : making.Making) (run : Option making.Run)
  (message : alloc.vec.Vec Std.U8) :
  Result (core.result.Result making.Made Abort)
  := do
  let i ← self.round + 1#usize
  ok (core.result.Result.Ok (making.Made.Round { self with round := i, run }
    message))

/-- [ogive::making::{ogive::making::Making}::fold]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.fold
  (self : making.Making) (run : making.Run) (next : Slice Std.U8)
  (before : Slice Std.U8) :
  Result making.Run
  := do
  let i ← making.Making.beside self 0#usize
  let run1 ← making.Run.fold run 0#usize self.round (self.at < i) next
  let i1 ← making.Making.beside self 1#usize
  making.Run.fold run1 1#usize self.round (self.at < i1) before

/-- [ogive::making::{ogive::making::Making}::pool]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.pool
  (self : making.Making) (pid : Array Std.U8 64#usize)
  (toss : Array Std.U8 64#usize) (links : alloc.vec.Vec link.Link) :
  Result pool.Pool
  := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU16 self.places
  let a := Array.repeat 32#usize 0#u8
  let w ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let w1 ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pool.Kit.Insts.ZeroizeZeroize) (alloc.vec.Vec.new pool.Kit)
  let a1 := Array.repeat 32#usize 0#u8
  ok
    {
      gid := self.order.gid,
      i := self.i,
      pid,
      set := self.order.set,
      places := v,
      «at» := self.at,
      toss,
      links,
      shares := (alloc.vec.Vec.new rime.parts.Vector),
      attempts := self.order.attempts,
      next := 0#u16,
      common := w,
      kits := w1,
      counter := 0#u16,
      link := none,
      taken := a1
    }

/-- [ogive::making::{ogive::making::Making}::join]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.join
  (self : making.Making) (s : signer.Signer) (b : Slice Std.U8) :
  Result (core.result.Result making.Made Abort)
  := do
  let i := Slice.len b
  let i1 ← 4#usize * params.SEED
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← params.SEED * self.at
    let i3 ← self.at + 1#usize
    let i4 ← params.SEED * i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i2, «end» := i4 }
    let a := self.fresh
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := params.SEED }
    let b1 ← wipe.same s1 s2
    if b1
    then
      let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let pid ← making.Order.pid self.order s3 b
      let i5 ← lift (self.at ^^^ 1#usize)
      let i6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          self.places i5
      let l ← link.Link.new s i6 pid
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ l ] : Array link.Link
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let pool1 ← making.Making.pool self pid pid ret
      let v ← signer.Signer.scaled s
      let v1 ← alloc.vec.Vec.push pool1.shares v
      ok (core.result.Result.Ok (making.Made.Kept { pool1 with shares := v1 }))
    else ok (core.result.Result.Err Abort.Coordinator)

/-- [ogive::making::{ogive::making::Making}::open]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.open
  (self : making.Making) (b : Slice Std.U8) :
  Result (core.result.Result making.Made Abort)
  := do
  let i := Slice.len b
  let i1 ← 3#usize * 128#usize
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let a := self.fresh
    let first ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := params.SEED }
    let second ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
        { start := params.SEED }
    let a1 ← making.Order.digest self.order self.i 0#u8 first
    let s ← lift (Array.to_slice a1)
    let a2 ← making.Order.digest self.order self.i 1#u8 second
    let s1 ← lift (Array.to_slice a2)
    let own ← pack.join s s1
    let i2 ← 128#usize * self.at
    let i3 ← self.at + 1#usize
    let i4 ← 128#usize * i3
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i2, «end» := i4 }
    let s3 := alloc.vec.Vec.deref own
    let b1 ← wipe.same s2 s3
    if b1
    then
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 b
      let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 first
      making.Making.next { self with digests := v } none message
    else ok (core.result.Result.Err Abort.Coordinator)

/-- [ogive::making::{ogive::making::Making}::send]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.send
  (self : making.Making) (run : making.Run) (layer : Std.Usize) :
  Result (core.result.Result making.Made Abort)
  := do
  let i ← layer - 1#usize
  let w ← wires.Wires.settle run.wires i
  let bits ← wires.Wires.terms w layer
  let i1 ← self.round + 1#usize
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bits)
  let s1 ← switch.cheat self.at i1 0#usize s
  let v := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref v
  let w1 ← wires.Wires.keep w layer 0#usize s2
  let i2 ← self.round + 1#usize
  let s3 := alloc.vec.Vec.deref v
  let w2 ← making.Run.padded { run with wires := w1 } 0#usize i2 self.i s3
  let s4 := alloc.vec.Vec.deref w2
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
  massert (0#usize < 2#usize)
  let (v2, index_mut_back) ← Array.index_mut_usize run.last 0#usize
  let a := index_mut_back v2
  let a1 ← Array.update a 0#usize v1
  let message ← making.Run.both { run with wires := w1, last := a1 }
  making.Making.next self (some { run with wires := w1, last := a1 }) message

/-- [ogive::making::{ogive::making::Making}::derive]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.derive
  (self : making.Making) (s : signer.Signer) (b : Slice Std.U8) :
  Result (core.result.Result making.Made Abort)
  := do
  let i := Slice.len b
  let i1 ← 3#usize * params.SEED
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s1 := alloc.vec.Vec.deref self.places
    let s2 := alloc.vec.Vec.deref self.digests
    let b1 ← making.Order.opens self.order s1 0#u8 s2 b
    if b1
    then
      let s3 := alloc.vec.Vec.deref self.digests
      let pid ← making.Order.pid self.order s3 b
      let i2 ← making.Making.party self 0#usize
      let l ← link.Link.new s i2 pid
      let i3 ← making.Making.party self 1#usize
      let l1 ← link.Link.new s i3 pid
      let y ←
        lift (Std.Array.to_slice (Array.make 2#usize [ l, l1 ] : Array
          link.Link 2#usize))
      let ret := alloc.slice.Slice.into_vec y
      let p ← circuit.Program.new s.g.terms.row
      let i4 ← lift (core.convert.num.FromUsizeU16.from self.order.kits)
      let s4 := alloc.vec.Vec.deref ret
      let wires1 ← wires.Wires.new p self.at i4 s4
      let w ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          (alloc.vec.Vec.new Std.U8)
      let w1 ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          (alloc.vec.Vec.new Std.U8)
      let w2 ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          (alloc.vec.Vec.new Std.U8)
      let w3 ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          (alloc.vec.Vec.new Std.U8)
      making.Making.send self
        {
          pid,
          links := ret,
          wires := wires1,
          seen := (Array.make 2#usize [ pid, pid ]),
          last :=
            (Array.make 2#usize [
              alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8
              ]),
          chains := (Array.make 2#usize [ w, w1 ]),
          pairs := (Array.make 2#usize [ w2, w3 ])
        } 1#usize
    else ok (core.result.Result.Err Abort.Coordinator)

/-- [ogive::making::{ogive::making::Making}::prove]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.prove
  (self : making.Making) (run : making.Run) :
  Result (core.result.Result making.Made Abort)
  := do
  let w ← wires.Wires.settle run.wires run.wires.program.layers
  let s := alloc.vec.Vec.deref run.links
  let r ← prove.prover w s run.pid self.i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (levels, chain1) := val
    let i ← self.round + 1#usize
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut levels)
    let s2 ← switch.cheat self.at i 0#usize s1
    let i1 ← self.round + 1#usize
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut chain1)
    let s4 ← switch.cheat self.at i1 1#usize s3
    let i2 ← self.round + 1#usize
    let v := deref_mut_back s2
    let s5 := alloc.vec.Vec.deref v
    let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let run1 ← making.Run.close { run with wires := w } 0#usize i2 self.i s5 s6
    let i3 ← self.round + 1#usize
    let v1 := deref_mut_back1 s4
    let s7 := alloc.vec.Vec.deref v1
    let s8 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let run2 ← making.Run.close run1 1#usize i3 self.i s7 s8
    let message ← making.Run.both run2
    making.Making.next self (some run2) message
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      making.Made (core.convert.FromSame Abort) residual

/-- [ogive::making::{ogive::making::Making}::layer]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.layer
  (self : making.Making) (run : making.Run) (b : Slice Std.U8) :
  Result (core.result.Result making.Made Abort)
  := do
  let layer ← self.round - 2#usize
  let i := Slice.len b
  let i1 ← wires.Wires.len run.wires layer
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← making.Making.party self 1#usize
    let bits ← making.Run.padded run 1#usize self.round i2 b
    let s := alloc.vec.Vec.deref bits
    let w ← wires.Wires.keep run.wires layer 1#usize s
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let run1 ← making.Making.fold self { run with wires := w } s1 b
    if layer < run1.wires.program.layers
    then let i3 ← layer + 1#usize
         making.Making.send self run1 i3
    else making.Making.prove self run1

/-- [ogive::making::{ogive::making::Making}::swap]: loop body 0:
    Source: 'ogive/src/making.rs' -/
@[rust_loop_body]
def _root_.ogive.making.Making.swap_loop.body
  (i : Std.U16) (i1 : Std.Usize) (round1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (run : making.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × making.Run)
    making.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some side =>
    let w ← Array.index_usize run.pairs side
    let s := alloc.vec.Vec.deref w
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let sent ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i2 ← round1 + 1#usize
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sent)
    let s2 ← switch.cheat i1 i2 side s1
    let s3 ← making.Run.chain run side
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
    let more ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
    let i3 ← round1 + 1#usize
    let v2 := deref_mut_back s2
    let s4 := alloc.vec.Vec.deref v2
    let s5 := alloc.vec.Vec.deref more
    let r ← making.Run.close run side i3 i s4 s5
    ok (cont (iter1, r))

/-- [ogive::making::{ogive::making::Making}::swap]: loop 0:
    Source: 'ogive/src/making.rs' -/
@[rust_loop]
def _root_.ogive.making.Making.swap_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U16) (i1 : Std.Usize)
  (round1 : Std.Usize) (run : making.Run) :
  Result making.Run
  := do
  loop
    (fun (iter1, run1) => making.Making.swap_loop.body i i1 round1 iter1 run1)
    (iter, run)

/-- [ogive::making::{ogive::making::Making}::swap]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.swap
  (self : making.Making) (run : making.Run) (b : Slice Std.U8) :
  Result (core.result.Result making.Made Abort)
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from self.order.kits)
  let len ← prove.levels_len run.wires.program i
  let i1 := Slice.len b
  let i2 ← prove.CHAIN
  let i3 ← len + i2
  let i4 ← 2#usize * making.MAC
  let i5 ← i3 + i4
  if i1 != i5
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i6 ← len + making.MAC
    let before ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b { «end» := i6 }
    let i7 ← len + making.MAC
    let next ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i7 }
    let i8 ← making.Making.party self 1#usize
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let b1 ← making.Run.holds run 1#usize self.round i8 before s
    let i9 ← making.Making.party self 0#usize
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let b2 ← making.Run.holds run 0#usize self.round i9 next s1
    if b1 && b2
    then
      let i10 ← making.Making.party self 1#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) before
          { «end» := len }
      let levels ← making.Run.padded run 1#usize self.round i10 s2
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link)
          run.links 1#usize
      let i11 ← making.Making.party self 1#usize
      let s3 := alloc.vec.Vec.deref levels
      let r ← prove.second run.wires l run.pid i11 s3
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (chain1, pair) := val
        let i12 ← making.Making.party self 0#usize
        let i13 ← prove.CHAIN
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) next
            { «end» := i13 }
        let w ← making.Run.padded run 0#usize self.round i12 s4
        let l1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link)
            run.links 0#usize
        let i14 ← making.Making.party self 0#usize
        let w1 ← Array.index_usize (Array.make 2#usize [ chain1, w ]) 1#usize
        let s5 := alloc.vec.Vec.deref w1
        let r1 ← prove.first run.wires l1 run.pid i14 s5
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let run1 ←
            making.Making.fold self
              {
                run
                  with
                  chains := (Array.make 2#usize [ chain1, w ]),
                  pairs := (Array.make 2#usize [ pair, val1 ])
              } next before
          let run2 ←
            making.Making.swap_loop { start := 0#usize, «end» := 2#usize }
              self.i self.at self.round run1
          let message ← making.Run.both run2
          making.Making.next self (some run2) message
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            making.Made (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          making.Made (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Nobody)

/-- [ogive::making::{ogive::making::Making}::show]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.show
  (self : making.Making) (run : making.Run) (b : Slice Std.U8) :
  Result (core.result.Result making.Made Abort)
  := do
  let len ← prove.PAIR + making.MAC
  let i := Slice.len b
  let i1 ← 2#usize * len
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let before ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := len }
    let next ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := len }
    let i2 ← making.Making.party self 1#usize
    let s ← making.Run.chain run 1#usize
    let held ← making.Run.holds run 1#usize self.round i2 before s
    let i3 ← making.Making.party self 0#usize
    let s1 ← making.Run.chain run 0#usize
    let b1 ← making.Run.holds run 0#usize self.round i3 next s1
    if held && b1
    then
      let i4 ← making.Making.party self 0#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) next
          { «end» := prove.PAIR }
      let first ← making.Run.padded run 0#usize self.round i4 s2
      let i5 ← making.Making.party self 1#usize
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) before
          { «end» := prove.PAIR }
      let second ← making.Run.padded run 1#usize self.round i5 s3
      let s4 := alloc.vec.Vec.deref first
      let w ← Array.index_usize run.pairs 0#usize
      let s5 := alloc.vec.Vec.deref w
      let b2 ← prove.accepts s4 s5
      let w1 ← Array.index_usize run.pairs 1#usize
      let s6 := alloc.vec.Vec.deref w1
      let s7 := alloc.vec.Vec.deref second
      let b3 ← prove.accepts s6 s7
      if b2 && b3
      then
        let run1 ← making.Making.fold self run next before
        let a := self.fresh
        let s8 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
            { start := params.SEED }
        let r ← alloc.slice.Slice.to_vec core.clone.CloneU8 s8
        let i6 ← self.round + 1#usize
        let (s9, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut r)
        let s10 ← switch.cheat self.at i6 2#usize s9
        let i7 ← self.round + 1#usize
        let r1 := deref_mut_back s10
        let s11 := alloc.vec.Vec.deref r1
        let s12 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let w2 ← making.Run.mac run1 0#usize i7 self.i s11 s12
        let i8 ← self.round + 1#usize
        let s13 := alloc.vec.Vec.deref r1
        let s14 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let w3 ← making.Run.mac run1 1#usize i8 self.i s13 s14
        let w4 ← Array.index_usize (Array.make 2#usize [ w2, w3 ]) 0#usize
        let s15 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w4 ()
        let w5 ← Array.index_usize (Array.make 2#usize [ w2, w3 ]) 1#usize
        let s16 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w5 ()
        let v ← pack.join s15 s16
        let s17 := alloc.vec.Vec.deref v
        let s18 := alloc.vec.Vec.deref r1
        let message ← pack.join s17 s18
        making.Making.next self (some run1) message
      else
        let b4 ← switch.kept switch.Rule.Proof
        if b4
        then ok (core.result.Result.Err Abort.Nobody)
        else
          let run1 ← making.Making.fold self run next before
          let a := self.fresh
          let s8 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
              { start := params.SEED }
          let r ← alloc.slice.Slice.to_vec core.clone.CloneU8 s8
          let i6 ← self.round + 1#usize
          let (s9, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut r)
          let s10 ← switch.cheat self.at i6 2#usize s9
          let i7 ← self.round + 1#usize
          let r1 := deref_mut_back s10
          let s11 := alloc.vec.Vec.deref r1
          let s12 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let w2 ← making.Run.mac run1 0#usize i7 self.i s11 s12
          let i8 ← self.round + 1#usize
          let s13 := alloc.vec.Vec.deref r1
          let s14 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let w3 ← making.Run.mac run1 1#usize i8 self.i s13 s14
          let w4 ← Array.index_usize (Array.make 2#usize [ w2, w3 ]) 0#usize
          let s15 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w4 ()
          let w5 ← Array.index_usize (Array.make 2#usize [ w2, w3 ]) 1#usize
          let s16 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w5 ()
          let v ← pack.join s15 s16
          let s17 := alloc.vec.Vec.deref v
          let s18 := alloc.vec.Vec.deref r1
          let message ← pack.join s17 s18
          making.Making.next self (some run1) message
    else ok (core.result.Result.Err Abort.Nobody)

/-- [ogive::making::{ogive::making::Making}::keep]: loop body 0:
    Source: 'ogive/src/making.rs' -/
@[rust_loop_body]
def _root_.ogive.making.Making.keep_loop.body
  (self : making.Making) (run : making.Run) (b : Slice Std.U8)
  (strings : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (making.Making
    × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, fine))
  | some side =>
    let i ← making.Making.beside self side
    let «at» ← params.SEED * i
    let i1 ← 1#usize - side
    let «from» ← making.MAC * i1
    let i2 ← making.Making.party self side
    let i3 ← «at» + params.SEED
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) strings { start := «at», «end» := i3 }
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let mac ← making.Run.mac run side self.round i2 s s1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) mac ()
    let i4 ← «from» + making.MAC
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «from», «end» := i4 }
    let b1 ← wipe.same s2 s3
    ok (cont (iter1, fine && b1))

/-- [ogive::making::{ogive::making::Making}::keep]: loop 0:
    Source: 'ogive/src/making.rs' -/
@[rust_loop]
def _root_.ogive.making.Making.keep_loop
  (iter : core.ops.range.Range Std.Usize) (self : making.Making)
  (run : making.Run) (b : Slice Std.U8) (strings : Slice Std.U8) (fine : Bool)
  :
  Result (making.Making × Bool)
  := do
  loop
    (fun (iter1, fine1) => making.Making.keep_loop.body self run b strings
      iter1 fine1)
    (iter, fine)

/-- [ogive::making::{ogive::making::Making}::keep]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.keep
  (self : making.Making) (s : signer.Signer) (run : making.Run)
  (b : Slice Std.U8) :
  Result (core.result.Result making.Made Abort)
  := do
  let i := Slice.len b
  let i1 ← 2#usize * making.MAC
  let i2 ← 3#usize * params.SEED
  let i3 ← i1 + i2
  if i != i3
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i4 ← 2#usize * making.MAC
    let strings ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i4 }
    let (self1, fine) ←
      making.Making.keep_loop { start := 0#usize, «end» := 2#usize } self run b
        strings true
    if fine
    then
      let s1 := alloc.vec.Vec.deref self1.places
      let s2 := alloc.vec.Vec.deref self1.digests
      let b1 ← making.Order.opens self1.order s1 1#u8 s2 strings
      if b1
      then
        let s3 ←
          lift (Array.to_slice
            (Array.make 5#usize [ 99#u8, 111#u8, 105#u8, 110#u8, 115#u8 ]))
        let f ← frame.h params.Form.Three s3
        let s4 ← lift (Array.to_slice run.pid)
        let f1 ← frame.Framed.part f s4
        let f2 ← frame.Framed.part f1 strings
        let toss ← frame.Framed.public 64#usize f2
        let pool1 ← making.Making.pool self1 run.pid toss run.links
        let i5 ← making.Making.party self1 1#usize
        let v ← signer.Signer.triple s self1.order.set i5
        let v1 ← alloc.vec.Vec.push pool1.shares v
        let i6 ← making.Making.party self1 0#usize
        let v2 ← signer.Signer.triple s self1.order.set i6
        let v3 ← alloc.vec.Vec.push v1 v2
        let w ← signer.Signer.common s run.pid self1.order.set
        let w1 ← wires.Wires.kits run.wires
        ok (core.result.Result.Ok (making.Made.Kept
          { pool1 with shares := v3, common := w, kits := w1 }))
      else ok (core.result.Result.Err Abort.Coordinator)
    else ok (core.result.Result.Err Abort.Nobody)

/-- [ogive::making::{ogive::making::Making}::later]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.later
  (self : making.Making) (s : signer.Signer) (run : making.Run)
  (b : Slice Std.U8) :
  Result (core.result.Result making.Made Abort)
  := do
  let i ← run.wires.program.layers + 2#usize
  if self.round <= i
  then making.Making.layer self run b
  else
    let i1 ← run.wires.program.layers + 3#usize
    if self.round = i1
    then making.Making.swap self run b
    else
      let i2 ← run.wires.program.layers + 4#usize
      if self.round = i2
      then making.Making.show self run b
      else making.Making.keep self s run b

/-- [ogive::making::{ogive::making::Making}::step]:
    Source: 'ogive/src/making.rs' -/
def _root_.ogive.making.Making.step
  (self : making.Making) (s : signer.Signer) (request : Slice Std.U8) :
  Result (core.result.Result making.Made Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 s.g.gid
      self.order.gid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    if s.i != self.i
    then ok (core.result.Result.Err Abort.Refused)
    else
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          params.Form.Insts.CoreCmpPartialEqForm self.order.form
          params.Form.Three
      if b1
      then making.Making.join self s request
      else
        let (o, o1) := core.option.Option.take self.run
        match o with
        | none =>
          if self.round = 1#usize
          then making.Making.open { self with run := o1 } request
          else making.Making.derive { self with run := o1 } s request
        | some run => making.Making.later { self with run := o1 } s run request

end ogive
