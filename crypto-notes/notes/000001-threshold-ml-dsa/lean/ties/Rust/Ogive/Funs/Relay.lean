-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Circuit
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.Making
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Prove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::relay::three]: loop body 0:
    Source: 'ogive/src/relay.rs' -/
@[rust_loop_body]
def _root_.ogive.relay.three_loop.body
  (kits : Std.Usize) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 3#usize))) (alloc.vec.Vec (Array Std.Usize 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some layer =>
    let i2 ←
      circuit.Program.width
        {
          ops := v,
          layer := v1,
          fresh := i,
          layers := i1,
          gates := v2,
          masks := v3,
          verdicts := v4,
          none := v5
        } layer
    let i3 ← i2 * kits
    let i4 ← i3 / 8#usize
    let out1 ←
      alloc.vec.Vec.push out (Array.make 3#usize [ i4, 0#usize, 0#usize ] :
        Array Std.Usize 3#usize)
    ok (cont (iter1, out1))

/-- [ogive::relay::three]: loop 0:
    Source: 'ogive/src/relay.rs' -/
@[rust_loop]
def _root_.ogive.relay.three_loop
  (iter : core.ops.range.Range Std.Usize) (kits : Std.Usize)
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (out : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 3#usize))
  := do
  loop
    (fun (iter1, out1) => relay.three_loop.body kits v v1 i i1 v2 v3 v4 v5
      iter1 out1)
    (iter, out)

/-- [ogive::relay::three]:
    Source: 'ogive/src/relay.rs' -/
def _root_.ogive.relay.three
  (g : group.Group) (kits : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 3#usize))
  := do
  let program ← circuit.Program.new g.terms.row
  let y ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [
         Array.make 3#usize [ 0#usize, 0#usize, 128#usize ],
         Array.make 3#usize [ 0#usize, 0#usize, params.SEED ]
         ] : Array (Array Std.Usize 3#usize) 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i ← program.layers + 1#usize
  let out ←
    relay.three_loop { start := 1#usize, «end» := i } kits program.ops
      program.layer program.fresh program.layers program.gates program.masks
      program.verdicts program.none ret
  let i1 ← prove.levels_len program kits
  let i2 ← i1 + making.MAC
  let i3 ← prove.CHAIN
  let i4 ← i3 + making.MAC
  let out1 ←
    alloc.vec.Vec.push out (Array.make 3#usize [ i2, i4, 0#usize ] : Array
      Std.Usize 3#usize)
  let i5 ← prove.PAIR + making.MAC
  let i6 ← prove.PAIR + making.MAC
  let out2 ←
    alloc.vec.Vec.push out1 (Array.make 3#usize [ i5, i6, 0#usize ] : Array
      Std.Usize 3#usize)
  alloc.vec.Vec.push out2
    (Array.make 3#usize [ making.MAC, making.MAC, params.SEED ] : Array
    Std.Usize 3#usize)

/-- [ogive::relay::{ogive::relay::PoolRelay}::begin]:
    Source: 'ogive/src/relay.rs' -/
def _root_.ogive.relay.PoolRelay.begin
  (g : group.Group) (s : Std.U16) (attempts : Std.U16) (kits : Std.U16) :
  Result (core.result.Result (relay.PoolRelay × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ←
    making.Order.fits
      { form := g.terms.form, gid := g.gid, set := s, attempts, kits } 
      g.terms
  if b
  then
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        params.Form.Insts.CoreCmpPartialEqForm g.terms.form params.Form.Three
    if b1
    then
      if kits != 0#u16
      then ok (core.result.Result.Err Abort.Refused)
      else
        let b2 ←
          params.Form.Insts.CoreCmpPartialEqForm.eq g.terms.form
            params.Form.Three
        let lens ←
          if b2
          then
            do
            let i ← lift (core.convert.num.FromUsizeU16.from kits)
            relay.three g i
          else
            do
            let y ←
              lift (Std.Array.to_slice
                (Array.make 1#usize [
                   Array.make 3#usize [ 0#usize, 0#usize, params.SEED ]
                   ] : Array (Array Std.Usize 3#usize) 1#usize))
            ok (alloc.slice.Slice.into_vec y)
        let request ←
          making.Order.bytes
            { form := g.terms.form, gid := g.gid, set := s, attempts, kits }
        let places ← link.places g.terms s
        let a := Array.repeat 64#usize 0#u8
        ok (core.result.Result.Ok
          ({
             order :=
               { form := g.terms.form, gid := g.gid, set := s, attempts, kits },
             places,
             lens,
             round := 0#usize,
             digests := (alloc.vec.Vec.new Std.U8),
             pid := a
           }, request))
    else
      let b2 ←
        params.Form.Insts.CoreCmpPartialEqForm.eq g.terms.form
          params.Form.Three
      let lens ←
        if b2
        then
          do
          let i ← lift (core.convert.num.FromUsizeU16.from kits)
          relay.three g i
        else
          do
          let y ←
            lift (Std.Array.to_slice
              (Array.make 1#usize [
                 Array.make 3#usize [ 0#usize, 0#usize, params.SEED ]
                 ] : Array (Array Std.Usize 3#usize) 1#usize))
          ok (alloc.slice.Slice.into_vec y)
      let request ←
        making.Order.bytes
          { form := g.terms.form, gid := g.gid, set := s, attempts, kits }
      let places ← link.places g.terms s
      let a := Array.repeat 64#usize 0#u8
      ok (core.result.Result.Ok
        ({
           order :=
             { form := g.terms.form, gid := g.gid, set := s, attempts, kits },
           places,
           lens,
           round := 0#usize,
           digests := (alloc.vec.Vec.new Std.U8),
           pid := a
         }, request))
  else ok (core.result.Result.Err Abort.Refused)

/-- [ogive::relay::{ogive::relay::PoolRelay}::places]:
    Source: 'ogive/src/relay.rs' -/
def _root_.ogive.relay.PoolRelay.impl.places
  (self : relay.PoolRelay) : Result (Slice Std.U16) := do
  ok (alloc.vec.Vec.deref self.places)

/-- [ogive::relay::{ogive::relay::PoolRelay}::finished]:
    Source: 'ogive/src/relay.rs' -/
def _root_.ogive.relay.PoolRelay.finished (self : relay.PoolRelay) : Result Bool := do
  let i := alloc.vec.Vec.len self.lens
  ok (self.round = i)

/-- [ogive::relay::{ogive::relay::PoolRelay}::note]:
    Source: 'ogive/src/relay.rs' -/
def _root_.ogive.relay.PoolRelay.note
  (self : relay.PoolRelay) (all : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × relay.PoolRelay)
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      self.order.form params.Form.Three
  if b
  then
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let a ← making.Order.pid self.order s all
    ok (core.result.Result.Ok (), { self with pid := a })
  else
    if self.round = 0#usize
    then
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 all
      if self.round = 1#usize
      then
        let s := alloc.vec.Vec.deref v
        let a ← making.Order.pid self.order s all
        ok (core.result.Result.Ok (), { self with digests := v, pid := a })
      else ok (core.result.Result.Ok (), { self with digests := v })
    else
      let b1 ← core.slice.Slice.is_empty all
      if b1
      then
        if self.round = 1#usize
        then
          let s := alloc.vec.Vec.deref self.digests
          let a ← making.Order.pid self.order s all
          ok (core.result.Result.Ok (), { self with pid := a })
        else ok (core.result.Result.Ok (), self)
      else
        let s := alloc.vec.Vec.deref self.places
        let i ← lift (core.convert.num.FromU8Bool.from (self.round > 1#usize))
        let s1 := alloc.vec.Vec.deref self.digests
        let b2 ← making.Order.opens self.order s i s1 all
        if b2
        then
          if self.round = 1#usize
          then
            let s2 := alloc.vec.Vec.deref self.digests
            let a ← making.Order.pid self.order s2 all
            ok (core.result.Result.Ok (), { self with pid := a })
          else ok (core.result.Result.Ok (), self)
        else ok (core.result.Result.Err Abort.Nobody, self)

/-- [ogive::relay::{ogive::relay::PoolRelay}::common]: loop body 0:
    Source: 'ogive/src/relay.rs' -/
@[rust_loop_body]
def _root_.ogive.relay.PoolRelay.common_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (own : Std.Usize) (wide : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (core.result.Result (alloc.vec.Vec Std.U8) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok all))
  | some a =>
    let v ← Slice.index_usize replies a
    let i := alloc.vec.Vec.len v
    let i1 ← own + wide
    if i != i1
    then ok (done (core.result.Result.Err Abort.Malformed))
    else
      let v1 ← Slice.index_usize replies a
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v1 { start := own }
      let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
      ok (cont (iter1, all1))

/-- [ogive::relay::{ogive::relay::PoolRelay}::common]: loop 0:
    Source: 'ogive/src/relay.rs' -/
@[rust_loop]
def _root_.ogive.relay.PoolRelay.common_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (own : Std.Usize) (wide : Std.Usize)
  (all : alloc.vec.Vec Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  loop
    (fun (iter1, all1) => relay.PoolRelay.common_loop.body replies own wide
      iter1 all1)
    (iter, all)

/-- [ogive::relay::{ogive::relay::PoolRelay}::common]:
    Source: 'ogive/src/relay.rs' -/
def _root_.ogive.relay.PoolRelay.common
  (replies : Slice (alloc.vec.Vec Std.U8)) (own : Std.Usize) (wide : Std.Usize)
  :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len replies
  relay.PoolRelay.common_loop { start := 0#usize, «end» := i } replies own wide
    (alloc.vec.Vec.new Std.U8)

/-- [ogive::relay::{ogive::relay::PoolRelay}::round]: loop body 0:
    Source: 'ogive/src/relay.rs' -/
@[rust_loop_body]
def _root_.ogive.relay.PoolRelay.impl.round_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize) (next : Std.Usize)
  (before : Std.Usize) (all : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← a + n
    let i1 ← i - 1#usize
    let i2 ← i1 % n
    let v ← Slice.index_usize replies i2
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := next }
    let i3 ← a + 1#usize
    let i4 ← i3 % n
    let v1 ← Slice.index_usize replies i4
    let i5 ← next + before
    let y ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := next, «end» := i5 }
    let v2 ← pack.join x y
    let s := alloc.vec.Vec.deref v2
    let s1 := alloc.vec.Vec.deref all
    let v3 ← pack.join s s1
    let out1 ← alloc.vec.Vec.push out v3
    ok (cont (iter1, out1))

/-- [ogive::relay::{ogive::relay::PoolRelay}::round]: loop 0:
    Source: 'ogive/src/relay.rs' -/
@[rust_loop]
def _root_.ogive.relay.PoolRelay.impl.round_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize) (next : Std.Usize)
  (before : Std.Usize) (all : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => relay.PoolRelay.impl.round_loop.body replies n next
      before all iter1 out1)
    (iter, out)

/-- [ogive::relay::{ogive::relay::PoolRelay}::round]:
    Source: 'ogive/src/relay.rs' -/
def _root_.ogive.relay.PoolRelay.impl.round
  (self : relay.PoolRelay) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    relay.PoolRelay)
  := do
  let n := alloc.vec.Vec.len self.places
  let b ← relay.PoolRelay.finished self
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let i := Slice.len replies
    if i != n
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.Usize 3#usize)) self.lens self.round
      let next ← Array.index_usize a 0#usize
      let before ← Array.index_usize a 1#usize
      let wide ← Array.index_usize a 2#usize
      let i1 ← next + before
      let r ← relay.PoolRelay.common replies i1 wide
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref val
        let (r1, self1) ← relay.PoolRelay.note self s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let out ←
            relay.PoolRelay.impl.round_loop { start := 0#usize, «end» := n }
              replies n next before val (alloc.vec.Vec.new (alloc.vec.Vec
              Std.U8))
          let i2 ← self1.round + 1#usize
          ok (core.result.Result.Ok out, { self1 with round := i2 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              Abort) residual
          ok (r2, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
        ok (r1, self)

/-- [ogive::relay::{ogive::relay::PoolRelay}::seen]:
    Source: 'ogive/src/relay.rs' -/
def _root_.ogive.relay.PoolRelay.seen
  (self : relay.PoolRelay) : Result (core.result.Result seen.Seen Abort) := do
  let b ← relay.PoolRelay.finished self
  if b
  then
    ok (core.result.Result.Ok
      {
        gid := self.order.gid,
        pid := self.pid,
        set := self.order.set,
        places := self.places,
        attempts := self.order.attempts,
        kits := self.order.kits
      })
  else ok (core.result.Result.Err Abort.Refused)

end ogive
