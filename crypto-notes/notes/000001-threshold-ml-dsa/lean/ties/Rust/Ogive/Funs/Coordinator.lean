-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Block
import Rust.Ogive.Funs.Group
import Rust.Ogive.Funs.Halves
import Rust.Ogive.Funs.Keeper
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.List
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Wipe
import Rust.Std.Extra.VecAppend
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::new]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.new
  (g : group.Group) (set : Std.U16) :
  Result (core.result.Result coordinator.Coordinator Abort)
  := do
  let b ← group.Group.serves g set
  if b
  then
    let places ← link.places g.terms set
    ok (core.result.Result.Ok
      {
        g,
        set,
        places,
        pools := (alloc.vec.Vec.new coordinator.Known),
        free := (alloc.vec.Vec.new coordinator.Opened),
        named := (alloc.vec.Vec.new (Array Std.U8 16#usize))
      })
  else ok (core.result.Result.Err Abort.Refused)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::group]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.group
  (self : coordinator.Coordinator) : Result group.Group := do
  ok self.g

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::places]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.impl.places
  (self : coordinator.Coordinator) : Result (Slice Std.U16) := do
  ok (alloc.vec.Vec.deref self.places)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::free]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.impl.free
  (self : coordinator.Coordinator) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.free)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::pool]: loop body 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Coordinator.pool_loop.body
  (self : coordinator.Coordinator) («name» : Array Std.U8 16#usize)
  («at» : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec coordinator.Known) ×
    Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.pools
  if «at» < i
  then
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) self.pools «at»
    let a ← list.name_of k.seen.pid
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a «name»
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done (self.pools, «at»))
  else ok (done (self.pools, «at»))

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::pool]: loop 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Coordinator.pool_loop
  (self : coordinator.Coordinator) («name» : Array Std.U8 16#usize)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec coordinator.Known) × Std.Usize)
  := do
  loop
    (fun at1 => coordinator.Coordinator.pool_loop.body self «name» at1)
    «at»

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::pool]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.pool
  (self : coordinator.Coordinator) («name» : Array Std.U8 16#usize) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let (v, «at») ← coordinator.Coordinator.pool_loop self «name» 0#usize
  let i := alloc.vec.Vec.len v
  if «at» < i
  then ok (core.result.Result.Ok «at»)
  else ok (core.result.Result.Err Abort.Refused)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::keep]: loop body 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Coordinator.keep_loop.body
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) («name» : Array Std.U8 16#usize)
  (iter : core.ops.range.Range Std.Usize) (new : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done new)
  | some «at» =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        16#usize)) v «at»
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a «name»
    ok (cont (iter1, new && b))

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::keep]: loop 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Coordinator.keep_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) («name» : Array Std.U8 16#usize)
  (new : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, new1) => coordinator.Coordinator.keep_loop.body v «name» iter1
      new1)
    (iter, new)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::keep]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.keep
  (self : coordinator.Coordinator) (seen1 : seen.Seen) :
  Result ((core.result.Result (Array Std.U8 16#usize) Abort) ×
    coordinator.Coordinator)
  := do
  let «name» ← list.name_of seen1.pid
  let i := alloc.vec.Vec.len self.named
  let new ←
    coordinator.Coordinator.keep_loop { start := 0#usize, «end» := i }
      self.named «name» true
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 seen1.gid
      self.g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    if seen1.set != self.set
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      if new
      then
        let i1 := alloc.vec.Vec.len self.named
        let i2 ← keeper.NAMES
        if i1 >= i2
        then ok (core.result.Result.Err Abort.Refused, self)
        else
          let v ← alloc.vec.Vec.push self.named «name»
          let v1 ←
            alloc.vec.Vec.push self.pools
              ({
                 seen := seen1,
                 next := 0#u16,
                 counter := 0#u16,
                 taken := (alloc.vec.Vec.new Std.U8)
               } : coordinator.Known)
          ok (core.result.Result.Ok «name»,
            { self with pools := v1, named := v })
      else ok (core.result.Result.Err Abort.Refused, self)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::forget]: loop body 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Coordinator.forget_loop.body
  («name» : Array Std.U8 16#usize) (v : alloc.vec.Vec coordinator.Opened)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec coordinator.Opened) × Std.Usize)
    (alloc.vec.Vec coordinator.Opened))
  := do
  if «at» > 0#usize
  then
    let at1 ← «at» - 1#usize
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Opened) v at1
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 o.pool «name»
    if b
    then let (_, v1) ← alloc.vec.Vec.remove Global v at1
         ok (cont (v1, at1))
    else ok (cont (v, at1))
  else ok (done v)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::forget]: loop 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Coordinator.forget_loop
  (v : alloc.vec.Vec coordinator.Opened) («name» : Array Std.U8 16#usize)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec coordinator.Opened)
  := do
  loop
    (fun (v1, at1) => coordinator.Coordinator.forget_loop.body «name» v1 at1)
    (v, «at»)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::forget]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.forget
  (self : coordinator.Coordinator) («name» : Array Std.U8 16#usize) :
  Result coordinator.Coordinator
  := do
  let «at» := alloc.vec.Vec.len self.free
  let v ← coordinator.Coordinator.forget_loop self.free «name» «at»
  let r ← coordinator.Coordinator.pool { self with free := v } «name»
  match r with
  | core.result.Result.Ok at1 =>
    let (_, v1) ← alloc.vec.Vec.remove Global self.pools at1
    ok { self with pools := v1, free := v }
  | core.result.Result.Err _ => ok { self with free := v }

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::keeps]: loop body 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Coordinator.keeps_loop.body
  (self : coordinator.Coordinator) (attempts : Slice coordinator.Opened)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let o1 ← Slice.index_usize attempts k
    let r ← coordinator.Coordinator.pool self o1.pool
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, all && b))

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::keeps]: loop 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Coordinator.keeps_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (attempts : Slice coordinator.Opened) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => coordinator.Coordinator.keeps_loop.body self attempts
      iter1 all1)
    (iter, all)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::keeps]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.keeps
  (self : coordinator.Coordinator) (attempts : Slice coordinator.Opened) :
  Result Bool
  := do
  let i := Slice.len attempts
  coordinator.Coordinator.keeps_loop { start := 0#usize, «end» := i } self
    attempts true

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::put_back]: loop body 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Coordinator.put_back_loop.body
  (self : coordinator.Coordinator) (later : alloc.vec.Vec coordinator.Opened)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec coordinator.Opened) × Std.Usize)
    (alloc.vec.Vec coordinator.Opened))
  := do
  if «at» > 0#usize
  then
    let at1 ← «at» - 1#usize
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Opened) later at1
    let r ← coordinator.Coordinator.pool self o.pool
    let b ← core.result.Result.is_err r
    if b
    then
      let (_, later1) ← alloc.vec.Vec.remove Global later at1
      ok (cont (later1, at1))
    else ok (cont (later, at1))
  else ok (done later)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::put_back]: loop 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Coordinator.put_back_loop
  (self : coordinator.Coordinator) (later : alloc.vec.Vec coordinator.Opened)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec coordinator.Opened)
  := do
  loop
    (fun (later1, at1) => coordinator.Coordinator.put_back_loop.body self
      later1 at1)
    (later, «at»)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::put_back]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.put_back
  (self : coordinator.Coordinator) (later : alloc.vec.Vec coordinator.Opened) :
  Result coordinator.Coordinator
  := do
  let «at» := alloc.vec.Vec.len later
  let later1 ← coordinator.Coordinator.put_back_loop self later «at»
  let (later2, _) ← alloc.vec.Vec.append Global later1 self.free
  ok { self with free := later2 }

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::left]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.left
  (self : coordinator.Coordinator) («name» : Array Std.U8 16#usize) :
  Result (core.result.Result (Std.Usize × Std.Usize) Abort)
  := do
  let r ← coordinator.Coordinator.pool self «name»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) self.pools val
    let i ← x.seen.attempts - x.next
    let i1 ← lift (core.convert.num.FromUsizeU16.from i)
    let i2 ← x.seen.kits - x.counter
    let i3 ← lift (core.convert.num.FromUsizeU16.from i2)
    ok (core.result.Result.Ok (i1, i3))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Std.Usize × Std.Usize) (core.convert.FromSame Abort) residual

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::commit]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.commit
  (self : coordinator.Coordinator) («name» : Array Std.U8 16#usize)
  (count : Std.Usize) :
  Result ((core.result.Result (coordinator.Stocking × (alloc.vec.Vec Std.U8))
    Abort) × coordinator.Coordinator)
  := do
  let r ← coordinator.Coordinator.pool self «name»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if count < 1#usize
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      if count > params.BLOCK
      then ok (core.result.Result.Err Abort.Refused, self)
      else
        let r1 ← coordinator.Coordinator.left self «name»
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (i, _) := val1
          if count > i
          then ok (core.result.Result.Err Abort.Refused, self)
          else
            let f ← group.Group.form self.g
            let links ←
              core.cmp.PartialEq.ne.trait_default
                params.Form.Insts.CoreCmpPartialEqForm f params.Form.Three
            let (x, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                coordinator.Known) self.pools val
            let i1 ← lift (UScalar.cast .U16 count)
            let i2 ← x.next + i1
            let request ← block.put_head «name» x.next count
            let v := index_mut_back { x with next := i2 }
            ok (core.result.Result.Ok
              ({
                 pid := x.seen.pid,
                 first := x.next,
                 count,
                 links,
                 cms := (alloc.vec.Vec.new Std.U8),
                 sums := (alloc.vec.Vec.new Std.U8),
                 taken := (alloc.vec.Vec.new Std.U8)
               }, request), { self with pools := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (coordinator.Stocking × (alloc.vec.Vec Std.U8))
              (core.convert.FromSame Abort) residual
          ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Stocking × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
    ok (r1, self)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::lengths]: loop body 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Coordinator.lengths_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result Unit
    Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ()))
  | some «at» =>
    let v ← Slice.index_usize replies «at»
    let i := alloc.vec.Vec.len v
    if i != len
    then ok (done (core.result.Result.Err Abort.Malformed))
    else ok (cont iter1)

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::lengths]: loop 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Coordinator.lengths_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  loop
    (fun iter1 => coordinator.Coordinator.lengths_loop.body replies len iter1)
    iter

/-- [ogive::coordinator::{ogive::coordinator::Coordinator}::lengths]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Coordinator.lengths
  (self : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len replies
  let i1 := alloc.vec.Vec.len self.places
  if i != i1
  then ok (core.result.Result.Err Abort.Refused)
  else
    let i2 := Slice.len replies
    coordinator.Coordinator.lengths_loop { start := 0#usize, «end» := i2 }
      replies len

/-- [ogive::coordinator::part]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.part
  (c : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) (j : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let r ← group.Group.row c.g
  let len ← halves.half_len r
  let r1 ← group.Group.row c.g
  let v ← Slice.index_usize replies «at»
  let i ← len * j
  let i1 ← 64#usize + i
  let i2 ← j + 1#usize
  let i3 ← len * i2
  let i4 ← 64#usize + i3
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := i1, «end» := i4 }
  halves.take_half r1 s

/-- [ogive::coordinator::sum]: loop body 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.sum_loop.body
  (row : params.Row) (y : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) x p
    let i1 ← lift (core.convert.num.FromU32U16.from i)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) y p
    let i3 ← lift (core.convert.num.FromU32U16.from i2)
    let i4 ← params.Row.modulus row
    let i5 ← halves.add i1 i3 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16) x
        p
    let i6 ← lift (UScalar.cast .U16 i5)
    let x1 := index_mut_back i6
    ok (cont (iter1, x1))

/-- [ogive::coordinator::sum]: loop 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.sum_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (x : alloc.vec.Vec Std.U16) (y : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, x1) => coordinator.sum_loop.body row y iter1 x1)
    (iter, x)

/-- [ogive::coordinator::sum]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.sum
  (c : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8))
  (m : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let row ← group.Group.row c.g
  let f ← group.Group.form c.g
  let «from» ← halves.sources f
  let i ← m % 2#usize
  let a ← Array.index_usize «from» i
  let i1 ← Array.index_usize a 0#usize
  let i2 ← m / 2#usize
  let r ← coordinator.part c replies i1 i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i3 ← m % 2#usize
    let a1 ← Array.index_usize «from» i3
    let i4 ← Array.index_usize a1 1#usize
    let i5 ← m / 2#usize
    let r1 ← coordinator.part c replies i4 i5
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i6 ← params.HALF_W
      let x ←
        coordinator.sum_loop { start := 0#usize, «end» := i6 } row val val1
      let s := alloc.vec.Vec.deref x
      let out ← halves.put_half row s (alloc.vec.Vec.new Std.U8)
      ok (core.result.Result.Ok out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [ogive::coordinator::sums]: loop body 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.sums_loop.body
  (c : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (core.result.Result (alloc.vec.Vec Std.U8) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some m =>
    let r ← coordinator.sum c replies m
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (done r1)

/-- [ogive::coordinator::sums]: loop 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.sums_loop
  (iter : core.ops.range.Range Std.Usize) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  loop
    (fun (iter1, out1) => coordinator.sums_loop.body c replies iter1 out1)
    (iter, out)

/-- [ogive::coordinator::sums]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.sums
  (c : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i ← 2#usize * count
  coordinator.sums_loop { start := 0#usize, «end» := i } c replies
    (alloc.vec.Vec.new Std.U8)

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::known]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Stocking.known
  (self : coordinator.Stocking) (c : coordinator.Coordinator) :
  Result (core.result.Result Unit Abort)
  := do
  let a ← list.name_of self.pid
  let r ← coordinator.Coordinator.pool c a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) c.pools val
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 k.seen.pid
        self.pid
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::committed]: loop body 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Stocking.committed_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some «at» =>
    let v1 ← Slice.index_usize replies «at»
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v1 { «end» := 64#usize }
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    ok (cont (iter1, v2))

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::committed]: loop 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Stocking.committed_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => coordinator.Stocking.committed_loop0.body replies iter1
      v1)
    (iter, v)

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::committed]: loop body 1:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Stocking.committed_loop1.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, out))
  | some «at» =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out «at»
    let i ← lift («at» ^^^ 2#usize)
    let v2 ← Slice.index_usize replies i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v2 { start := len }
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
    let i1 ← lift («at» ^^^ 2#usize)
    let v4 ← Slice.index_usize replies i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v4 { start := len }
    let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
    let out1 := index_mut_back v3
    ok (cont (iter1, v5, out1))

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::committed]: loop 1:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Stocking.committed_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, v1, out1) => coordinator.Stocking.committed_loop1.body replies
      len iter1 v1 out1)
    (iter, v, out)

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::committed]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Stocking.committed
  (self : coordinator.Stocking) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Stocking × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let r ← coordinator.Stocking.known self c
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← alloc.vec.Vec.is_empty Global self.cms
    if b
    then
      let r1 ← group.Group.row c.g
      let i ← halves.half_len r1
      let i1 ← self.count * i
      let len ← 64#usize + i1
      let i2 ← lift (core.convert.num.FromUsizeBool.from self.links)
      let i3 ← 32#usize * i2
      let i4 ← len + i3
      let r2 ← coordinator.Coordinator.lengths c replies i4
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ← coordinator.sums c replies self.count
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s := alloc.vec.Vec.deref val
          let v ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.sums s
          let a ← list.name_of self.pid
          let all ← block.put_head a self.first self.count
          let i5 := Slice.len replies
          let v1 ←
            coordinator.Stocking.committed_loop0
              { start := 0#usize, «end» := i5 } self.cms replies
          let s1 := alloc.vec.Vec.deref v1
          let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s1
          let s2 := alloc.vec.Vec.deref v
          let all2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all1 s2
          let i6 := Slice.len replies
          let out ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) all2 i6
          if self.links
          then
            let i7 := Slice.len replies
            let (v2, out1) ←
              coordinator.Stocking.committed_loop1
                { start := 0#usize, «end» := i7 } self.taken replies len out
            ok (core.result.Result.Ok
              ({ self with cms := v1, sums := v, taken := v2 }, out1))
          else
            ok (core.result.Result.Ok ({ self with cms := v1, sums := v },
              out))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Stocking × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Stocking × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Stocking × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame Abort) residual

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::opened]: loop body 1:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Stocking.opened_loop0_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sds : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sds)
  | some m =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others m
    let i ← params.SEED * l
    let i1 ← l + 1#usize
    let i2 ← params.SEED * i1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sds { start := i, «end» := i2 }
    let v ← Slice.index_usize replies «at»
    let i3 ← m + 1#usize
    let i4 ← params.SEED * i3
    let i5 ← m + 2#usize
    let i6 ← params.SEED * i5
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i4, «end» := i6 }
    let s2 ← wipe.xor s s1
    let sds1 := index_mut_back s2
    ok (cont (iter1, sds1))

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::opened]: loop 1:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Stocking.opened_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (sds : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) (others : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sds1) => coordinator.Stocking.opened_loop0_loop0.body replies
      «at» others iter1 sds1)
    (iter, sds)

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::opened]: loop body 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Stocking.opened_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (form : params.Form)
  (iter : core.ops.range.Range Std.Usize) (sds : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sds)
  | some «at» =>
    let others ← link.partners form «at»
    let i ← params.SEED * «at»
    let i1 ← «at» + 1#usize
    let i2 ← params.SEED * i1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sds { start := i, «end» := i2 }
    let v ← Slice.index_usize replies «at»
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := params.SEED }
    let s2 ← wipe.xor s s1
    let i3 := alloc.vec.Vec.len others
    let sds1 := index_mut_back s2
    let sds2 ←
      coordinator.Stocking.opened_loop0_loop0 { start := 0#usize, «end» := i3 }
        replies sds1 «at» others
    ok (cont (iter1, sds2))

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::opened]: loop 0:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Stocking.opened_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (form : params.Form)
  (sds : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sds1) => coordinator.Stocking.opened_loop0.body replies form
      iter1 sds1)
    (iter, sds)

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::opened]: loop body 2:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Stocking.opened_loop1.body
  (first : Std.U16) (pool1 : Array Std.U8 16#usize)
  (ct1 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Opened)
  (w : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Opened) × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U32
    256#usize)))) (alloc.vec.Vec coordinator.Opened))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some m =>
    let i ← lift (UScalar.cast .U16 m)
    let i1 ← first + i
    let (v1, w1) ← alloc.vec.Vec.remove Global w 0#usize
    let v2 ←
      alloc.vec.Vec.push v ({ pool := pool1, j := i1, ct := ct1, w := v1 } :
        coordinator.Opened)
    ok (cont (iter1, v2, w1))

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::opened]: loop 2:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Stocking.opened_loop1
  (iter : core.ops.range.Range Std.Usize) (first : Std.U16)
  (v : alloc.vec.Vec coordinator.Opened) (pool1 : Array Std.U8 16#usize)
  (w : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (ct1 : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec coordinator.Opened)
  := do
  loop
    (fun (iter1, v1, w1) => coordinator.Stocking.opened_loop1.body first pool1
      ct1 iter1 v1 w1)
    (iter, v, w)

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::opened]: loop body 3:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.ogive.coordinator.Stocking.opened_loop2.body
  (first : Std.U16) (pool1 : Array Std.U8 16#usize)
  (ct1 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Opened)
  (w : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Opened) × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U32
    256#usize)))) (alloc.vec.Vec coordinator.Opened))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some m =>
    let i ← lift (UScalar.cast .U16 m)
    let i1 ← first + i
    let (v1, w1) ← alloc.vec.Vec.remove Global w 0#usize
    let v2 ←
      alloc.vec.Vec.push v ({ pool := pool1, j := i1, ct := ct1, w := v1 } :
        coordinator.Opened)
    ok (cont (iter1, v2, w1))

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::opened]: loop 3:
    Source: 'ogive/src/coordinator.rs' -/
@[rust_loop]
def _root_.ogive.coordinator.Stocking.opened_loop2
  (iter : core.ops.range.Range Std.Usize) (first : Std.U16)
  (v : alloc.vec.Vec coordinator.Opened) (pool1 : Array Std.U8 16#usize)
  (w : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (ct1 : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec coordinator.Opened)
  := do
  loop
    (fun (iter1, v1, w1) => coordinator.Stocking.opened_loop2.body first pool1
      ct1 iter1 v1 w1)
    (iter, v, w)

/-- [ogive::coordinator::{ogive::coordinator::Stocking}::opened]:
    Source: 'ogive/src/coordinator.rs' -/
def _root_.ogive.coordinator.Stocking.opened
  (self : coordinator.Stocking) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    coordinator.Coordinator)
  := do
  let r ← coordinator.Stocking.known self c
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let form ← group.Group.form c.g
    let v ← link.partners form 0#usize
    let i := alloc.vec.Vec.len v
    let i1 ← 1#usize + i
    let i2 ← params.SEED * i1
    let r1 ← coordinator.Coordinator.lengths c replies i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b ← alloc.vec.Vec.is_empty Global self.cms
      if b
      then ok (core.result.Result.Err Abort.Refused, c)
      else
        let i3 := Slice.len replies
        let i4 ← params.SEED * i3
        let sds ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
        let i5 := Slice.len replies
        let sds1 ←
          coordinator.Stocking.opened_loop0 { start := 0#usize, «end» := i5 }
            replies form sds
        let pool1 ← list.name_of self.pid
        let s := alloc.vec.Vec.deref self.sums
        let r2 ← block.read_sums c.g s self.count
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s1 := alloc.vec.Vec.deref c.places
          let s2 := alloc.vec.Vec.deref self.cms
          let s3 := alloc.vec.Vec.deref val
          let s4 := alloc.vec.Vec.deref sds1
          let opened ←
            block.opened_sums c.g self.pid s1 self.first self.count s2 s3 s4
          match opened with
          | core.result.Result.Ok w =>
            if self.links
            then
              let r3 ← coordinator.Coordinator.pool c pool1
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let (k, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice coordinator.Known)
                    c.pools val1
                let s5 := alloc.vec.Vec.deref self.cms
                let s6 := alloc.vec.Vec.deref self.sums
                let ct1 ←
                  block.content c.g self.pid c.set self.first self.count s5 s6
                let v1 := index_mut_back { k with taken := self.taken }
                let v2 ←
                  coordinator.Stocking.opened_loop1
                    { start := 0#usize, «end» := self.count } self.first 
                    c.free pool1 w ct1
                let v3 ← block.put_head pool1 self.first self.count
                let s7 := alloc.vec.Vec.deref v3
                let s8 := alloc.vec.Vec.deref sds1
                let v4 ← pack.join s7 s8
                ok (core.result.Result.Ok v4,
                  { c with pools := v1, free := v2 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r4 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r4, c)
            else
              let s5 := alloc.vec.Vec.deref self.cms
              let s6 := alloc.vec.Vec.deref self.sums
              let ct1 ←
                block.content c.g self.pid c.set self.first self.count s5 s6
              let v1 ←
                coordinator.Stocking.opened_loop2
                  { start := 0#usize, «end» := self.count } self.first 
                  c.free pool1 w ct1
              let v2 ← block.put_head pool1 self.first self.count
              let s7 := alloc.vec.Vec.deref v2
              let s8 := alloc.vec.Vec.deref sds1
              let v3 ← pack.join s7 s8
              ok (core.result.Result.Ok v3, { c with free := v1 })
          | core.result.Result.Err _ =>
            ok (core.result.Result.Err Abort.Nobody, c)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r3, c)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, c)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, c)

end ogive
