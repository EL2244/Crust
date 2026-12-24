-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.AllocSrcVecMod
import Rust.NunatakCores.Funs.CoreSrcArrayEquality
import Rust.NunatakCores.Funs.CoreSrcOption
import Rust.NunatakCores.Funs.CoreSrcTuple
import Rust.NunatakCores.Funs.Items
import Rust.NunatakCores.Funs.Rule
import Rust.NunatakCores.Funs.View
import Rust.NunatakCores.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SwapRemove
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::pool::{impl nunatak_cores::items::Holds for nunatak_cores::pool::Held}::item]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Held.Insts.Nunatak_coresItemsHolds.item
  (self : pool.Held) : Result items.Item := do
  ok self.item

/-- Trait implementation: [nunatak_cores::pool::{impl nunatak_cores::items::Holds for nunatak_cores::pool::Held}]
    Source: 'nunatak-cores/src/pool.rs' -/
@[reducible]
def _root_.nunatak_cores.pool.Held.Insts.Nunatak_coresItemsHolds : items.Holds pool.Held := {
  item := pool.Held.Insts.Nunatak_coresItemsHolds.item
}

/-- [nunatak_cores::pool::{impl core::cmp::PartialEq<nunatak_cores::pool::State> for nunatak_cores::pool::State}::eq]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.State.Insts.CoreCmpPartialEqState.eq
  (self : pool.State) (other : pool.State) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | pool.State.Free => ok true
    | pool.State.Locked => ok true
    | pool.State.Bound __self_0 __self_1 =>
      match other with
      | pool.State.Free => ok true
      | pool.State.Locked => ok true
      | pool.State.Bound __arg1_0 __arg1_1 =>
        let b ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 __self_0
            __arg1_0
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
  else ok false

/-- [nunatak_cores::pool::{impl core::default::Default for nunatak_cores::pool::Pool}::default]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.Insts.CoreDefaultDefault.default : Result pool.Pool := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default pool.Held
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default pool.Open
  ok { items := v, attempts := v1 }

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::bytes]: loop body 1:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.bytes_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some b =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v b
    let i := alloc.vec.Vec.len v1
    let i1 ← 64#usize * i
    let bits1 ← bits + i1
    ok (cont (iter1, bits1))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::bytes]: loop 1:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.bytes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => pool.Pool.bytes_loop0_loop0.body v iter1 bits1)
    (iter, bits)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::bytes]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.bytes_loop0.body
  (v : alloc.vec.Vec pool.Held) (iter : core.ops.range.Range Std.Usize)
  (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held) v i
    let i1 := alloc.vec.Vec.len h.item.points
    let i2 ← 23#usize * i1
    let i3 := alloc.vec.Vec.len h.item.g
    let i4 := alloc.vec.Vec.len h.item.own
    let i5 ← i3 + i4
    let i6 ← 3#usize * i5
    let i7 ← i2 + i6
    let bits1 ← bits + i7
    let i8 := alloc.vec.Vec.len h.item.bits
    let bits2 ←
      pool.Pool.bytes_loop0_loop0 { start := 0#usize, «end» := i8 } bits1
        h.item.bits
    ok (cont (iter1, bits2))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::bytes]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.bytes_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held)
  (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => pool.Pool.bytes_loop0.body v iter1 bits1)
    (iter, bits)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::bytes]: loop body 2:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.bytes_loop1.body
  (v : alloc.vec.Vec pool.Open) (difference : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open) v i
    let i1 := alloc.vec.Vec.len o1.data.difference
    let i2 ← difference * i1
    let i3 := alloc.vec.Vec.len o1.data.joint
    let i4 ← 23#usize * i3
    let i5 ← i2 + i4
    let i6 := alloc.vec.Vec.len o1.data.mask
    let i7 ← 9#usize * i6
    let i8 ← i5 + i7
    let bits1 ← bits + i8
    let i9 ← 64#usize * 4#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) o1.data.w 0#usize
    let i10 := alloc.vec.Vec.len v1
    let i11 ← i9 * i10
    let i12 := alloc.vec.Vec.len o1.data.zeta
    let i13 ← i12 + 1#usize
    let i14 ← 512#usize * i13
    let i15 ← i11 + i14
    let bits2 ← bits1 + i15
    ok (cont (iter1, bits2))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::bytes]: loop 2:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.bytes_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Open)
  (difference : Std.Usize) (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => pool.Pool.bytes_loop1.body v difference iter1 bits1)
    (iter, bits)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::bytes]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.bytes
  (self : pool.Pool) (difference : Std.Usize) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.items
  let bits ←
    pool.Pool.bytes_loop0 { start := 0#usize, «end» := i } self.items 0#usize
  let i1 := alloc.vec.Vec.len self.attempts
  let bits1 ←
    pool.Pool.bytes_loop1 { start := 0#usize, «end» := i1 } self.attempts
      difference bits
  bits1 / 8#usize

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::close]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.close_loop.body
  (gone : pool.Open) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec pool.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pool.Held)) (alloc.vec.Vec pool.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held) v i
    let b ←
      pool.State.Insts.CoreCmpPartialEqState.eq h.state (pool.State.Bound
        gone.batch gone.k)
    if b
    then
      let (h1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          pool.Held) v i
      let v1 := index_mut_back { h1 with state := pool.State.Free }
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::close]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.close_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held)
  (gone : pool.Open) :
  Result (alloc.vec.Vec pool.Held)
  := do
  loop
    (fun (iter1, v1) => pool.Pool.close_loop.body gone iter1 v1)
    (iter, v)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::close]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.close
  (self : pool.Pool) («at» : Std.Usize) : Result pool.Pool := do
  let (gone, v) ← alloc.vec.Vec.swap_remove Global self.attempts «at»
  let i := alloc.vec.Vec.len self.items
  let v1 ←
    pool.Pool.close_loop { start := 0#usize, «end» := i } self.items gone
  ok { items := v1, attempts := v }

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::attempt]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.attempt_loop.body
  (v : alloc.vec.Vec pool.Open) («prefix» : Slice Std.U8) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b := core.option.Option.is_none out
    if b
    then
      let o1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open) v
          i
      if o1.k = k
      then
        let o2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
            v i
        let i1 := Slice.len «prefix»
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) o2.batch
            { «end» := i1 }
        let b1 ←
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s «prefix»
        if b1
        then ok (cont (iter1, o))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::attempt]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.attempt_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Open)
  («prefix» : Slice Std.U8) (k : Std.Usize) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pool.Pool.attempt_loop.body v «prefix» k iter1 out1)
    (iter, out)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::attempt]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.attempt
  (self : pool.Pool) («prefix» : Slice Std.U8) (k : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.attempts
  pool.Pool.attempt_loop { start := 0#usize, «end» := i } self.attempts
    «prefix» k none

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::close_holder]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.close_holder
  (self : pool.Pool) (state : pool.State) : Result pool.Pool := do
  match state with
  | pool.State.Free => ok self
  | pool.State.Locked => ok self
  | pool.State.Bound batch1 k =>
    let s ← lift (Array.to_slice batch1)
    let o ← pool.Pool.attempt self s k
    match o with
    | none => ok self
    | some «at» => pool.Pool.close self «at»

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::drop_item]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.drop_item
  (self : pool.Pool) («at» : Std.Usize) : Result pool.Pool := do
  let (gone, v) ← alloc.vec.Vec.swap_remove Global self.items «at»
  pool.Pool.close_holder { self with items := v } gone.state

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::find]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.find_loop.body
  (v : alloc.vec.Vec pool.Held) («name» : items.Name)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held) v i
    let b ← items.Name.Insts.CoreCmpPartialEqName.eq h.name «name»
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::find]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.find_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held)
  («name» : items.Name) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pool.Pool.find_loop.body v «name» iter1 out1)
    (iter, out)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::find]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.find
  (self : pool.Pool) («name» : items.Name) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len self.items
  pool.Pool.find_loop { start := 0#usize, «end» := i } self.items «name» none

/-- Trait implementation: [nunatak_cores::pool::{impl core::cmp::PartialEq<nunatak_cores::pool::State> for nunatak_cores::pool::State}]
    Source: 'nunatak-cores/src/pool.rs' -/
@[reducible]
impl_def pool.State.Insts.CoreCmpPartialEqState : core.cmp.PartialEq pool.State
  pool.State := {
  eq := pool.State.Insts.CoreCmpPartialEqState.eq
  ne := core.cmp.PartialEq.ne.trait_default
    pool.State.Insts.CoreCmpPartialEqState
}

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::admits]: loop body 1:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.admits_loop0_loop0.body
  (self : pool.Pool) (limits : view.Limits) (i : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) (preparers : Std.U32)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Bool) (pool.Pool × (alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out, good))
  | some part =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        items.Name)) v1 part
    match o1 with
    | none => ok (cont (iter1, out, good))
    | some «name» =>
      let o2 ← pool.Pool.find self «name»
      match o2 with
      | none => ok (cont (iter1, out, false))
      | some i1 =>
        let held ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
            self.items i1
        let b : Bool ←
          if held.item.part = part
          then ok true
          else
            do
            let i2 ← rule.PART
            let b1 ← view.Limits.holds limits i2
            ok (¬ b1)
        let b1 ←
          Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU32
            core.cmp.PartialEqU32 (held.item.signers, held.item.preparers) (i,
            preparers)
        let b2 : Bool ←
          if b1
          then ok true
          else
            do
            let i2 ← rule.SETS
            let b3 ← view.Limits.holds limits i2
            ok (¬ b3)
        let b3 ←
          core.cmp.PartialEq.ne.trait_default
            pool.State.Insts.CoreCmpPartialEqState held.state pool.State.Locked
        let out1 ← alloc.vec.Vec.push out i1
        ok (cont (iter1, out1, ((good && b) && b2) && b3))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::admits]: loop 1:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.admits_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (limits : view.Limits) (i : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) (preparers : Std.U32)
  (out : alloc.vec.Vec Std.Usize) (good : Bool) (k : Std.Usize) :
  Result (pool.Pool × (alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => pool.Pool.admits_loop0_loop0.body self limits
      i v preparers k iter1 out1 good1)
    (iter, out, good)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::admits]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.admits_loop0.body
  (limits : view.Limits) (i : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) (preparers : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (out : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Pool ×
    (alloc.vec.Vec Std.Usize) × Bool) ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let i1 := alloc.vec.Vec.len v1
    let (self1, out1, good1) ←
      pool.Pool.admits_loop0_loop0 { start := 0#usize, «end» := i1 } self
        limits i v preparers out good k
    ok (cont (iter1, self1, out1, good1))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::admits]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.admits_loop0
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (limits : view.Limits) (i : Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) (preparers : Std.U32)
  (out : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, self1, out1, good1) => pool.Pool.admits_loop0.body limits i v
      preparers iter1 self1 out1 good1)
    (iter, self, out, good)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::admits]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.admits
  (self : pool.Pool) (limits : view.Limits) (order : items.Order)
  (preparers : Std.U32) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) seed_engine.Abort)
  := do
  let i := alloc.vec.Vec.len order.attempts
  let (out, good) ←
    pool.Pool.admits_loop0 { start := 0#usize, «end» := i } self limits
      order.signers order.attempts preparers (alloc.vec.Vec.new Std.Usize) true
  if good
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err seed_engine.Abort.Used)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::lock]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.lock_loop.body
  (limits : view.Limits) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Pool) pool.Pool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← rule.LOCK
    let b ← view.Limits.holds limits i1
    if b
    then
      let i2 ← Slice.index_usize places i
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
          self.items i2
      let self1 ← pool.Pool.close_holder self h.state
      let i3 ← Slice.index_usize places i
      let (h1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          pool.Held) self1.items i3
      let v := index_mut_back { h1 with state := pool.State.Locked }
      ok (cont (iter1, { self1 with items := v }))
    else ok (cont (iter1, self))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::lock]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.lock_loop
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (limits : view.Limits) (places : Slice Std.Usize) :
  Result pool.Pool
  := do
  loop
    (fun (iter1, self1) => pool.Pool.lock_loop.body limits places iter1 self1)
    (iter, self)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::lock]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.lock
  (self : pool.Pool) (limits : view.Limits) (places : Slice Std.Usize) :
  Result pool.Pool
  := do
  let i := Slice.len places
  pool.Pool.lock_loop { start := 0#usize, «end» := i } self limits places

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::fail]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.fail_loop.body
  (limits : view.Limits) (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec pool.Held) ×
    (alloc.vec.Vec pool.Open)))
  := do
  let i := alloc.vec.Vec.len self.items
  if «at» < i
  then
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
        self.items «at»
    let b ←
      core.cmp.PartialEq.ne.trait_default
        pool.State.Insts.CoreCmpPartialEqState h.state pool.State.Locked
    if b
    then let at1 ← «at» + 1#usize
         ok (cont (self, at1))
    else
      let i1 ← rule.DROP_AT_FAIL
      let b1 ← view.Limits.holds limits i1
      if b1
      then
        let (_, v) ← alloc.vec.Vec.swap_remove Global self.items «at»
        ok (cont ({ self with items := v }, «at»))
      else
        let (h1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            pool.Held) self.items «at»
        let v := index_mut_back { h1 with state := pool.State.Free }
        ok (cont ({ self with items := v }, «at»))
  else ok (done (self.items, self.attempts))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::fail]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.fail_loop
  (self : pool.Pool) (limits : view.Limits) («at» : Std.Usize) :
  Result ((alloc.vec.Vec pool.Held) × (alloc.vec.Vec pool.Open))
  := do
  loop
    (fun (self1, at1) => pool.Pool.fail_loop.body limits self1 at1)
    (self, «at»)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::fail]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.fail
  (self : pool.Pool) (limits : view.Limits) : Result pool.Pool := do
  let (v, v1) ← pool.Pool.fail_loop self limits 0#usize
  ok { items := v, attempts := v1 }

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::bind]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.bind
  (self : pool.Pool) (limits : view.Limits) («name» : items.Name)
  («to» : pool.State) (drops : Bool) :
  Result (Bool × pool.Pool)
  := do
  let o ← pool.Pool.find self «name»
  match o with
  | none => ok (false, self)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
        self.items i
    let b ←
      core.cmp.PartialEq.ne.trait_default
        pool.State.Insts.CoreCmpPartialEqState h.state pool.State.Locked
    if b
    then
      let i1 ← rule.LOCK
      let b1 ← view.Limits.holds limits i1
      if b1
      then ok (false, self)
      else
        if drops
        then
          let i2 ← rule.VOID
          let b2 ← view.Limits.holds limits i2
          if b2
          then
            let (_, v) ← alloc.vec.Vec.swap_remove Global self.items i
            ok (true, { self with items := v })
          else
            let (h1, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                pool.Held) self.items i
            let v := index_mut_back { h1 with state := «to» }
            ok (true, { self with items := v })
        else
          let (h1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              pool.Held) self.items i
          let v := index_mut_back { h1 with state := «to» }
          ok (true, { self with items := v })
    else
      if drops
      then
        let i1 ← rule.VOID
        let b1 ← view.Limits.holds limits i1
        if b1
        then
          let (_, v) ← alloc.vec.Vec.swap_remove Global self.items i
          ok (true, { self with items := v })
        else
          let (h1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              pool.Held) self.items i
          let v := index_mut_back { h1 with state := «to» }
          ok (true, { self with items := v })
      else
        let (h1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            pool.Held) self.items i
        let v := index_mut_back { h1 with state := «to» }
        ok (true, { self with items := v })

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::pass]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.pass_loop0.body
  (self : pool.Pool) (made : items.Made) :
  Result (ControlFlow (pool.Pool × items.Made) (pool.Pool × (Array Std.U8
    64#usize) × (alloc.vec.Vec items.Attempt)))
  := do
  let (o, v) ← alloc.vec.Vec.pop Global made.items
  match o with
  | none => ok (done (self, made.digest, made.attempts))
  | some p =>
    let (index, item) := p
    let v1 ←
      alloc.vec.Vec.push self.items
        ({
           «name» := { batch := made.digest, index },
           item,
           state := pool.State.Locked
         } : pool.Held)
    ok (cont ({ self with items := v1 }, { made with items := v }))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::pass]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.pass_loop0
  (self : pool.Pool) (made : items.Made) :
  Result (pool.Pool × (Array Std.U8 64#usize) × (alloc.vec.Vec items.Attempt))
  := do
  loop
    (fun (self1, made1) => pool.Pool.pass_loop0.body self1 made1)
    (self, made)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::pass]: loop body 2:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.pass_loop1_loop0.body
  (limits : view.Limits)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (a : Array Std.U8 64#usize) (k : Std.Usize) (parts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool) (b : Bool)
  (names : alloc.vec.Vec items.Name) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Pool × Bool ×
    (alloc.vec.Vec items.Name) × Bool) (pool.Pool × Bool × (alloc.vec.Vec
    items.Name) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, b, names, whole))
  | some part =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        items.Name)) v1 part
    let i ← k * parts
    let i1 ← i + part
    let «name» ←
      lift (core.option.Option.unwrap_or o1 ({ batch := a, index := i1 } :
        items.Name))
    if b
    then
      let (b1, self1) ←
        pool.Pool.bind self limits «name» (pool.State.Bound a k) (part >
          0#usize)
      let names1 ← alloc.vec.Vec.push names «name»
      ok (cont (iter1, self1, true, names1, whole && b1))
    else
      let (b1, self1) ←
        pool.Pool.bind self limits «name» (pool.State.Bound a k) false
      let names1 ← alloc.vec.Vec.push names «name»
      ok (cont (iter1, self1, false, names1, whole && b1))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::pass]: loop 2:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.pass_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (limits : view.Limits)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (a : Array Std.U8 64#usize) (b : Bool) (k : Std.Usize)
  (names : alloc.vec.Vec items.Name) (whole : Bool) (parts : Std.Usize) :
  Result (pool.Pool × Bool × (alloc.vec.Vec items.Name) × Bool)
  := do
  loop
    (fun (iter1, self1, b1, names1, whole1) => pool.Pool.pass_loop1_loop0.body
      limits v a k parts iter1 self1 b1 names1 whole1)
    (iter, self, b, names, whole)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::pass]: loop body 1:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.pass_loop1.body
  (limits : view.Limits) (order : items.Order) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec items.Attempt) (self : pool.Pool) :
  Result (ControlFlow ((alloc.vec.Vec items.Attempt) × pool.Pool) pool.Pool)
  := do
  let (o, v1) ← alloc.vec.Vec.pop Global v
  match o with
  | none => ok (done self)
  | some data =>
    let k := alloc.vec.Vec.len v1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) order.attempts k
    let parts := alloc.vec.Vec.len v2
    let (self1, b, names, whole) ←
      pool.Pool.pass_loop1_loop0 { start := 0#usize, «end» := parts } self
        limits order.attempts a data.void k (alloc.vec.Vec.new items.Name) (¬
        data.void) parts
    let v3 ←
      alloc.vec.Vec.push self1.attempts
        ({
           batch := a,
           k,
           signers := order.signers,
           approvers := order.approvers,
           approved := none,
           names,
           data := { data with void := b },
           flight := none
         } : pool.Open)
    if whole
    then ok (cont (v1, { self1 with attempts := v3 }))
    else
      let i := alloc.vec.Vec.len v3
      let i1 ← i - 1#usize
      let self2 ← pool.Pool.close { self1 with attempts := v3 } i1
      ok (cont (v1, self2))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::pass]: loop 1:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.pass_loop1
  (v : alloc.vec.Vec items.Attempt) (self : pool.Pool) (limits : view.Limits)
  (order : items.Order) (a : Array Std.U8 64#usize) :
  Result pool.Pool
  := do
  loop
    (fun (v1, self1) => pool.Pool.pass_loop1.body limits order a v1 self1)
    (v, self)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::pass]: loop body 3:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.pass_loop2.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pool.Held)) (alloc.vec.Vec pool.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held) v i
    let b ← pool.State.Insts.CoreCmpPartialEqState.eq h.state pool.State.Locked
    if b
    then
      let (h1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          pool.Held) v i
      let v1 := index_mut_back { h1 with state := pool.State.Free }
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::pass]: loop 3:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.pass_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held) :
  Result (alloc.vec.Vec pool.Held)
  := do
  loop
    (fun (iter1, v1) => pool.Pool.pass_loop2.body iter1 v1)
    (iter, v)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::pass]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.pass
  (self : pool.Pool) (limits : view.Limits) (order : items.Order)
  (made : items.Made) :
  Result pool.Pool
  := do
  let (self1, a, v) ← pool.Pool.pass_loop0 self made
  let self2 ← pool.Pool.pass_loop1 v self1 limits order a
  let i := alloc.vec.Vec.len self2.items
  let v1 ← pool.Pool.pass_loop2 { start := 0#usize, «end» := i } self2.items
  ok { self2 with items := v1 }

/-- [nunatak_cores::pool::{nunatak_cores::pool::Open}::names_batch]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Open.names_batch_loop.body
  (v : alloc.vec.Vec items.Name) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Name) v
        i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 n.batch batch1
    ok (cont (iter1, out || b))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Open}::names_batch]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Open.names_batch_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec items.Name)
  (batch1 : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pool.Open.names_batch_loop.body v batch1 iter1 out1)
    (iter, out)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Open}::names_batch]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Open.names_batch
  (self : pool.Open) (batch1 : Array Std.U8 64#usize) : Result Bool := do
  let out ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.batch
      batch1
  let i := alloc.vec.Vec.len self.names
  pool.Open.names_batch_loop { start := 0#usize, «end» := i } self.names batch1
    out

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::knows]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.knows_loop0.body
  (v : alloc.vec.Vec pool.Held) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held) v i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 h.name.batch
        batch1
    ok (cont (iter1, out || b))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::knows]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.knows_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held)
  (batch1 : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pool.Pool.knows_loop0.body v batch1 iter1 out1)
    (iter, out)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::knows]: loop body 1:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.knows_loop1.body
  (v : alloc.vec.Vec pool.Open) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open) v i
    let b ← pool.Open.names_batch o1 batch1
    ok (cont (iter1, out || b))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::knows]: loop 1:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.knows_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Open)
  (batch1 : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pool.Pool.knows_loop1.body v batch1 iter1 out1)
    (iter, out)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::knows]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.knows
  (self : pool.Pool) (batch1 : Array Std.U8 64#usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.items
  let out ←
    pool.Pool.knows_loop0 { start := 0#usize, «end» := i } self.items batch1
      false
  let i1 := alloc.vec.Vec.len self.attempts
  pool.Pool.knows_loop1 { start := 0#usize, «end» := i1 } self.attempts batch1
    out

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::close_flights]: loop body 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.pool.Pool.close_flights_loop.body
  (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec pool.Held) ×
    (alloc.vec.Vec pool.Open)))
  := do
  let i := alloc.vec.Vec.len self.attempts
  if «at» < i
  then
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
        self.attempts «at»
    let b := core.option.Option.is_some o.flight
    if b
    then let self1 ← pool.Pool.close self «at»
         ok (cont (self1, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self.items, self.attempts))

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::close_flights]: loop 0:
    Source: 'nunatak-cores/src/pool.rs' -/
@[rust_loop]
def _root_.nunatak_cores.pool.Pool.close_flights_loop
  (self : pool.Pool) («at» : Std.Usize) :
  Result ((alloc.vec.Vec pool.Held) × (alloc.vec.Vec pool.Open))
  := do
  loop
    (fun (self1, at1) => pool.Pool.close_flights_loop.body self1 at1)
    (self, «at»)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::close_flights]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.close_flights (self : pool.Pool) : Result pool.Pool := do
  let (v, v1) ← pool.Pool.close_flights_loop self 0#usize
  ok { items := v, attempts := v1 }

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::clear]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.clear (self : pool.Pool) : Result pool.Pool := do
  let v ← alloc.vec.Vec.clear Global self.items
  let v1 ← alloc.vec.Vec.clear Global self.attempts
  ok { items := v, attempts := v1 }

/-- [nunatak_cores::pool::{nunatak_cores::pool::Pool}::spend]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Pool.spend
  (self : pool.Pool) («at» : Std.Usize) (part : Std.Usize) :
  Result ((core.result.Result pool.Held seed_engine.Abort) × pool.Pool)
  := do
  let «open» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
      self.attempts «at»
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Name)
      «open».names part
  let o ← pool.Pool.find self n
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used, self)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
        self.items i
    let b ←
      pool.State.Insts.CoreCmpPartialEqState.eq h.state (pool.State.Bound
        «open».batch «open».k)
    if b
    then
      let (h1, v) ← alloc.vec.Vec.swap_remove Global self.items i
      ok (core.result.Result.Ok h1, { self with items := v })
    else ok (core.result.Result.Err seed_engine.Abort.Used, self)

/-- [nunatak_cores::pool::{nunatak_cores::pool::Open}::allows]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Open.allows
  (self : pool.Open) (message : Array Std.U8 64#usize) : Result Bool := do
  if self.approvers = 0#u32
  then ok true
  else
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
      self.approved (some message)

/-- [nunatak_cores::pool::{impl core::ops::drop::Drop for nunatak_cores::pool::Flight}::drop]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.Flight.Insts.CoreOpsDropDrop.drop
  (self : pool.Flight) : Result pool.Flight := do
  let (f, k) := self.own
  let f1 ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes f
  let k1 ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes k
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.u
  ok { self with own := (f1, k1), u := v }

/-- [nunatak_cores::pool::{impl core::clone::Clone for nunatak_cores::pool::State}::clone]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.State.Insts.CoreCloneClone.clone
  (self : pool.State) : Result pool.State := do
  ok self

/-- Trait implementation: [nunatak_cores::pool::{impl core::clone::Clone for nunatak_cores::pool::State}]
    Source: 'nunatak-cores/src/pool.rs' -/
@[reducible]
def _root_.nunatak_cores.pool.State.Insts.CoreCloneClone : core.clone.Clone pool.State := {
  clone := pool.State.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_cores::pool::{impl core::marker::Copy for nunatak_cores::pool::State}]
    Source: 'nunatak-cores/src/pool.rs' -/
@[reducible]
def _root_.nunatak_cores.pool.State.Insts.CoreMarkerCopy : core.marker.Copy pool.State := {
  cloneInst := pool.State.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_cores::pool::{impl core::marker::StructuralPartialEq for nunatak_cores::pool::State}]
    Source: 'nunatak-cores/src/pool.rs' -/
@[reducible]
def _root_.nunatak_cores.pool.State.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq pool.State := {
}

/-- [nunatak_cores::pool::{impl core::cmp::Eq for nunatak_cores::pool::State}::assert_fields_are_eq]:
    Source: 'nunatak-cores/src/pool.rs' -/
def _root_.nunatak_cores.pool.State.Insts.CoreCmpEq.assert_fields_are_eq
  (self : pool.State) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_cores::pool::{impl core::cmp::Eq for nunatak_cores::pool::State}]
    Source: 'nunatak-cores/src/pool.rs' -/
@[reducible]
def _root_.nunatak_cores.pool.State.Insts.CoreCmpEq : core.cmp.Eq pool.State := {
  partialEqInst := pool.State.Insts.CoreCmpPartialEqState
  assert_fields_are_eq := pool.State.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [nunatak_cores::pool::{impl core::ops::drop::Drop for nunatak_cores::pool::Flight}]
    Source: 'nunatak-cores/src/pool.rs' -/
@[reducible]
def _root_.nunatak_cores.pool.Flight.Insts.CoreOpsDropDrop : core.ops.drop.Drop pool.Flight := {
  drop := pool.Flight.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak_cores::pool::{impl core::default::Default for nunatak_cores::pool::Pool}]
    Source: 'nunatak-cores/src/pool.rs' -/
@[reducible]
def _root_.nunatak_cores.pool.Pool.Insts.CoreDefaultDefault : core.default.Default pool.Pool := {
  default := pool.Pool.Insts.CoreDefaultDefault.default
}

end nunatak_cores
