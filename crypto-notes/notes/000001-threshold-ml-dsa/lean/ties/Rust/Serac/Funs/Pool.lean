-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.AllocSrcVecMod
import Rust.Serac.Funs.Order
import Rust.Serac.Funs.Rule
import Rust.Serac.Funs.View
import Rust.Serac.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SwapRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::pool::{impl core::cmp::PartialEq<serac::pool::State> for serac::pool::State}::eq]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.State.Insts.CoreCmpPartialEqState.eq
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

/-- [serac::pool::WHOLE]
    Source: 'serac/src/pool.rs' -/
@[global_simps, irreducible] def _root_.serac.pool.WHOLE : Std.Usize := 65535#usize

/-- [serac::pool::{impl core::default::Default for serac::pool::Pool}::default]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.Insts.CoreDefaultDefault.default : Result pool.Pool := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default pool.Held
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (order.Name × items.Kit)
  let v2 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default ((Array Std.U8 64#usize) ×
      Std.U32 × items.Blinds)
  let v3 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default pool.Open
  ok { items := v, kits := v1, pools := v2, attempts := v3 }

/-- [serac::pool::{serac::pool::Pool}::bytes]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.bytes_loop0.body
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
    let i1 ←
      match h.item with
      | pool.Item.Block b =>
        do
        let i2 := alloc.vec.Vec.len b.points
        let i3 ← 23#usize * i2
        let i4 := alloc.vec.Vec.len b.bits
        let i5 ← 64#usize * i4
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U64)) b.bits 0#usize
        let i6 := alloc.vec.Vec.len v1
        let i7 ← i5 * i6
        i3 + i7
      | pool.Item.Nonce y _ =>
        do
        let i2 := alloc.vec.Vec.len y.share
        let i3 ← 17#usize * i2
        let i4 := alloc.vec.Vec.len y.u
        let i5 ← 49#usize * i4
        i3 + i5
    let bits1 ← bits + i1
    ok (cont (iter1, bits1))

/-- [serac::pool::{serac::pool::Pool}::bytes]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.bytes_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held)
  (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => pool.Pool.bytes_loop0.body v iter1 bits1)
    (iter, bits)

/-- [serac::pool::{serac::pool::Pool}::bytes]: loop body 1:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.bytes_loop1.body
  (v : alloc.vec.Vec (order.Name × items.Kit)) (m : Std.Usize)
  (pair : Std.Usize) (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let (_, k) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (order.Name ×
        items.Kit)) v i
    let factors := alloc.vec.Vec.len k.factors
    let i1 ← 63#usize * m
    let i2 ← 49#usize + i1
    let i3 ← lift (UScalar.cast_fromBool .Usize (factors > 0#usize))
    let i4 ← factors + i3
    let i5 ← pair * i4
    let i6 ← i2 + i5
    let bits1 ← bits + i6
    ok (cont (iter1, bits1))

/-- [serac::pool::{serac::pool::Pool}::bytes]: loop 1:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.bytes_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (order.Name × items.Kit)) (m : Std.Usize)
  (pair : Std.Usize) (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => pool.Pool.bytes_loop1.body v m pair iter1 bits1)
    (iter, bits)

/-- [serac::pool::{serac::pool::Pool}::bytes]: loop body 2:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.bytes_loop2.body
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
    let i3 ← 64#usize * 4#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) o1.data.w 0#usize
    let i4 := alloc.vec.Vec.len v1
    let i5 ← i3 * i4
    let i6 ← i2 + i5
    let i7 := alloc.vec.Vec.len o1.data.y
    let i8 ← 23#usize * i7
    let i9 ← i6 + i8
    let bits1 ← bits + i9
    let i10 := alloc.vec.Vec.len o1.data.zeta
    let b ← alloc.vec.Vec.is_empty Global o1.data.zeta
    let i11 ← lift (UScalar.cast_fromBool .Usize (¬ b))
    let i12 ← i10 + i11
    let i13 ← 512#usize * i12
    let bits2 ← bits1 + i13
    ok (cont (iter1, bits2))

/-- [serac::pool::{serac::pool::Pool}::bytes]: loop 2:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.bytes_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Open)
  (difference : Std.Usize) (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => pool.Pool.bytes_loop2.body v difference iter1 bits1)
    (iter, bits)

/-- [serac::pool::{serac::pool::Pool}::bytes]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.bytes
  (self : pool.Pool) (m : Std.Usize) (difference : Std.Usize) :
  Result Std.Usize
  := do
  let i ← 6#usize * 49#usize
  let pair ← i + 256#usize
  let i1 := alloc.vec.Vec.len self.items
  let bits ←
    pool.Pool.bytes_loop0 { start := 0#usize, «end» := i1 } self.items 0#usize
  let i2 := alloc.vec.Vec.len self.kits
  let bits1 ←
    pool.Pool.bytes_loop1 { start := 0#usize, «end» := i2 } self.kits m pair
      bits
  let i3 := alloc.vec.Vec.len self.attempts
  let bits2 ←
    pool.Pool.bytes_loop2 { start := 0#usize, «end» := i3 } self.attempts
      difference bits1
  let i4 := alloc.vec.Vec.len self.pools
  let i5 ← pair * i4
  let i6 ← bits2 + i5
  core.num.Usize.div_ceil i6 8#usize

/-- [serac::pool::{serac::pool::Pool}::drop_pools]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.drop_pools_loop.body
  («prefix» : Slice Std.U8) (index : Std.Usize) (self : pool.Pool)
  («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec pool.Held) ×
    (alloc.vec.Vec (order.Name × items.Kit)) × (alloc.vec.Vec ((Array Std.U8
    64#usize) × Std.U32 × items.Blinds)) × (alloc.vec.Vec pool.Open)))
  := do
  let i := alloc.vec.Vec.len self.pools
  if «at» < i
  then
    let (a, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × Std.U32 × items.Blinds)) self.pools «at»
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 8#usize }
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s «prefix»
    if b
    then
      if index = pool.WHOLE
      then
        let (_, v) ← alloc.vec.Vec.swap_remove Global self.pools «at»
        ok (cont ({ self with pools := v }, «at»))
      else let at1 ← «at» + 1#usize
           ok (cont (self, at1))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self.items, self.kits, self.pools, self.attempts))

/-- [serac::pool::{serac::pool::Pool}::drop_pools]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.drop_pools_loop
  (self : pool.Pool) («prefix» : Slice Std.U8) (index : Std.Usize)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec pool.Held) × (alloc.vec.Vec (order.Name × items.Kit))
    × (alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × items.Blinds)) ×
    (alloc.vec.Vec pool.Open))
  := do
  loop
    (fun (self1, at1) => pool.Pool.drop_pools_loop.body «prefix» index self1
      at1)
    (self, «at»)

/-- [serac::pool::{serac::pool::Pool}::drop_pools]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.drop_pools
  (self : pool.Pool) («prefix» : Slice Std.U8) (index : Std.Usize) :
  Result pool.Pool
  := do
  let (v, v1, v2, v3) ← pool.Pool.drop_pools_loop self «prefix» index 0#usize
  ok { items := v, kits := v1, pools := v2, attempts := v3 }

/-- [serac::pool::{serac::pool::Pool}::drop_kits]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.drop_kits_loop.body
  («prefix» : Slice Std.U8) (index : Std.Usize) (self : pool.Pool)
  («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec pool.Held) ×
    (alloc.vec.Vec (order.Name × items.Kit)) × (alloc.vec.Vec ((Array Std.U8
    64#usize) × Std.U32 × items.Blinds)) × (alloc.vec.Vec pool.Open)))
  := do
  let i := alloc.vec.Vec.len self.kits
  if «at» < i
  then
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (order.Name ×
        items.Kit)) self.kits «at»
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) n.batch
        { «end» := 8#usize }
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s «prefix»
    if b
    then
      let (n1, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (order.Name
          × items.Kit)) self.kits «at»
      if n1.index = index
      then
        let (_, v) ← alloc.vec.Vec.swap_remove Global self.kits «at»
        ok (cont ({ self with kits := v }, «at»))
      else
        if index = pool.WHOLE
        then
          let (_, v) ← alloc.vec.Vec.swap_remove Global self.kits «at»
          ok (cont ({ self with kits := v }, «at»))
        else let at1 ← «at» + 1#usize
             ok (cont (self, at1))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self.items, self.kits, self.pools, self.attempts))

/-- [serac::pool::{serac::pool::Pool}::drop_kits]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.drop_kits_loop
  (self : pool.Pool) («prefix» : Slice Std.U8) (index : Std.Usize)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec pool.Held) × (alloc.vec.Vec (order.Name × items.Kit))
    × (alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × items.Blinds)) ×
    (alloc.vec.Vec pool.Open))
  := do
  loop
    (fun (self1, at1) => pool.Pool.drop_kits_loop.body «prefix» index self1
      at1)
    (self, «at»)

/-- [serac::pool::{serac::pool::Pool}::drop_kits]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.drop_kits
  (self : pool.Pool) («prefix» : Slice Std.U8) (index : Std.Usize) :
  Result pool.Pool
  := do
  let (v, v1, v2, v3) ← pool.Pool.drop_kits_loop self «prefix» index 0#usize
  ok { items := v, kits := v1, pools := v2, attempts := v3 }

/-- [serac::pool::{serac::pool::Pool}::close]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.close_loop.body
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

/-- [serac::pool::{serac::pool::Pool}::close]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.close_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held)
  (gone : pool.Open) :
  Result (alloc.vec.Vec pool.Held)
  := do
  loop
    (fun (iter1, v1) => pool.Pool.close_loop.body gone iter1 v1)
    (iter, v)

/-- [serac::pool::{serac::pool::Pool}::close]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.close
  (self : pool.Pool) («at» : Std.Usize) : Result pool.Pool := do
  let (gone, v) ← alloc.vec.Vec.swap_remove Global self.attempts «at»
  let i := alloc.vec.Vec.len self.items
  let v1 ←
    pool.Pool.close_loop { start := 0#usize, «end» := i } self.items gone
  ok { self with items := v1, attempts := v }

/-- [serac::pool::{serac::pool::Pool}::attempt]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.attempt_loop.body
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

/-- [serac::pool::{serac::pool::Pool}::attempt]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.attempt_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Open)
  («prefix» : Slice Std.U8) (k : Std.Usize) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pool.Pool.attempt_loop.body v «prefix» k iter1 out1)
    (iter, out)

/-- [serac::pool::{serac::pool::Pool}::attempt]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.attempt
  (self : pool.Pool) («prefix» : Slice Std.U8) (k : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.attempts
  pool.Pool.attempt_loop { start := 0#usize, «end» := i } self.attempts
    «prefix» k none

/-- [serac::pool::{serac::pool::Pool}::close_holder]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.close_holder
  (self : pool.Pool) (state : pool.State) : Result pool.Pool := do
  match state with
  | pool.State.Free => ok self
  | pool.State.Locked => ok self
  | pool.State.Bound batch k =>
    let s ← lift (Array.to_slice batch)
    let o ← pool.Pool.attempt self s k
    match o with
    | none => ok self
    | some «at» => pool.Pool.close self «at»

/-- [serac::pool::{serac::pool::Pool}::drop_items]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.drop_items_loop.body
  («prefix» : Slice Std.U8) (index : Std.Usize) (self : pool.Pool)
  («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec pool.Held) ×
    (alloc.vec.Vec (order.Name × items.Kit)) × (alloc.vec.Vec ((Array Std.U8
    64#usize) × Std.U32 × items.Blinds)) × (alloc.vec.Vec pool.Open)))
  := do
  let i := alloc.vec.Vec.len self.items
  if «at» < i
  then
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
        self.items «at»
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) h.name.batch
        { «end» := 8#usize }
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s «prefix»
    if b
    then
      let h1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
          self.items «at»
      if h1.name.index = index
      then
        let (gone, v) ← alloc.vec.Vec.swap_remove Global self.items «at»
        let self1 ← pool.Pool.close_holder { self with items := v } gone.state
        ok (cont (self1, «at»))
      else let at1 ← «at» + 1#usize
           ok (cont (self, at1))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self.items, self.kits, self.pools, self.attempts))

/-- [serac::pool::{serac::pool::Pool}::drop_items]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.drop_items_loop
  (self : pool.Pool) («prefix» : Slice Std.U8) (index : Std.Usize)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec pool.Held) × (alloc.vec.Vec (order.Name × items.Kit))
    × (alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × items.Blinds)) ×
    (alloc.vec.Vec pool.Open))
  := do
  loop
    (fun (self1, at1) => pool.Pool.drop_items_loop.body «prefix» index self1
      at1)
    (self, «at»)

/-- [serac::pool::{serac::pool::Pool}::drop_items]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.drop_items
  (self : pool.Pool) («prefix» : Slice Std.U8) (index : Std.Usize) :
  Result pool.Pool
  := do
  let (v, v1, v2, v3) ← pool.Pool.drop_items_loop self «prefix» index 0#usize
  ok { items := v, kits := v1, pools := v2, attempts := v3 }

/-- [serac::pool::{serac::pool::Pool}::drop_named]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.drop_named
  (self : pool.Pool) («prefix» : Slice Std.U8) (index : Std.Usize) :
  Result pool.Pool
  := do
  let self1 ← pool.Pool.drop_items self «prefix» index
  let self2 ← pool.Pool.drop_kits self1 «prefix» index
  pool.Pool.drop_pools self2 «prefix» index

/-- [serac::pool::{serac::pool::Pool}::pool]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.pool_loop.body
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × items.Blinds))
  («name» : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × Std.U32 × items.Blinds)) v i
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a «name»
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [serac::pool::{serac::pool::Pool}::pool]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.pool_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × items.Blinds))
  («name» : Array Std.U8 64#usize) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pool.Pool.pool_loop.body v «name» iter1 out1)
    (iter, out)

/-- [serac::pool::{serac::pool::Pool}::pool]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.pool
  (self : pool.Pool) («name» : Array Std.U8 64#usize) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.pools
  pool.Pool.pool_loop { start := 0#usize, «end» := i } self.pools «name» none

/-- Trait implementation: [serac::pool::{impl core::cmp::PartialEq<serac::pool::State> for serac::pool::State}]
    Source: 'serac/src/pool.rs' -/
@[reducible]
impl_def pool.State.Insts.CoreCmpPartialEqState : core.cmp.PartialEq pool.State
  pool.State := {
  eq := pool.State.Insts.CoreCmpPartialEqState.eq
  ne := core.cmp.PartialEq.ne.trait_default
    pool.State.Insts.CoreCmpPartialEqState
}

/-- [serac::pool::{serac::pool::Pool}::serves]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.serves
  (self : pool.Pool) (limits : view.Limits) (i : Std.Usize) (part : Std.Usize)
  (signers : Std.U32) :
  Result Bool
  := do
  let h ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
      self.items i
  let (sets, own) ←
    match h.item with
    | pool.Item.Block b => do
                           let i1 ← 1#usize + b.stage
                           ok (b.signers, i1)
    | pool.Item.Nonce y _ => ok (y.signers, 0#usize)
  let fits : Bool ←
    if part = own
    then ok true
    else
      if part > 0#usize
      then
        if own > 0#usize
        then
          do
          let i1 ← rule.STAGE
          let b ← view.Limits.holds limits i1
          ok (¬ b)
        else ok false
      else ok false
  if fits
  then
    if sets = signers
    then
      let h1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
          self.items i
      core.cmp.PartialEq.ne.trait_default
        pool.State.Insts.CoreCmpPartialEqState h1.state pool.State.Locked
    else
      let i1 ← rule.SETS
      let b ← view.Limits.holds limits i1
      if b
      then ok false
      else
        let h1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
            self.items i
        core.cmp.PartialEq.ne.trait_default
          pool.State.Insts.CoreCmpPartialEqState h1.state pool.State.Locked
  else ok false

/-- [serac::pool::{serac::pool::Pool}::find]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.find_loop.body
  (v : alloc.vec.Vec pool.Held) («name» : order.Name)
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
    let b ← order.Name.Insts.CoreCmpPartialEqName.eq h.name «name»
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [serac::pool::{serac::pool::Pool}::find]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.find_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held)
  («name» : order.Name) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pool.Pool.find_loop.body v «name» iter1 out1)
    (iter, out)

/-- [serac::pool::{serac::pool::Pool}::find]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.find
  (self : pool.Pool) («name» : order.Name) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len self.items
  pool.Pool.find_loop { start := 0#usize, «end» := i } self.items «name» none

/-- [serac::pool::{serac::pool::Pool}::admits]: loop body 1:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.admits_loop0_loop0.body
  (self : pool.Pool) (limits : view.Limits)
  (names : Slice (alloc.vec.Vec (Option order.Name))) (signers : Std.U32)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Bool) ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some part =>
    let v ← Slice.index_usize names k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        order.Name)) v part
    match o1 with
    | none => ok (cont (iter1, out, good))
    | some «name» =>
      let o2 ← pool.Pool.find self «name»
      match o2 with
      | none => ok (cont (iter1, out, false))
      | some i =>
        let b ← pool.Pool.serves self limits i part signers
        let out1 ← alloc.vec.Vec.push out i
        ok (cont (iter1, out1, good && b))

/-- [serac::pool::{serac::pool::Pool}::admits]: loop 1:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.admits_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (limits : view.Limits) (names : Slice (alloc.vec.Vec (Option order.Name)))
  (signers : Std.U32) (out : alloc.vec.Vec Std.Usize) (good : Bool)
  (k : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => pool.Pool.admits_loop0_loop0.body self limits
      names signers k iter1 out1 good1)
    (iter, out, good)

/-- [serac::pool::{serac::pool::Pool}::admits]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.admits_loop0.body
  (self : pool.Pool) (limits : view.Limits)
  (names : Slice (alloc.vec.Vec (Option order.Name))) (signers : Std.U32)
  (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Bool) ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some k =>
    let i ← signers >>> me
    let i1 ← lift (i &&& 1#u32)
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← 1#usize - i2
    let v ← Slice.index_usize names k
    let i4 := alloc.vec.Vec.len v
    let (out1, good1) ←
      pool.Pool.admits_loop0_loop0 { start := i3, «end» := i4 } self limits
        names signers out good k
    ok (cont (iter1, out1, good1))

/-- [serac::pool::{serac::pool::Pool}::admits]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.admits_loop0
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (limits : view.Limits) (names : Slice (alloc.vec.Vec (Option order.Name)))
  (signers : Std.U32) (me : Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (good : Bool) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => pool.Pool.admits_loop0.body self limits names
      signers me iter1 out1 good1)
    (iter, out, good)

/-- [serac::pool::{serac::pool::Pool}::admits]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.admits
  (self : pool.Pool) (limits : view.Limits)
  (names : Slice (alloc.vec.Vec (Option order.Name))) (signers : Std.U32)
  (me : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) seed_engine.Abort)
  := do
  let i := Slice.len names
  let (out, good) ←
    pool.Pool.admits_loop0 { start := 0#usize, «end» := i } self limits names
      signers me (alloc.vec.Vec.new Std.Usize) true
  if good
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err seed_engine.Abort.Used)

/-- [serac::pool::{serac::pool::Pool}::lock]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.lock_loop.body
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : pool.Pool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Pool) pool.Pool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize places i
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
        self.items i1
    let self1 ← pool.Pool.close_holder self h.state
    let i2 ← Slice.index_usize places i
    let (h1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice pool.Held)
        self1.items i2
    let v := index_mut_back { h1 with state := pool.State.Locked }
    ok (cont (iter1, { self1 with items := v }))

/-- [serac::pool::{serac::pool::Pool}::lock]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.lock_loop
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (places : Slice Std.Usize) :
  Result pool.Pool
  := do
  loop
    (fun (iter1, self1) => pool.Pool.lock_loop.body places iter1 self1)
    (iter, self)

/-- [serac::pool::{serac::pool::Pool}::lock]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.lock
  (self : pool.Pool) (limits : view.Limits) (places : Slice Std.Usize) :
  Result pool.Pool
  := do
  let i ← rule.LOCK
  let b ← view.Limits.holds limits i
  let i1 ← if b
           then ok (Slice.len places)
           else ok 0#usize
  pool.Pool.lock_loop { start := 0#usize, «end» := i1 } self places

/-- [serac::pool::{serac::pool::Pool}::fail]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.fail_loop.body
  (limits : view.Limits) (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec pool.Held) ×
    (alloc.vec.Vec (order.Name × items.Kit)) × (alloc.vec.Vec ((Array Std.U8
    64#usize) × Std.U32 × items.Blinds)) × (alloc.vec.Vec pool.Open)))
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
  else ok (done (self.items, self.kits, self.pools, self.attempts))

/-- [serac::pool::{serac::pool::Pool}::fail]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.fail_loop
  (self : pool.Pool) (limits : view.Limits) («at» : Std.Usize) :
  Result ((alloc.vec.Vec pool.Held) × (alloc.vec.Vec (order.Name × items.Kit))
    × (alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × items.Blinds)) ×
    (alloc.vec.Vec pool.Open))
  := do
  loop
    (fun (self1, at1) => pool.Pool.fail_loop.body limits self1 at1)
    (self, «at»)

/-- [serac::pool::{serac::pool::Pool}::fail]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.fail
  (self : pool.Pool) (limits : view.Limits) : Result pool.Pool := do
  let (v, v1, v2, v3) ← pool.Pool.fail_loop self limits 0#usize
  ok { items := v, kits := v1, pools := v2, attempts := v3 }

/-- [serac::pool::{serac::pool::Pool}::bind]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.bind
  (self : pool.Pool) (limits : view.Limits) («name» : order.Name)
  («to» : pool.State) (drops : Bool) :
  Result (Bool × pool.Pool)
  := do
  let o ← pool.Pool.find self «name»
  match o with
  | none => ok (false, self)
  | some i =>
    if drops
    then
      let i1 ← rule.VOID
      let b ← view.Limits.holds limits i1
      if b
      then
        let (_, v) ← alloc.vec.Vec.swap_remove Global self.items i
        ok (true, { self with items := v })
      else
        let (h, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            pool.Held) self.items i
        let v := index_mut_back { h with state := «to» }
        ok (true, { self with items := v })
    else
      let (h, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          pool.Held) self.items i
      let v := index_mut_back { h with state := «to» }
      ok (true, { self with items := v })

/-- [serac::pool::{serac::pool::Pool}::pass]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.pass_loop0.body
  (self : pool.Pool) (made : attempts.Made) :
  Result (ControlFlow (pool.Pool × attempts.Made) (pool.Pool × (Array Std.U8
    64#usize) × (alloc.vec.Vec attempts.Attempt)))
  := do
  let (o, v) ← alloc.vec.Vec.pop Global made.blocks
  match o with
  | none => ok (done (self, made.digest, made.attempts))
  | some p =>
    let (index, block) := p
    let v1 ←
      alloc.vec.Vec.push self.items
        ({
           «name» := { batch := made.digest, index },
           item := (pool.Item.Block block),
           state := pool.State.Locked
         } : pool.Held)
    ok (cont ({ self with items := v1 }, { made with blocks := v }))

/-- [serac::pool::{serac::pool::Pool}::pass]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.pass_loop0
  (self : pool.Pool) (made : attempts.Made) :
  Result (pool.Pool × (Array Std.U8 64#usize) × (alloc.vec.Vec
    attempts.Attempt))
  := do
  loop
    (fun (self1, made1) => pool.Pool.pass_loop0.body self1 made1)
    (self, made)

/-- [serac::pool::{serac::pool::Pool}::pass]: loop body 2:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.pass_loop1_loop0.body
  (limits : view.Limits) (order1 : Slice (alloc.vec.Vec (Option order.Name)))
  (a : Array Std.U8 64#usize) (k : Std.Usize) (stages : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool) (b : Bool)
  (names : alloc.vec.Vec order.Name) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Pool × Bool ×
    (alloc.vec.Vec order.Name) × Bool) (pool.Pool × Bool × (alloc.vec.Vec
    order.Name) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, b, names, whole))
  | some part =>
    let v ← Slice.index_usize order1 k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        order.Name)) v part
    let i ← k * stages
    let i1 ← i + part
    let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i1 1#usize
    let i3 ← i2 - 1#usize
    let «name» ←
      lift (core.option.Option.unwrap_or o1 ({ batch := a, index := i3 } :
        order.Name))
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

/-- [serac::pool::{serac::pool::Pool}::pass]: loop 2:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.pass_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (limits : view.Limits) (order1 : Slice (alloc.vec.Vec (Option order.Name)))
  (a : Array Std.U8 64#usize) (b : Bool) (k : Std.Usize)
  (names : alloc.vec.Vec order.Name) (whole : Bool) (stages : Std.Usize) :
  Result (pool.Pool × Bool × (alloc.vec.Vec order.Name) × Bool)
  := do
  loop
    (fun (iter1, self1, b1, names1, whole1) => pool.Pool.pass_loop1_loop0.body
      limits order1 a k stages iter1 self1 b1 names1 whole1)
    (iter, self, b, names, whole)

/-- [serac::pool::{serac::pool::Pool}::pass]: loop body 1:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.pass_loop1.body
  (limits : view.Limits) (order1 : Slice (alloc.vec.Vec (Option order.Name)))
  (signers : Std.U32) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec attempts.Attempt) (self : pool.Pool) :
  Result (ControlFlow ((alloc.vec.Vec attempts.Attempt) × pool.Pool) pool.Pool)
  := do
  let (o, v1) ← alloc.vec.Vec.pop Global v
  match o with
  | none => ok (done self)
  | some data =>
    let k := alloc.vec.Vec.len v1
    let v2 ← Slice.index_usize order1 k
    let i := alloc.vec.Vec.len v2
    let stages ← i - 1#usize
    let i1 ← 1#usize + stages
    let (self1, b, names, whole) ←
      pool.Pool.pass_loop1_loop0 { start := 0#usize, «end» := i1 } self limits
        order1 a data.void k (alloc.vec.Vec.new order.Name) (¬ data.void)
        stages
    let v3 ←
      alloc.vec.Vec.push self1.attempts
        ({
           batch := a,
           k,
           signers,
           names,
           data := { data with void := b },
           flight := none
         } : pool.Open)
    if whole
    then ok (cont (v1, { self1 with attempts := v3 }))
    else
      let i2 := alloc.vec.Vec.len v3
      let i3 ← i2 - 1#usize
      let self2 ← pool.Pool.close { self1 with attempts := v3 } i3
      ok (cont (v1, self2))

/-- [serac::pool::{serac::pool::Pool}::pass]: loop 1:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.pass_loop1
  (v : alloc.vec.Vec attempts.Attempt) (self : pool.Pool)
  (limits : view.Limits) (order1 : Slice (alloc.vec.Vec (Option order.Name)))
  (signers : Std.U32) (a : Array Std.U8 64#usize) :
  Result pool.Pool
  := do
  loop
    (fun (v1, self1) => pool.Pool.pass_loop1.body limits order1 signers a v1
      self1)
    (v, self)

/-- [serac::pool::{serac::pool::Pool}::pass]: loop body 3:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.pass_loop2.body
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

/-- [serac::pool::{serac::pool::Pool}::pass]: loop 3:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.pass_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held) :
  Result (alloc.vec.Vec pool.Held)
  := do
  loop
    (fun (iter1, v1) => pool.Pool.pass_loop2.body iter1 v1)
    (iter, v)

/-- [serac::pool::{serac::pool::Pool}::pass]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.pass
  (self : pool.Pool) (limits : view.Limits)
  (order1 : Slice (alloc.vec.Vec (Option order.Name))) (signers : Std.U32)
  (made : attempts.Made) :
  Result pool.Pool
  := do
  let (self1, a, v) ← pool.Pool.pass_loop0 self made
  let self2 ← pool.Pool.pass_loop1 v self1 limits order1 signers a
  let i := alloc.vec.Vec.len self2.items
  let v1 ← pool.Pool.pass_loop2 { start := 0#usize, «end» := i } self2.items
  ok { self2 with items := v1 }

/-- [serac::pool::{serac::pool::Open}::knows]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Open.knows_loop.body
  (v : alloc.vec.Vec order.Name) (batch : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice order.Name) v
        i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 n.batch batch
    ok (cont (iter1, out || b))

/-- [serac::pool::{serac::pool::Open}::knows]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Open.knows_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec order.Name)
  (batch : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pool.Open.knows_loop.body v batch iter1 out1)
    (iter, out)

/-- [serac::pool::{serac::pool::Open}::knows]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Open.knows
  (self : pool.Open) (batch : Array Std.U8 64#usize) : Result Bool := do
  let out ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.batch batch
  let i := alloc.vec.Vec.len self.names
  let out1 ←
    pool.Open.knows_loop { start := 0#usize, «end» := i } self.names batch out
  match self.flight with
  | none => ok out1
  | some flight =>
    match flight.kit with
    | none => ok out1
    | some kit =>
      let (n, _, _) := kit
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 n.batch
          batch
      ok (out1 || b)

/-- [serac::pool::{serac::pool::Pool}::knows]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.knows_loop0.body
  (v : alloc.vec.Vec pool.Held) (batch : Array Std.U8 64#usize)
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
        batch
    ok (cont (iter1, out || b))

/-- [serac::pool::{serac::pool::Pool}::knows]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.knows_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Held)
  (batch : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pool.Pool.knows_loop0.body v batch iter1 out1)
    (iter, out)

/-- [serac::pool::{serac::pool::Pool}::knows]: loop body 1:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.knows_loop1.body
  (v : alloc.vec.Vec (order.Name × items.Kit)) (batch : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (order.Name ×
        items.Kit)) v i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 n.batch batch
    ok (cont (iter1, out || b))

/-- [serac::pool::{serac::pool::Pool}::knows]: loop 1:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.knows_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (order.Name × items.Kit)) (batch : Array Std.U8 64#usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pool.Pool.knows_loop1.body v batch iter1 out1)
    (iter, out)

/-- [serac::pool::{serac::pool::Pool}::knows]: loop body 2:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.knows_loop2.body
  (v : alloc.vec.Vec pool.Open) (batch : Array Std.U8 64#usize)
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
    let b ← pool.Open.knows o1 batch
    ok (cont (iter1, out || b))

/-- [serac::pool::{serac::pool::Pool}::knows]: loop 2:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.knows_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Open)
  (batch : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pool.Pool.knows_loop2.body v batch iter1 out1)
    (iter, out)

/-- [serac::pool::{serac::pool::Pool}::knows]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.knows
  (self : pool.Pool) (batch : Array Std.U8 64#usize) : Result Bool := do
  let o ← pool.Pool.pool self batch
  let out := core.option.Option.is_some o
  let i := alloc.vec.Vec.len self.items
  let out1 ←
    pool.Pool.knows_loop0 { start := 0#usize, «end» := i } self.items batch out
  let i1 := alloc.vec.Vec.len self.kits
  let out2 ←
    pool.Pool.knows_loop1 { start := 0#usize, «end» := i1 } self.kits batch
      out1
  let i2 := alloc.vec.Vec.len self.attempts
  pool.Pool.knows_loop2 { start := 0#usize, «end» := i2 } self.attempts batch
    out2

/-- [serac::pool::{serac::pool::Pool}::close_flights]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.close_flights_loop.body
  (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec pool.Held) ×
    (alloc.vec.Vec (order.Name × items.Kit)) × (alloc.vec.Vec ((Array Std.U8
    64#usize) × Std.U32 × items.Blinds)) × (alloc.vec.Vec pool.Open)))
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
  else ok (done (self.items, self.kits, self.pools, self.attempts))

/-- [serac::pool::{serac::pool::Pool}::close_flights]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.close_flights_loop
  (self : pool.Pool) («at» : Std.Usize) :
  Result ((alloc.vec.Vec pool.Held) × (alloc.vec.Vec (order.Name × items.Kit))
    × (alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × items.Blinds)) ×
    (alloc.vec.Vec pool.Open))
  := do
  loop
    (fun (self1, at1) => pool.Pool.close_flights_loop.body self1 at1)
    (self, «at»)

/-- [serac::pool::{serac::pool::Pool}::close_flights]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.close_flights (self : pool.Pool) : Result pool.Pool := do
  let (v, v1, v2, v3) ← pool.Pool.close_flights_loop self 0#usize
  ok { items := v, kits := v1, pools := v2, attempts := v3 }

/-- [serac::pool::{serac::pool::Pool}::bound]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.bound
  (self : pool.Pool) («at» : Std.Usize) (part : Std.Usize) :
  Result (core.result.Result Std.Usize seed_engine.Abort)
  := do
  let «open» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
      self.attempts «at»
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice order.Name)
      «open».names part
  let o ← pool.Pool.find self n
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
        self.items i
    let b ←
      pool.State.Insts.CoreCmpPartialEqState.eq h.state (pool.State.Bound
        «open».batch «open».k)
    if b
    then ok (core.result.Result.Ok i)
    else ok (core.result.Result.Err seed_engine.Abort.Used)

/-- [serac::pool::{serac::pool::Pool}::kit]: loop body 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop_body]
def _root_.serac.pool.Pool.kit_loop.body
  (v : alloc.vec.Vec (order.Name × items.Kit)) («prefix» : Slice Std.U8)
  (index : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Option Std.Usize) :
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
      let (n, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (order.Name
          × items.Kit)) v i
      if n.index = index
      then
        let (n1, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (order.Name × items.Kit)) v i
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) n1.batch
            { «end» := 8#usize }
        let b1 ←
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s «prefix»
        if b1
        then ok (cont (iter1, o))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [serac::pool::{serac::pool::Pool}::kit]: loop 0:
    Source: 'serac/src/pool.rs' -/
@[rust_loop]
def _root_.serac.pool.Pool.kit_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (order.Name × items.Kit)) («prefix» : Slice Std.U8)
  (index : Std.Usize) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pool.Pool.kit_loop.body v «prefix» index iter1 out1)
    (iter, out)

/-- [serac::pool::{serac::pool::Pool}::kit]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Pool.kit
  (self : pool.Pool) («prefix» : Slice Std.U8) (index : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.kits
  pool.Pool.kit_loop { start := 0#usize, «end» := i } self.kits «prefix» index
    none

/-- [serac::pool::{impl core::ops::drop::Drop for serac::pool::Flight}::drop]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.Flight.Insts.CoreOpsDropDrop.drop
  (self : pool.Flight) : Result pool.Flight := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.rest
  let i ←
    zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes self.point
  let p ←
    Pair.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.own
  ok { self with rest := v, point := i, own := p }

/-- [serac::pool::{impl core::clone::Clone for serac::pool::State}::clone]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.State.Insts.CoreCloneClone.clone
  (self : pool.State) : Result pool.State := do
  ok self

/-- Trait implementation: [serac::pool::{impl core::clone::Clone for serac::pool::State}]
    Source: 'serac/src/pool.rs' -/
@[reducible]
def _root_.serac.pool.State.Insts.CoreCloneClone : core.clone.Clone pool.State := {
  clone := pool.State.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [serac::pool::{impl core::marker::Copy for serac::pool::State}]
    Source: 'serac/src/pool.rs' -/
@[reducible]
def _root_.serac.pool.State.Insts.CoreMarkerCopy : core.marker.Copy pool.State := {
  cloneInst := pool.State.Insts.CoreCloneClone
}

/-- Trait implementation: [serac::pool::{impl core::marker::StructuralPartialEq for serac::pool::State}]
    Source: 'serac/src/pool.rs' -/
@[reducible]
def _root_.serac.pool.State.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq pool.State := {
}

/-- [serac::pool::{impl core::cmp::Eq for serac::pool::State}::assert_fields_are_eq]:
    Source: 'serac/src/pool.rs' -/
def _root_.serac.pool.State.Insts.CoreCmpEq.assert_fields_are_eq
  (self : pool.State) : Result Unit := do
  ok ()

/-- Trait implementation: [serac::pool::{impl core::cmp::Eq for serac::pool::State}]
    Source: 'serac/src/pool.rs' -/
@[reducible]
def _root_.serac.pool.State.Insts.CoreCmpEq : core.cmp.Eq pool.State := {
  partialEqInst := pool.State.Insts.CoreCmpPartialEqState
  assert_fields_are_eq := pool.State.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [serac::pool::{impl core::ops::drop::Drop for serac::pool::Flight}]
    Source: 'serac/src/pool.rs' -/
@[reducible]
def _root_.serac.pool.Flight.Insts.CoreOpsDropDrop : core.ops.drop.Drop pool.Flight := {
  drop := pool.Flight.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [serac::pool::{impl core::default::Default for serac::pool::Pool}]
    Source: 'serac/src/pool.rs' -/
@[reducible]
def _root_.serac.pool.Pool.Insts.CoreDefaultDefault : core.default.Default pool.Pool := {
  default := pool.Pool.Insts.CoreDefaultDefault.default
}

end serac
