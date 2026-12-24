-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Pool
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::keeper::ATTEMPTS]
    Source: 'ogive/src/keeper.rs' -/
@[global_simps, irreducible] def _root_.ogive.keeper.ATTEMPTS : Std.Usize := 1024#usize

/-- [ogive::keeper::STATES]
    Source: 'ogive/src/keeper.rs' -/
@[global_simps, irreducible] def _root_.ogive.keeper.STATES : Std.Usize := 16#usize

/-- [ogive::keeper::{ogive::keeper::Keeper}::room_for_block]: loop body 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop_body]
def _root_.ogive.keeper.Keeper.room_for_block_loop0.body
  (v : alloc.vec.Vec block.Block) (iter : core.ops.range.Range Std.Usize)
  (held : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some «at» =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice block.Block) v
        «at»
    let held1 ← held + b.count
    ok (cont (iter1, held1))

/-- [ogive::keeper::{ogive::keeper::Keeper}::room_for_block]: loop 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop]
def _root_.ogive.keeper.Keeper.room_for_block_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec block.Block)
  (held : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, held1) => keeper.Keeper.room_for_block_loop0.body v iter1
      held1)
    (iter, held)

/-- [ogive::keeper::{ogive::keeper::Keeper}::room_for_block]: loop body 1:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop_body]
def _root_.ogive.keeper.Keeper.room_for_block_loop1.body
  (v : alloc.vec.Vec list.List) (iter : core.ops.range.Range Std.Usize)
  (held : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some «at» =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v
        «at»
    let i := alloc.vec.Vec.len l.attempts
    let held1 ← held + i
    ok (cont (iter1, held1))

/-- [ogive::keeper::{ogive::keeper::Keeper}::room_for_block]: loop 1:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop]
def _root_.ogive.keeper.Keeper.room_for_block_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  (held : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, held1) => keeper.Keeper.room_for_block_loop1.body v iter1
      held1)
    (iter, held)

/-- [ogive::keeper::{ogive::keeper::Keeper}::room_for_block]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.room_for_block
  (self : keeper.Keeper) (count : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.free
  let held ← i + count
  let i1 := alloc.vec.Vec.len self.blocks
  let held1 ←
    keeper.Keeper.room_for_block_loop0 { start := 0#usize, «end» := i1 }
      self.blocks held
  let i2 := alloc.vec.Vec.len self.lists
  let held2 ←
    keeper.Keeper.room_for_block_loop1 { start := 0#usize, «end» := i2 }
      self.lists held1
  let i3 := alloc.vec.Vec.len self.blocks
  if i3 < keeper.STATES
  then ok (held2 <= keeper.ATTEMPTS)
  else ok false

/-- [ogive::list::{ogive::list::List}::reads]: loop body 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop_body]
def _root_.ogive.list.List.reads_loop.body
  (v : alloc.vec.Vec keeper.Attempt) (pool1 : Array Std.U8 16#usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keeper.Attempt) v k
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a.pool pool1
    ok (cont (iter1, found || b))

/-- [ogive::list::{ogive::list::List}::reads]: loop 0:
    Source: 'ogive/src/list.rs' -/
@[rust_loop]
def _root_.ogive.list.List.reads_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keeper.Attempt)
  (pool1 : Array Std.U8 16#usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => list.List.reads_loop.body v pool1 iter1 found1)
    (iter, found)

/-- [ogive::list::{ogive::list::List}::reads]:
    Source: 'ogive/src/list.rs' -/
def _root_.ogive.list.List.reads
  (self : list.List) (pool1 : Array Std.U8 16#usize) : Result Bool := do
  let found ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.pool pool1
  let i := alloc.vec.Vec.len self.attempts
  list.List.reads_loop { start := 0#usize, «end» := i } self.attempts pool1
    found

/-- [ogive::keeper::{ogive::keeper::Keeper}::pool]: loop body 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop_body]
def _root_.ogive.keeper.Keeper.pool_loop.body
  (self : keeper.Keeper) («name» : Array Std.U8 16#usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec pool.Pool) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.pools
  if «at» < i
  then
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Pool)
        self.pools «at»
    let a ← pool.Pool.name p
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a «name»
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done (self.pools, «at»))
  else ok (done (self.pools, «at»))

/-- [ogive::keeper::{ogive::keeper::Keeper}::pool]: loop 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop]
def _root_.ogive.keeper.Keeper.pool_loop
  (self : keeper.Keeper) («name» : Array Std.U8 16#usize) («at» : Std.Usize) :
  Result ((alloc.vec.Vec pool.Pool) × Std.Usize)
  := do
  loop
    (fun at1 => keeper.Keeper.pool_loop.body self «name» at1)
    «at»

/-- [ogive::keeper::{ogive::keeper::Keeper}::pool]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.pool
  (self : keeper.Keeper) («name» : Array Std.U8 16#usize) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let (v, «at») ← keeper.Keeper.pool_loop self «name» 0#usize
  let i := alloc.vec.Vec.len v
  if «at» < i
  then ok (core.result.Result.Ok «at»)
  else ok (core.result.Result.Err Abort.Refused)

/-- [ogive::keeper::{ogive::keeper::Keeper}::forget]: loop body 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop_body]
def _root_.ogive.keeper.Keeper.forget_loop0.body
  («name» : Array Std.U8 16#usize) (v : alloc.vec.Vec list.List)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec list.List) × Std.Usize) (alloc.vec.Vec
    list.List))
  := do
  if «at» > 0#usize
  then
    let at1 ← «at» - 1#usize
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v
        at1
    let b ← list.List.reads l «name»
    if b
    then let (_, v1) ← alloc.vec.Vec.remove Global v at1
         ok (cont (v1, at1))
    else ok (cont (v, at1))
  else ok (done v)

/-- [ogive::keeper::{ogive::keeper::Keeper}::forget]: loop 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop]
def _root_.ogive.keeper.Keeper.forget_loop0
  (v : alloc.vec.Vec list.List) («name» : Array Std.U8 16#usize)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec list.List)
  := do
  loop
    (fun (v1, at1) => keeper.Keeper.forget_loop0.body «name» v1 at1)
    (v, «at»)

/-- [ogive::keeper::{ogive::keeper::Keeper}::forget]: loop body 1:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop_body]
def _root_.ogive.keeper.Keeper.forget_loop1.body
  («name» : Array Std.U8 16#usize) (v : alloc.vec.Vec block.Block)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec block.Block) × Std.Usize) (alloc.vec.Vec
    block.Block))
  := do
  if «at» > 0#usize
  then
    let at1 ← «at» - 1#usize
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice block.Block) v
        at1
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 b.pool «name»
    if b1
    then let (_, v1) ← alloc.vec.Vec.remove Global v at1
         ok (cont (v1, at1))
    else ok (cont (v, at1))
  else ok (done v)

/-- [ogive::keeper::{ogive::keeper::Keeper}::forget]: loop 1:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop]
def _root_.ogive.keeper.Keeper.forget_loop1
  (v : alloc.vec.Vec block.Block) («name» : Array Std.U8 16#usize)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec block.Block)
  := do
  loop
    (fun (v1, at1) => keeper.Keeper.forget_loop1.body «name» v1 at1)
    (v, «at»)

/-- [ogive::keeper::{ogive::keeper::Keeper}::forget]: loop body 2:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop_body]
def _root_.ogive.keeper.Keeper.forget_loop2.body
  («name» : Array Std.U8 16#usize) (v : alloc.vec.Vec keeper.Attempt)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec keeper.Attempt) × Std.Usize)
    (alloc.vec.Vec keeper.Attempt))
  := do
  if «at» > 0#usize
  then
    let at1 ← «at» - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        keeper.Attempt) v at1
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a.pool «name»
    if b
    then let (_, v1) ← alloc.vec.Vec.remove Global v at1
         ok (cont (v1, at1))
    else ok (cont (v, at1))
  else ok (done v)

/-- [ogive::keeper::{ogive::keeper::Keeper}::forget]: loop 2:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop]
def _root_.ogive.keeper.Keeper.forget_loop2
  (v : alloc.vec.Vec keeper.Attempt) («name» : Array Std.U8 16#usize)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec keeper.Attempt)
  := do
  loop
    (fun (v1, at1) => keeper.Keeper.forget_loop2.body «name» v1 at1)
    (v, «at»)

/-- [ogive::keeper::{ogive::keeper::Keeper}::forget]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.forget
  (self : keeper.Keeper) («name» : Array Std.U8 16#usize) :
  Result keeper.Keeper
  := do
  let «at» := alloc.vec.Vec.len self.lists
  let v ← keeper.Keeper.forget_loop0 self.lists «name» «at»
  let at1 := alloc.vec.Vec.len self.blocks
  let v1 ← keeper.Keeper.forget_loop1 self.blocks «name» at1
  let at2 := alloc.vec.Vec.len self.free
  let v2 ← keeper.Keeper.forget_loop2 self.free «name» at2
  let r ←
    keeper.Keeper.pool { self with blocks := v1, free := v2, lists := v }
      «name»
  match r with
  | core.result.Result.Ok at3 =>
    let (_, v3) ← alloc.vec.Vec.remove Global self.pools at3
    ok { self with pools := v3, blocks := v1, free := v2, lists := v }
  | core.result.Result.Err _ =>
    ok { self with blocks := v1, free := v2, lists := v }

/-- [ogive::keeper::{ogive::keeper::Keeper}::take_list]: loop body 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop_body]
def _root_.ogive.keeper.Keeper.take_list_loop.body
  (self : keeper.Keeper) («name» : Array Std.U8 16#usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize (signer.Signer × (alloc.vec.Vec pool.Pool) ×
    (alloc.vec.Vec block.Block) × (alloc.vec.Vec keeper.Attempt) ×
    (alloc.vec.Vec list.List) × (alloc.vec.Vec (Array Std.U8 16#usize)) ×
    Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.lists
  if «at» < i
  then
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self.lists «at»
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 l.name «name»
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else
      ok (done (self.s, self.pools, self.blocks, self.free, self.lists,
        self.named, «at»))
  else
    ok (done (self.s, self.pools, self.blocks, self.free, self.lists,
      self.named, «at»))

/-- [ogive::keeper::{ogive::keeper::Keeper}::take_list]: loop 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop]
def _root_.ogive.keeper.Keeper.take_list_loop
  (self : keeper.Keeper) («name» : Array Std.U8 16#usize) («at» : Std.Usize) :
  Result (signer.Signer × (alloc.vec.Vec pool.Pool) × (alloc.vec.Vec
    block.Block) × (alloc.vec.Vec keeper.Attempt) × (alloc.vec.Vec list.List) ×
    (alloc.vec.Vec (Array Std.U8 16#usize)) × Std.Usize)
  := do
  loop
    (fun at1 => keeper.Keeper.take_list_loop.body self «name» at1)
    «at»

/-- [ogive::keeper::{ogive::keeper::Keeper}::take_list]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.take_list
  (self : keeper.Keeper) («name» : Array Std.U8 16#usize) :
  Result ((core.result.Result list.List Abort) × keeper.Keeper)
  := do
  let (s, v, v1, v2, v3, v4, «at») ←
    keeper.Keeper.take_list_loop self «name» 0#usize
  let i := alloc.vec.Vec.len v3
  if «at» < i
  then
    let (l, v5) ← alloc.vec.Vec.remove Global v3 «at»
    ok (core.result.Result.Ok l,
      { s, pools := v, blocks := v1, free := v2, lists := v5, named := v4 })
  else
    ok (core.result.Result.Err Abort.Refused,
      { s, pools := v, blocks := v1, free := v2, lists := v3, named := v4 })

/-- [ogive::keeper::head]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.head
  (request : Slice Std.U8) :
  Result (core.result.Result (Array Std.U8 16#usize) Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, _) ← pack.Reader.array 16#usize r request
  ok r1

/-- [ogive::keeper::NAMES]
    Source: 'ogive/src/keeper.rs' -/
@[global_simps, irreducible]
def _root_.ogive.keeper.NAMES : Result Std.Usize := 1#usize <<< 16#i32

/-- [ogive::keeper::{ogive::keeper::Keeper}::new]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.new (s : signer.Signer) : Result keeper.Keeper := do
  ok
    {
      s,
      pools := (alloc.vec.Vec.new pool.Pool),
      blocks := (alloc.vec.Vec.new block.Block),
      free := (alloc.vec.Vec.new keeper.Attempt),
      lists := (alloc.vec.Vec.new list.List),
      named := (alloc.vec.Vec.new (Array Std.U8 16#usize))
    }

/-- [ogive::keeper::{ogive::keeper::Keeper}::signer]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.signer (self : keeper.Keeper) : Result signer.Signer := do
  ok self.s

/-- [ogive::keeper::{ogive::keeper::Keeper}::free]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.impl.free (self : keeper.Keeper) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.free)

/-- [ogive::keeper::{ogive::keeper::Keeper}::lists]: loop body 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop_body]
def _root_.ogive.keeper.Keeper.impl.lists_loop.body
  (v : alloc.vec.Vec list.List) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 16#usize))) (alloc.vec.Vec (Array Std.U8 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v
        «at»
    let out1 ← alloc.vec.Vec.push out l.name
    ok (cont (iter1, out1))

/-- [ogive::keeper::{ogive::keeper::Keeper}::lists]: loop 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop]
def _root_.ogive.keeper.Keeper.impl.lists_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  (out : alloc.vec.Vec (Array Std.U8 16#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 16#usize))
  := do
  loop
    (fun (iter1, out1) => keeper.Keeper.impl.lists_loop.body v iter1 out1)
    (iter, out)

/-- [ogive::keeper::{ogive::keeper::Keeper}::lists]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.impl.lists
  (self : keeper.Keeper) : Result (alloc.vec.Vec (Array Std.U8 16#usize)) := do
  let i := alloc.vec.Vec.len self.lists
  keeper.Keeper.impl.lists_loop { start := 0#usize, «end» := i } self.lists
    (alloc.vec.Vec.new (Array Std.U8 16#usize))

/-- [ogive::keeper::{ogive::keeper::Keeper}::keep]: loop body 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop_body]
def _root_.ogive.keeper.Keeper.keep_loop.body
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) («name» : Array Std.U8 16#usize)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some «at» =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        16#usize)) v «at»
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a «name»
    ok (cont (iter1, fine && b))

/-- [ogive::keeper::{ogive::keeper::Keeper}::keep]: loop 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop]
def _root_.ogive.keeper.Keeper.keep_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 16#usize)) («name» : Array Std.U8 16#usize)
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => keeper.Keeper.keep_loop.body v «name» iter1 fine1)
    (iter, fine)

/-- [ogive::keeper::{ogive::keeper::Keeper}::keep]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.keep
  (self : keeper.Keeper) (pool1 : pool.Pool) :
  Result ((core.result.Result Unit Abort) × keeper.Keeper)
  := do
  let «name» ← pool.Pool.name pool1
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 pool1.gid
      self.s.g.gid
  let fine ← if b
             then ok (pool1.i = self.s.i)
             else ok false
  let i := alloc.vec.Vec.len self.named
  let fine1 ←
    keeper.Keeper.keep_loop { start := 0#usize, «end» := i } self.named «name»
      fine
  if fine1
  then
    let i1 := alloc.vec.Vec.len self.pools
    if i1 >= keeper.STATES
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let i2 := alloc.vec.Vec.len self.named
      let i3 ← keeper.NAMES
      if i2 >= i3
      then ok (core.result.Result.Err Abort.Refused, self)
      else
        let v ← alloc.vec.Vec.push self.named «name»
        let v1 ← alloc.vec.Vec.push self.pools pool1
        ok (core.result.Result.Ok (), { self with pools := v1, named := v })
  else ok (core.result.Result.Err Abort.Refused, self)

/-- [ogive::keeper::{ogive::keeper::Keeper}::close]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.close
  (self : keeper.Keeper) («name» : Array Std.U8 16#usize) :
  Result keeper.Keeper
  := do
  let (_, self1) ← keeper.Keeper.take_list self «name»
  ok self1

/-- [ogive::keeper::{ogive::keeper::Keeper}::drop_blocks]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.drop_blocks
  (self : keeper.Keeper) : Result keeper.Keeper := do
  let v ← alloc.vec.Vec.clear Global self.blocks
  ok { self with blocks := v }

/-- [ogive::keeper::{ogive::keeper::Keeper}::room_for_list]: loop body 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop_body]
def _root_.ogive.keeper.Keeper.room_for_list_loop.body
  (v : alloc.vec.Vec list.List) («name» : Array Std.U8 16#usize)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some «at» =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v
        «at»
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 l.name «name»
    ok (cont (iter1, fine && b))

/-- [ogive::keeper::{ogive::keeper::Keeper}::room_for_list]: loop 0:
    Source: 'ogive/src/keeper.rs' -/
@[rust_loop]
def _root_.ogive.keeper.Keeper.room_for_list_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  («name» : Array Std.U8 16#usize) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => keeper.Keeper.room_for_list_loop.body v «name» iter1
      fine1)
    (iter, fine)

/-- [ogive::keeper::{ogive::keeper::Keeper}::room_for_list]:
    Source: 'ogive/src/keeper.rs' -/
def _root_.ogive.keeper.Keeper.room_for_list
  (self : keeper.Keeper) («name» : Array Std.U8 16#usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.lists
  let i1 := alloc.vec.Vec.len self.lists
  keeper.Keeper.room_for_list_loop { start := 0#usize, «end» := i1 } 
    self.lists «name» (i < keeper.STATES)

end ogive
