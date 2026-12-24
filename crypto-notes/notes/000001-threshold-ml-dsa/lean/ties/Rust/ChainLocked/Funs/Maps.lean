-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.CoreSrcBorrow
import Rust.Std.Extra.MapIter
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::maps::keys]: loop body 0:
    Source: 'locked/src/maps.rs' -/
@[rust_loop_body]
def _root_.chain_locked.maps.keys_loop.body
  {V : Type} (iter : alloc.collections.btree.map.Keys Std.U64 V)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Keys Std.U64 V) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next
      iter
  match o with
  | none => ok (done out)
  | some key => let out1 ← alloc.vec.Vec.push out key
                ok (cont (iter1, out1))

/-- [chain_locked::maps::keys]: loop 0:
    Source: 'locked/src/maps.rs' -/
@[rust_loop]
def _root_.chain_locked.maps.keys_loop
  {V : Type} (iter : alloc.collections.btree.map.Keys Std.U64 V)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => maps.keys_loop.body iter1 out1)
    (iter, out)

/-- [chain_locked::maps::keys]:
    Source: 'locked/src/maps.rs' -/
def _root_.chain_locked.maps.keys
  {V : Type} (map : alloc.collections.btree.map.BTreeMap Std.U64 V Global) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.keys core.core.clone.CloneGlobal map
  maps.keys_loop iter (alloc.vec.Vec.new Std.U64)

/-- [chain_locked::maps::outside]:
    Source: 'locked/src/maps.rs' -/
def _root_.chain_locked.maps.outside
  (key : Std.U64) (least : Std.U64) («end» : Option Std.U64) :
  Result Bool
  := do
  match «end» with
  | none => ok (key < least)
  | some end1 => if key < least
                 then ok true
                 else ok (key >= end1)

/-- [chain_locked::maps::keep]: loop body 0:
    Source: 'locked/src/maps.rs' -/
@[rust_loop_body]
def _root_.chain_locked.maps.keep_loop.body
  {V : Type} (least : Std.U64) («end» : Option Std.U64)
  (keys : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (map : alloc.collections.btree.map.BTreeMap Std.U64 V Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.map.BTreeMap Std.U64 V Global))
    (alloc.collections.btree.map.BTreeMap Std.U64 V Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done map)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) keys
        k
    let b ← maps.outside i least «end»
    if b
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
          keys k
      let (_, map1) ←
        alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
          (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
          map i1
      ok (cont (iter1, map1))
    else ok (cont (iter1, map))

/-- [chain_locked::maps::keep]: loop 0:
    Source: 'locked/src/maps.rs' -/
@[rust_loop]
def _root_.chain_locked.maps.keep_loop
  {V : Type} (iter : core.ops.range.Range Std.Usize)
  (map : alloc.collections.btree.map.BTreeMap Std.U64 V Global)
  (least : Std.U64) («end» : Option Std.U64) (keys : alloc.vec.Vec Std.U64) :
  Result (alloc.collections.btree.map.BTreeMap Std.U64 V Global)
  := do
  loop
    (fun (iter1, map1) => maps.keep_loop.body least «end» keys iter1 map1)
    (iter, map)

/-- [chain_locked::maps::keep]:
    Source: 'locked/src/maps.rs' -/
def _root_.chain_locked.maps.keep
  {V : Type} (map : alloc.collections.btree.map.BTreeMap Std.U64 V Global)
  (least : Std.U64) («end» : Option Std.U64) :
  Result (alloc.collections.btree.map.BTreeMap Std.U64 V Global)
  := do
  let keys ← maps.keys map
  let i := alloc.vec.Vec.len keys
  maps.keep_loop { start := 0#usize, «end» := i } map least «end» keys

end chain_locked
