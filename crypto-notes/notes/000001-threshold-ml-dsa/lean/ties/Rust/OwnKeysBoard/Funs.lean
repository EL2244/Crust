-- Written by code/translate.sh from the crate own-key-timelock. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OwnKeysBoard.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace own_key_timelock

variable [X : own_key_timelock.Ext]

/-- [own_key_timelock::board::{impl core::clone::Clone for own_key_timelock::board::Cutoffs}::clone]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Cutoffs.Insts.CoreCloneClone.clone
  (self : board.Cutoffs) : Result board.Cutoffs := do
  ok self

/-- Trait implementation: [own_key_timelock::board::{impl core::clone::Clone for own_key_timelock::board::Cutoffs}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.Cutoffs.Insts.CoreCloneClone : core.clone.Clone board.Cutoffs := {
  clone := board.Cutoffs.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [own_key_timelock::board::{impl core::marker::Copy for own_key_timelock::board::Cutoffs}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.Cutoffs.Insts.CoreMarkerCopy : core.marker.Copy board.Cutoffs := {
  cloneInst := board.Cutoffs.Insts.CoreCloneClone
}

/-- [own_key_timelock::board::{impl core::fmt::Debug for own_key_timelock::board::Cutoffs}::fmt]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Cutoffs.Insts.CoreFmtDebug.fmt
  (self : board.Cutoffs) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugU64 self.plan
  let dyn1 := Dyn.mk _ core.fmt.DebugU64 self.digests
  let dyn2 := Dyn.mk _ core.fmt.DebugU64 self.salt
  let dyn3 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU64) self.keys
  core.fmt.Formatter.debug_struct_field4_finish f (Rust.toStr "Cutoffs") (Rust.toStr
    "plan") dyn (Rust.toStr "digests") dyn1 (Rust.toStr "salt") dyn2 (Rust.toStr "keys") dyn3

/-- Trait implementation: [own_key_timelock::board::{impl core::fmt::Debug for own_key_timelock::board::Cutoffs}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.Cutoffs.Insts.CoreFmtDebug : core.fmt.Debug board.Cutoffs := {
  fmt := board.Cutoffs.Insts.CoreFmtDebug.fmt
}

/-- [own_key_timelock::board::{impl core::clone::Clone for own_key_timelock::board::Place}::clone]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Place.Insts.CoreCloneClone.clone
  (self : board.Place) : Result board.Place := do
  ok self

/-- Trait implementation: [own_key_timelock::board::{impl core::clone::Clone for own_key_timelock::board::Place}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.Place.Insts.CoreCloneClone : core.clone.Clone board.Place := {
  clone := board.Place.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [own_key_timelock::board::{impl core::marker::Copy for own_key_timelock::board::Place}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.Place.Insts.CoreMarkerCopy : core.marker.Copy board.Place := {
  cloneInst := board.Place.Insts.CoreCloneClone
}

/-- [own_key_timelock::board::{impl core::fmt::Debug for own_key_timelock::board::Place}::fmt]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Place.Insts.CoreFmtDebug.fmt
  (self : board.Place) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugU64 self.height
  let dyn1 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU64) self.index
  core.fmt.Formatter.debug_struct_field2_finish f (Rust.toStr "Place") (Rust.toStr
    "height") dyn (Rust.toStr "index") dyn1

/-- Trait implementation: [own_key_timelock::board::{impl core::fmt::Debug for own_key_timelock::board::Place}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.Place.Insts.CoreFmtDebug : core.fmt.Debug board.Place := {
  fmt := board.Place.Insts.CoreFmtDebug.fmt
}

/-- [own_key_timelock::board::before]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.before (a : board.Place) (b : board.Place) : Result Bool := do
  if a.height < b.height
  then ok true
  else if a.height = b.height
       then ok (a.index < b.index)
       else ok false

/-- [own_key_timelock::board::unseen]: loop body 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.board.unseen_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec board.Place) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    board.Place)) (alloc.vec.Vec board.Place))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ←
      alloc.vec.Vec.push out
        ({ height := core.num.U64.MAX, index := core.num.U64.MAX } :
        board.Place)
    ok (cont (iter1, out1))

/-- [own_key_timelock::board::unseen]: loop 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop]
def _root_.own_key_timelock.board.unseen_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec board.Place) :
  Result (alloc.vec.Vec board.Place)
  := do
  loop
    (fun (iter1, out1) => board.unseen_loop.body iter1 out1)
    (iter, out)

/-- [own_key_timelock::board::unseen]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.unseen (n : Std.Usize) : Result (alloc.vec.Vec board.Place) := do
  let out := alloc.vec.Vec.with_capacity board.Place n
  board.unseen_loop { start := 0#usize, «end» := n } out

/-- [own_key_timelock::board::committee]: loop body 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.board.committee_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let v ← Slice.index_usize keys j
    let s := alloc.vec.Vec.deref v
    let x1 ← mldsa.keccak.Xof.absorb_string x s
    ok (cont (iter1, x1))

/-- [own_key_timelock::board::committee]: loop 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop]
def _root_.own_key_timelock.board.committee_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => board.committee_loop.body keys iter1 x1)
    (iter, x)

/-- [own_key_timelock::board::committee]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.committee
  (set : mldsa.params.Set) (cutoffs : board.Cutoffs) (source : Slice Std.U8)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 26#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 99#u8,
        111#u8, 109#u8, 109#u8, 105#u8, 116#u8, 116#u8, 101#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let i ← mldsa.params.Set.pk_len set
  let i1 ← lift (UScalar.cast .U64 i)
  let a ← lift (core.num.U64.to_le_bytes i1)
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let a1 ← lift (core.num.U64.to_le_bytes cutoffs.plan)
  let s2 ← lift (Array.to_slice a1)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let a2 ← lift (core.num.U64.to_le_bytes cutoffs.digests)
  let s3 ← lift (Array.to_slice a2)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s3
  let a3 ← lift (core.num.U64.to_le_bytes cutoffs.salt)
  let s4 ← lift (Array.to_slice a3)
  let x4 ← mldsa.keccak.Xof.absorb_string x3 s4
  let a4 ← lift (core.num.U64.to_le_bytes cutoffs.keys)
  let s5 ← lift (Array.to_slice a4)
  let x5 ← mldsa.keccak.Xof.absorb_string x4 s5
  let x6 ← mldsa.keccak.Xof.absorb_string x5 source
  let i2 := Slice.len keys
  let x7 ← board.committee_loop { start := 0#usize, «end» := i2 } keys x6
  mldsa.keccak.Xof.digest64 x7

/-- [own_key_timelock::board::salt_of]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.salt_of
  (epoch : table.Epoch) (seed : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 115#u8,
        97#u8, 108#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let v ← table.Epoch.encode epoch
  let s1 := alloc.vec.Vec.deref v
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let x2 ← mldsa.keccak.Xof.absorb_string x1 seed
  mldsa.keccak.Xof.digest32 x2

/-- [own_key_timelock::board::erased]: loop body 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.board.erased_loop.body
  (secret : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (seen : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seen)
  | some i =>
    let i1 ← Slice.index_usize secret i
    let seen1 ← lift (seen ||| i1)
    ok (cont (iter1, seen1))

/-- [own_key_timelock::board::erased]: loop 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop]
def _root_.own_key_timelock.board.erased_loop
  (iter : core.ops.range.Range Std.Usize) (secret : Slice Std.U8)
  (seen : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, seen1) => board.erased_loop.body secret iter1 seen1)
    (iter, seen)

/-- [own_key_timelock::board::erased]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.erased (secret : Slice Std.U8) : Result Bool := do
  let i := Slice.len secret
  let seen ← board.erased_loop { start := 0#usize, «end» := i } secret 0#u8
  ct.open core.core.marker.CopyBool (seen = 0#u8)

/-- [own_key_timelock::board::names_a_seed_or_none]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.names_a_seed_or_none (source : Slice Std.U8) : Result Bool := do
  let b ← core.slice.Slice.is_empty source
  if b
  then ok true
  else let i := Slice.len source
       ok (i = 48#usize)

/-- [own_key_timelock::board::put_root]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.put_root
  (lasting : Array Std.U8 32#usize) (vote_key : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) (root : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 114#u8,
        111#u8, 111#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice lasting)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let x2 ← mldsa.keccak.Xof.absorb_string x1 vote_key
  let s2 ← lift (Array.to_slice fresh)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s2
  mldsa.keccak.Xof.digest32 x3

/-- [own_key_timelock::board::hashed_root]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.hashed_root
  (lasting : Array Std.U8 32#usize) (vote_key : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) (root : Array Std.U8 32#usize) :
  Result (Bool × (Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice lasting)
  let b ← board.erased s
  let sound : Bool ←
    if b
    then ok false
    else
      do
      let s1 ← lift (Array.to_slice fresh)
      let b1 ← board.erased s1
      ok (¬ b1)
  let root1 ←
    if sound
    then board.put_root lasting vote_key fresh root
    else ok (Array.repeat 32#usize 0#u8)
  let fresh1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) fresh
  ok (sound, fresh1, root1)

/-- [own_key_timelock::board::put_hedge]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.put_hedge
  («name» : Slice Std.U8) (lasting : Array Std.U8 32#usize)
  (fresh : Array Std.U8 64#usize) (out : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 104#u8,
        101#u8, 100#u8, 103#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.absorb_string x «name»
  let s1 ← lift (Array.to_slice lasting)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  let s2 ← lift (Array.to_slice fresh)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s2
  mldsa.keccak.Xof.digest64 x3

/-- [own_key_timelock::board::hedged]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.hedged
  («name» : Slice Std.U8) (lasting : Array Std.U8 32#usize)
  (fresh : Array Std.U8 64#usize) (out : Array Std.U8 64#usize) :
  Result (Bool × (Array Std.U8 64#usize) × (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice lasting)
  let b ← board.erased s
  let whole : Bool ←
    if b
    then ok false
    else
      do
      let s1 ← lift (Array.to_slice fresh)
      let b1 ← board.erased s1
      ok (¬ b1)
  let out1 ←
    if whole
    then board.put_hedge «name» lasting fresh out
    else ok (Array.repeat 64#usize 0#u8)
  let fresh1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) fresh
  ok (whole, fresh1, out1)

/-- [own_key_timelock::board::nothing]: loop body 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.board.nothing_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out (alloc.vec.Vec.new Std.U8)
    ok (cont (iter1, out1))

/-- [own_key_timelock::board::nothing]: loop 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop]
def _root_.own_key_timelock.board.nothing_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => board.nothing_loop.body iter1 out1)
    (iter, out)

/-- [own_key_timelock::board::nothing]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.nothing
  (n : Std.Usize) : Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) := do
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) n
  board.nothing_loop { start := 0#usize, «end» := n } out

/-- [own_key_timelock::board::item]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.item
  (N : Std.Usize) (items : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 N)
  := do
  let out := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← N * «at»
  let i1 ← N * «at»
  let i2 ← i1 + N
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) items { start := i, «end» := i2 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [own_key_timelock::board::{own_key_timelock::board::Plan}::signed]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Plan.signed
  (self : board.Plan) (j : Std.Usize) (salt : Option (Array Std.U8 32#usize))
  (items : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys j
  let s := alloc.vec.Vec.deref v
  let b ← mldsa.listed.filled self.set s
  if b
  then
    let s1 := alloc.vec.Vec.deref self.views
    let o ← table.Epoch.batch self.epoch j s1 salt items
    match o with
    | none => ok false
    | some message =>
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.keys j
      let s2 := alloc.vec.Vec.deref v1
      let s3 ← lift (Array.to_slice message)
      mldsa.verify.verify self.set s2 table.BATCH_CONTEXT s3 sig
  else ok false

/-- [own_key_timelock::board::{own_key_timelock::board::Plan}::digests_of]: loop body 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.board.Plan.digests_of_loop.body
  (e : table.Epoch) (v : alloc.vec.Vec Std.U64) (j : Std.Usize)
  (root : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        «at»
    let cx ← table.Epoch.context e i
    let r ← table.release root cx j
    let i1 ← lift (UScalar.cast .U64 j)
    let a ← hash.announce cx i1 r
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) r
    ok (cont (iter1, out1))

/-- [own_key_timelock::board::{own_key_timelock::board::Plan}::digests_of]: loop 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop]
def _root_.own_key_timelock.board.Plan.digests_of_loop
  (iter : core.ops.range.Range Std.Usize) (e : table.Epoch)
  (v : alloc.vec.Vec Std.U64) (j : Std.Usize) (root : Array Std.U8 32#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => board.Plan.digests_of_loop.body e v j root iter1
      out1)
    (iter, out)

/-- [own_key_timelock::board::{own_key_timelock::board::Plan}::digests_of]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Plan.digests_of
  (self : board.Plan) (j : Std.Usize) (root : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.views
  let i1 ← 32#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := alloc.vec.Vec.len self.views
  board.Plan.digests_of_loop { start := 0#usize, «end» := i2 } self.epoch
    self.views j root out

/-- [own_key_timelock::board::{own_key_timelock::board::Plan}::gives_digests]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Plan.gives_digests
  (self : board.Plan) (j : Std.Usize) (root : Array Std.U8 32#usize) :
  Result Bool
  := do
  let own ← board.Plan.digests_of self j root
  let s := alloc.vec.Vec.deref own
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.digests j
  let s1 := alloc.vec.Vec.deref v
  let fits ← table.same s s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) own
  ok fits

/-- [own_key_timelock::board::{own_key_timelock::board::Plan}::keys_of]: loop body 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.board.Plan.keys_of_loop.body
  (e : table.Epoch) (v : alloc.vec.Vec Std.U64) (j : Std.Usize)
  (salt : Array Std.U8 32#usize) (root : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        «at»
    let cx ← table.Epoch.context e i
    let r ← table.release root cx j
    let a ← table.key_of cx salt j r
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) r
    ok (cont (iter1, out1))

/-- [own_key_timelock::board::{own_key_timelock::board::Plan}::keys_of]: loop 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop]
def _root_.own_key_timelock.board.Plan.keys_of_loop
  (iter : core.ops.range.Range Std.Usize) (e : table.Epoch)
  (v : alloc.vec.Vec Std.U64) (j : Std.Usize) (salt : Array Std.U8 32#usize)
  (root : Array Std.U8 32#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => board.Plan.keys_of_loop.body e v j salt root iter1
      out1)
    (iter, out)

/-- [own_key_timelock::board::{own_key_timelock::board::Plan}::keys_of]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Plan.keys_of
  (self : board.Plan) (j : Std.Usize) (salt : Array Std.U8 32#usize)
  (root : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.views
  let i1 ← table.KEM_BYTES * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := alloc.vec.Vec.len self.views
  board.Plan.keys_of_loop { start := 0#usize, «end» := i2 } self.epoch
    self.views j salt root out

/-- [own_key_timelock::board::{own_key_timelock::board::Digests}::new]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Digests.new
  (chain : Array Std.U8 32#usize) (number : Std.U64) (rule : table.Rule)
  (set : mldsa.params.Set) (keys : Slice (alloc.vec.Vec Std.U8))
  (views : Slice Std.U64) (cutoffs : board.Cutoffs) (source : Slice Std.U8) :
  Result (Option board.Digests)
  := do
  let n := Slice.len keys
  if n < 4#usize
  then ok none
  else
    if n > 128#usize
    then ok none
    else
      let i := Slice.len views
      let i1 ← 1#usize <<< 16#i32
      if i > i1
      then ok none
      else
        if cutoffs.plan >= cutoffs.digests
        then ok none
        else
          if cutoffs.digests > cutoffs.salt
          then ok none
          else
            if cutoffs.salt >= cutoffs.keys
            then ok none
            else
              let b ← core.slice.Slice.is_empty source
              if b
              then
                let b1 ← board.names_a_seed_or_none source
                if b1
                then
                  let a ← board.committee set cutoffs source keys
                  let i2 := Slice.len views
                  let i3 ← 32#usize * i2
                  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
                  let s := alloc.vec.Vec.deref v
                  let o ←
                    table.Epoch.batch
                      { chain, number, committee := a, n, rule } 0#usize views
                      none s
                  let cf ←
                    core.option.Option.Insts.CoreOpsTry_traitTry.branch o
                  match cf with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let i4 ← Slice.index_usize views 0#usize
                    if i4 = 0#u64
                    then ok none
                    else
                      let b2 ← core.slice.Slice.is_empty source
                      let digests ← board.nothing n
                      let v1 ←
                        alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec
                          core.clone.CloneU8) keys
                      let v2 ←
                        alloc.slice.Slice.to_vec core.clone.CloneU64 views
                      let v3 ← board.unseen n
                      ok (some
                        {
                          plan :=
                            {
                              epoch :=
                                { chain, number, committee := a, n, rule },
                              set,
                              keys := v1,
                              views := v2,
                              cutoffs,
                              seeded := (¬ b2),
                              digests
                            },
                          seen := v3
                        })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                      board.Digests residual
                else ok none
              else
                if cutoffs.digests = cutoffs.salt
                then ok none
                else
                  let b1 ← board.names_a_seed_or_none source
                  if b1
                  then
                    let a ← board.committee set cutoffs source keys
                    let i2 := Slice.len views
                    let i3 ← 32#usize * i2
                    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
                    let s := alloc.vec.Vec.deref v
                    let o ←
                      table.Epoch.batch
                        { chain, number, committee := a, n, rule } 0#usize
                        views none s
                    let cf ←
                      core.option.Option.Insts.CoreOpsTry_traitTry.branch o
                    match cf with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i4 ← Slice.index_usize views 0#usize
                      if i4 = 0#u64
                      then ok none
                      else
                        let b2 ← core.slice.Slice.is_empty source
                        let digests ← board.nothing n
                        let v1 ←
                          alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec
                            core.clone.CloneU8) keys
                        let v2 ←
                          alloc.slice.Slice.to_vec core.clone.CloneU64 views
                        let v3 ← board.unseen n
                        ok (some
                          {
                            plan :=
                              {
                                epoch :=
                                  { chain, number, committee := a, n, rule },
                                set,
                                keys := v1,
                                views := v2,
                                cutoffs,
                                seeded := (¬ b2),
                                digests
                              },
                            seen := v3
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                        board.Digests residual
                  else ok none

/-- [own_key_timelock::board::{own_key_timelock::board::Digests}::batch]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Digests.batch
  (self : board.Digests) (j : Std.Usize) (root : Array Std.U8 32#usize) :
  Result (Option board.Batch)
  := do
  if j >= self.plan.epoch.n
  then ok none
  else
    let s ← lift (Array.to_slice root)
    let b ← board.erased s
    if b
    then ok none
    else
      let items ← board.Plan.digests_of self.plan j root
      let s1 := alloc.vec.Vec.deref items
      ct.open_slice core.marker.CopyU8 s1
      let s2 := alloc.vec.Vec.deref self.plan.views
      let s3 := alloc.vec.Vec.deref items
      let o ← table.Epoch.batch self.plan.epoch j s2 none s3
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (some { items, message := val })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          board.Batch residual

/-- [own_key_timelock::board::{own_key_timelock::board::Digests}::take]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Digests.take
  (self : board.Digests) (j : Std.Usize) («at» : board.Place)
  (items : Slice Std.U8) (sig : Slice Std.U8) :
  Result (Bool × board.Digests)
  := do
  if j >= self.plan.epoch.n
  then ok (false, self)
  else
    if «at».height <= self.plan.cutoffs.plan
    then ok (false, self)
    else
      if «at».height > self.plan.cutoffs.digests
      then ok (false, self)
      else
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            board.Place) self.seen j
        let b ← board.before «at» p
        let counts : Bool ←
          if b
          then board.Plan.signed self.plan j none items sig
          else ok false
        if counts
        then
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 items
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) self.plan.digests j
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              board.Place) self.seen j
          let v1 := index_mut_back v
          let v2 := index_mut_back1 «at»
          ok (true, { plan := { self.plan with digests := v1 }, seen := v2 })
        else ok (false, self)

/-- [own_key_timelock::board::{own_key_timelock::board::Digests}::close]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Digests.close
  (self : board.Digests) (seed : Slice Std.U8) : Result board.Keys := do
  let (b, salt) ←
    if self.plan.seeded
    then
      do
      let i := Slice.len seed
      let o ←
        if i >= 24#usize
        then
          do
          let b1 ← board.erased seed
          if b1
          then ok none
          else let a ← board.salt_of self.plan.epoch seed
               ok (some a)
        else ok none
      ok (true, o)
    else let a := Array.repeat 32#usize 0#u8
         ok (false, some a)
  let v ← board.nothing self.plan.epoch.n
  let v1 ← board.unseen self.plan.epoch.n
  ok { plan := { self.plan with seeded := b }, salt, keys := v, seen := v1 }

/-- [own_key_timelock::board::{impl core::clone::Clone for own_key_timelock::board::NoKeys}::clone]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.NoKeys.Insts.CoreCloneClone.clone
  (self : board.NoKeys) : Result board.NoKeys := do
  ok self

/-- Trait implementation: [own_key_timelock::board::{impl core::clone::Clone for own_key_timelock::board::NoKeys}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.NoKeys.Insts.CoreCloneClone : core.clone.Clone board.NoKeys := {
  clone := board.NoKeys.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [own_key_timelock::board::{impl core::marker::Copy for own_key_timelock::board::NoKeys}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.NoKeys.Insts.CoreMarkerCopy : core.marker.Copy board.NoKeys := {
  cloneInst := board.NoKeys.Insts.CoreCloneClone
}

/-- [own_key_timelock::board::{impl core::fmt::Debug for own_key_timelock::board::NoKeys}::fmt]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.NoKeys.Insts.CoreFmtDebug.fmt
  (self : board.NoKeys) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | board.NoKeys.NotDue => core.fmt.Formatter.write_str f (Rust.toStr "NotDue")
  | board.NoKeys.Root => core.fmt.Formatter.write_str f (Rust.toStr "Root")

/-- Trait implementation: [own_key_timelock::board::{impl core::fmt::Debug for own_key_timelock::board::NoKeys}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.NoKeys.Insts.CoreFmtDebug : core.fmt.Debug board.NoKeys := {
  fmt := board.NoKeys.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [own_key_timelock::board::{impl core::marker::StructuralPartialEq for own_key_timelock::board::NoKeys}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.NoKeys.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq board.NoKeys := {
}

/-- [own_key_timelock::board::{impl core::cmp::PartialEq<own_key_timelock::board::NoKeys> for own_key_timelock::board::NoKeys}::eq]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.NoKeys.Insts.CoreCmpPartialEqNoKeys.eq
  (self : board.NoKeys) (other : board.NoKeys) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [own_key_timelock::board::{impl core::cmp::PartialEq<own_key_timelock::board::NoKeys> for own_key_timelock::board::NoKeys}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.NoKeys.Insts.CoreCmpPartialEqNoKeys : core.cmp.PartialEq board.NoKeys
  board.NoKeys := {
  eq := board.NoKeys.Insts.CoreCmpPartialEqNoKeys.eq
}

/-- [own_key_timelock::board::{impl core::cmp::Eq for own_key_timelock::board::NoKeys}::assert_fields_are_eq]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.NoKeys.Insts.CoreCmpEq.assert_fields_are_eq
  (self : board.NoKeys) : Result Unit := do
  ok ()

/-- Trait implementation: [own_key_timelock::board::{impl core::cmp::Eq for own_key_timelock::board::NoKeys}]
    Source: 'own-key-timelock/src/board.rs' -/
@[reducible]
def _root_.own_key_timelock.board.NoKeys.Insts.CoreCmpEq : core.cmp.Eq board.NoKeys := {
  partialEqInst := board.NoKeys.Insts.CoreCmpPartialEqNoKeys
  assert_fields_are_eq := board.NoKeys.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [own_key_timelock::board::{own_key_timelock::board::Keys}::batch]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Keys.batch
  (self : board.Keys) (j : Std.Usize) (root : Array Std.U8 32#usize) :
  Result (core.result.Result board.Batch board.NoKeys)
  := do
  if j >= self.plan.epoch.n
  then ok (core.result.Result.Err board.NoKeys.NotDue)
  else
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.plan.digests j
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then ok (core.result.Result.Err board.NoKeys.NotDue)
    else
      let r ← core.option.Option.ok_or self.salt board.NoKeys.NotDue
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b1 ← board.Plan.gives_digests self.plan j root
        if b1
        then
          let items ← board.Plan.keys_of self.plan j val root
          let s := alloc.vec.Vec.deref self.plan.views
          let s1 := alloc.vec.Vec.deref items
          let o ← table.Epoch.batch self.plan.epoch j s (some val) s1
          match o with
          | none => ok (core.result.Result.Err board.NoKeys.NotDue)
          | some message => ok (core.result.Result.Ok { items, message })
        else ok (core.result.Result.Err board.NoKeys.Root)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          board.Batch (core.convert.FromSame board.NoKeys) residual

/-- [own_key_timelock::board::{own_key_timelock::board::Keys}::take]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Keys.take
  (self : board.Keys) (j : Std.Usize) («at» : board.Place)
  (items : Slice Std.U8) (sig : Slice Std.U8) :
  Result (Bool × board.Keys)
  := do
  if j >= self.plan.epoch.n
  then ok (false, self)
  else
    if «at».height <= self.plan.cutoffs.salt
    then ok (false, self)
    else
      if «at».height > self.plan.cutoffs.keys
      then ok (false, self)
      else
        let b := core.option.Option.is_some self.salt
        let counts : Bool ←
          if b
          then
            do
            let p ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                board.Place) self.seen j
            let b1 ← board.before «at» p
            if b1
            then board.Plan.signed self.plan j self.salt items sig
            else ok false
          else ok false
        if counts
        then
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 items
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) self.keys j
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              board.Place) self.seen j
          let v1 := index_mut_back v
          let v2 := index_mut_back1 «at»
          ok (true, { self with keys := v1, seen := v2 })
        else ok (false, self)

/-- [own_key_timelock::board::{own_key_timelock::board::Keys}::entry]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Keys.entry
  (self : board.Keys) (j : Std.Usize) («at» : Std.Usize) :
  Result (Option table.Entry)
  := do
  let digests ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.plan.digests j
  let keys ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys j
  let b ← alloc.vec.Vec.is_empty Global digests
  if b
  then ok none
  else
    let b1 ← alloc.vec.Vec.is_empty Global keys
    if b1
    then ok none
    else
      let s := alloc.vec.Vec.deref keys
      let a ← board.item 1568#usize s «at»
      let s1 := alloc.vec.Vec.deref digests
      let a1 ← board.item 32#usize s1 «at»
      ok (some { key := a, digest := a1 })

/-- [own_key_timelock::board::{own_key_timelock::board::Keys}::table]: loop body 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.board.Keys.table_loop.body
  (a : Array Std.U8 32#usize) (i : Std.U64) (a1 : Array Std.U8 64#usize)
  (i1 : Std.Usize) (r : table.Rule) (s : mldsa.params.Set)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U64)
  (c : board.Cutoffs) (b : Bool) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (o : Option (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v4 : alloc.vec.Vec board.Place)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (announced : alloc.vec.Vec (Option table.Entry)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option table.Entry))) (alloc.vec.Vec (Option table.Entry)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done announced)
  | some j =>
    let o2 ←
      board.Keys.entry
        {
          plan :=
            {
              epoch :=
                { chain := a, number := i, committee := a1, n := i1, rule := r
                },
              set := s,
              keys := v,
              views := v1,
              cutoffs := c,
              seeded := b,
              digests := v2
            },
          salt := o,
          keys := v3,
          seen := v4
        } j «at»
    let announced1 ← alloc.vec.Vec.push announced o2
    ok (cont (iter1, announced1))

/-- [own_key_timelock::board::{own_key_timelock::board::Keys}::table]: loop 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop]
def _root_.own_key_timelock.board.Keys.table_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (i : Std.U64) (a1 : Array Std.U8 64#usize) (i1 : Std.Usize) (r : table.Rule)
  (s : mldsa.params.Set) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec Std.U64) (c : board.Cutoffs) (b : Bool)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (o : Option (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v4 : alloc.vec.Vec board.Place)
  («at» : Std.Usize) (announced : alloc.vec.Vec (Option table.Entry)) :
  Result (alloc.vec.Vec (Option table.Entry))
  := do
  loop
    (fun (iter1, announced1) => board.Keys.table_loop.body a i a1 i1 r s v v1 c
      b v2 o v3 v4 «at» iter1 announced1)
    (iter, announced)

/-- [own_key_timelock::board::{own_key_timelock::board::Keys}::table]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Keys.table
  (self : board.Keys) («at» : Std.Usize) : Result (Option board.Planned) := do
  let announced :=
    alloc.vec.Vec.with_capacity (Option table.Entry) self.plan.epoch.n
  let announced1 ←
    board.Keys.table_loop { start := 0#usize, «end» := self.plan.epoch.n }
      self.plan.epoch.chain self.plan.epoch.number self.plan.epoch.committee
      self.plan.epoch.n self.plan.epoch.rule self.plan.set self.plan.keys
      self.plan.views self.plan.cutoffs self.plan.seeded self.plan.digests
      self.salt self.keys self.seen «at» announced
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.plan.views «at»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch self.salt
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref announced1
    let o ← table.Table.for_rule self.plan.epoch i val s
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (some { table := val1, rule := self.plan.epoch.rule })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        board.Planned residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      board.Planned residual

/-- [own_key_timelock::board::{own_key_timelock::board::Keys}::close]: loop body 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.board.Keys.close_loop.body
  (e : table.Epoch) (s : mldsa.params.Set)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U64)
  (c : board.Cutoffs) (b : Bool) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (o : Option (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v4 : alloc.vec.Vec board.Place)
  (iter : core.ops.range.Range Std.Usize)
  (tables : alloc.vec.Vec (Option board.Planned)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option board.Planned))) (alloc.vec.Vec (Option board.Planned)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done tables)
  | some «at» =>
    let o2 ←
      board.Keys.table
        {
          plan :=
            {
              epoch := e,
              set := s,
              keys := v,
              views := v1,
              cutoffs := c,
              seeded := b,
              digests := v2
            },
          salt := o,
          keys := v3,
          seen := v4
        } «at»
    let tables1 ← alloc.vec.Vec.push tables o2
    ok (cont (iter1, tables1))

/-- [own_key_timelock::board::{own_key_timelock::board::Keys}::close]: loop 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop]
def _root_.own_key_timelock.board.Keys.close_loop
  (iter : core.ops.range.Range Std.Usize) (e : table.Epoch)
  (s : mldsa.params.Set) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec Std.U64) (c : board.Cutoffs) (b : Bool)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (o : Option (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v4 : alloc.vec.Vec board.Place)
  (tables : alloc.vec.Vec (Option board.Planned)) :
  Result (alloc.vec.Vec (Option board.Planned))
  := do
  loop
    (fun (iter1, tables1) => board.Keys.close_loop.body e s v v1 c b v2 o v3 v4
      iter1 tables1)
    (iter, tables)

/-- [own_key_timelock::board::{own_key_timelock::board::Keys}::close]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Keys.close (self : board.Keys) : Result board.Board := do
  let i := alloc.vec.Vec.len self.plan.views
  let tables := alloc.vec.Vec.with_capacity (Option board.Planned) i
  let i1 := alloc.vec.Vec.len self.plan.views
  let tables1 ←
    board.Keys.close_loop { start := 0#usize, «end» := i1 } self.plan.epoch
      self.plan.set self.plan.keys self.plan.views self.plan.cutoffs
      self.plan.seeded self.plan.digests self.salt self.keys self.seen tables
  ok
    {
      number := self.plan.epoch.number,
      rule := self.plan.epoch.rule,
      n := self.plan.epoch.n,
      views := self.plan.views,
      tables := tables1
    }

/-- [own_key_timelock::board::{own_key_timelock::board::Board}::planned]: loop body 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.board.Board.planned_loop.body
  (self : board.Board) (view : Std.U64) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    (Option board.Planned)) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.views
  if «at» < i
  then
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.views «at»
    if i1 != view
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done (self.views, self.tables, «at»))
  else ok (done (self.views, self.tables, «at»))

/-- [own_key_timelock::board::{own_key_timelock::board::Board}::planned]: loop 0:
    Source: 'own-key-timelock/src/board.rs' -/
@[rust_loop]
def _root_.own_key_timelock.board.Board.planned_loop
  (self : board.Board) (view : Std.U64) («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec (Option board.Planned)) ×
    Std.Usize)
  := do
  loop
    (fun at1 => board.Board.planned_loop.body self view at1)
    «at»

/-- [own_key_timelock::board::{own_key_timelock::board::Board}::planned]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Board.planned
  (self : board.Board) (view : Std.U64) : Result (Option board.Planned) := do
  let (v, v1, «at») ← board.Board.planned_loop self view 0#usize
  let i := alloc.vec.Vec.len v
  if «at» = i
  then ok none
  else
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        board.Planned)) v1 «at»
    match o with
    | none => ok none
    | some _ => ok o

/-- [own_key_timelock::board::{own_key_timelock::board::Board}::table]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Board.table
  (self : board.Board) (epoch : Std.U64) (view : Std.U64) :
  Result (Option board.Planned)
  := do
  if epoch = self.number
  then board.Board.planned self view
  else ok none

/-- [own_key_timelock::board::open_from]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.open_from
  (table1 : table.Table) (label : Slice Std.U8)
  (given : Slice (Option (Array Std.U8 32#usize))) (bytes : Slice Std.U8)
  (reading : Reading) :
  Result Verdict
  := do
  «open» table1 label given bytes reading

/-- [own_key_timelock::board::{own_key_timelock::board::Planned}::open]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Planned.open
  (self : board.Planned) (label : Slice Std.U8)
  (given : Slice (Option (Array Std.U8 32#usize))) (bytes : Slice Std.U8)
  (reading : Reading) :
  Result Verdict
  := do
  board.open_from self.table label given bytes reading

/-- [own_key_timelock::board::{own_key_timelock::board::Board}::open]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Board.open
  (self : board.Board) (epoch : Std.U64) (view : Std.U64)
  (label : Slice Std.U8) (given : Slice (Option (Array Std.U8 32#usize)))
  (bytes : Slice Std.U8) (reading : Reading) :
  Result (Option Verdict)
  := do
  let o ← board.Board.table self epoch view
  match o with
  | none => if self.number = epoch
            then ok (some Verdict.Refuse)
            else ok none
  | some planned =>
    let v ← board.Planned.open planned label given bytes reading
    ok (some v)

/-- [own_key_timelock::board::{own_key_timelock::board::Board}::carried]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Board.carried
  (self : board.Board) (vote : table.Vote) (view : Std.U64) :
  Result (Option Std.U64)
  := do
  table.carried self.rule vote view

/-- [own_key_timelock::board::{own_key_timelock::board::Board}::ridden]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Board.ridden
  (self : board.Board) (vote : table.Vote) (view : Std.U64) :
  Result (Option board.Planned)
  := do
  let o ← table.carried self.rule vote view
  match o with
  | none => ok none
  | some u => board.Board.planned self u

/-- [own_key_timelock::board::{own_key_timelock::board::Planned}::shown]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Planned.shown
  (self : board.Planned) (j : Std.Usize) (root : Array Std.U8 32#usize) :
  Result (Option (Array Std.U8 32#usize))
  := do
  let r ← table.release root self.table.cx j
  let field1 ← table.Table.field self.table j r
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) r
  ok field1

/-- [own_key_timelock::board::{own_key_timelock::board::Board}::field]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Board.field
  (self : board.Board) (j : Std.Usize) (root : Array Std.U8 32#usize)
  (vote : table.Vote) (epoch : Std.U64) (view : Std.U64) :
  Result (Option (Array Std.U8 32#usize))
  := do
  if epoch != self.number
  then ok none
  else
    let o ← board.Board.ridden self vote view
    match o with
    | none =>
      if j < self.n
      then let a := Array.repeat 32#usize 0#u8
           ok (some a)
      else ok none
    | some planned => board.Planned.shown planned j root

/-- [own_key_timelock::board::{own_key_timelock::board::Board}::check]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Board.check
  (self : board.Board) (j : Std.Usize) (vote : table.Vote) (epoch : Std.U64)
  (view : Std.U64) (field1 : Array Std.U8 32#usize) :
  Result Bool
  := do
  if self.number != epoch
  then ok false
  else
    let o ← board.Board.ridden self vote view
    match o with
    | none =>
      if j < self.n
      then
        let a := Array.repeat 32#usize 0#u8
        let s ← lift (Array.to_slice field1)
        let s1 ← lift (Array.to_slice a)
        table.same s s1
      else ok false
    | some planned => table.Table.check_field planned.table j field1

/-- [own_key_timelock::board::{own_key_timelock::board::Planned}::meets]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Planned.meets
  (self : board.Planned) (j : Std.Usize) (field1 : Array Std.U8 32#usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.table.entry
  if j >= i
  then ok false
  else
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        table.Entry)) self.table.entry j
    match o with
    | none => ok false
    | some e =>
      let a ← table.digest_of self.table.cx j field1
      let s ← lift (Array.to_slice a)
      let s1 ← lift (Array.to_slice e.digest)
      table.same s s1

/-- [own_key_timelock::board::{own_key_timelock::board::Board}::meets]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Board.meets
  (self : board.Board) (j : Std.Usize) (vote : table.Vote) (epoch : Std.U64)
  (view : Std.U64) (field1 : Array Std.U8 32#usize) :
  Result Bool
  := do
  let o ← board.Board.ridden self vote view
  match o with
  | none => ok false
  | some planned =>
    if epoch = self.number
    then board.Planned.meets planned j field1
    else ok false

/-- [own_key_timelock::board::seal_to]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.seal_to
  (table1 : table.Table) (label : Slice Std.U8)
  (message : Array Std.U8 32#usize) (fresh : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  «seal» table1 label message fresh

/-- [own_key_timelock::board::{own_key_timelock::board::Planned}::digest]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Planned.digest
  (self : board.Planned) : Result (Array Std.U8 64#usize) := do
  table.Table.digest self.table

/-- [own_key_timelock::board::{own_key_timelock::board::Planned}::slots]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Planned.slots (self : board.Planned) : Result Std.Usize := do
  table.Table.impl.slots self.table

/-- [own_key_timelock::board::{own_key_timelock::board::Planned}::threshold]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Planned.threshold (self : board.Planned) : Result Std.Usize := do
  table.Table.threshold self.table

/-- [own_key_timelock::board::{own_key_timelock::board::Planned}::seal]:
    Source: 'own-key-timelock/src/board.rs' -/
def _root_.own_key_timelock.board.Planned.seal
  (self : board.Planned) (label : Slice Std.U8)
  (message : Array Std.U8 32#usize) (fresh : Array Std.U8 64#usize)
  (least : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ← table.Rule.Insts.CoreCmpPartialEqRule.eq self.rule table.Rule.InView
  if b
  then
    let i ← board.Planned.threshold self
    if i < least
    then ok none
    else
      let s ← lift (Array.to_slice fresh)
      let b1 ← board.erased s
      if b1
      then ok none
      else let v ← board.seal_to self.table label message fresh
           ok (some v)
  else
    let s ← lift (Array.to_slice fresh)
    let b1 ← board.erased s
    if b1
    then ok none
    else let v ← board.seal_to self.table label message fresh
         ok (some v)

end own_key_timelock
