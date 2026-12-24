-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Chain.Types
import Rust.Chain.Ext
import Rust.Chain.Funs.Bytes
import Rust.Chain.Funs.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_core

variable [X : Ext]

/-- [chain_core::committee::{impl core::clone::Clone for chain_core::committee::Member}::clone]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.Member.Insts.CoreCloneClone.clone
  (self : committee.Member) : Result committee.Member := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.id
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.key
  ok { id := a, key := a1 }

/-- Trait implementation: [chain_core::committee::{impl core::clone::Clone for chain_core::committee::Member}]
    Source: 'core/src/committee.rs' -/
@[reducible]
def _root_.chain_core.committee.Member.Insts.CoreCloneClone : core.clone.Clone committee.Member
  := {
  clone := committee.Member.Insts.CoreCloneClone.clone
}

/-- [chain_core::committee::{impl core::clone::Clone for chain_core::committee::Committee}::clone]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.Committee.Insts.CoreCloneClone.clone
  (self : committee.Committee) : Result committee.Committee := do
  let v ←
    alloc.vec.CloneVec.clone committee.Member.Insts.CoreCloneClone self.members
  ok { members := v }

/-- [chain_core::committee::{chain_core::committee::Committee}::encode]: loop body 0:
    Source: 'core/src/committee.rs' -/
@[rust_loop_body]
def _root_.chain_core.committee.Committee.encode_loop.body
  (v : alloc.vec.Vec committee.Member) (out : alloc.vec.Vec Std.U8)
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize) (alloc.vec.Vec
    Std.U8))
  := do
  let i1 := alloc.vec.Vec.len v
  if i < i1
  then
    let m ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        committee.Member) v i
    let s ← lift (Array.to_slice m.id)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let m1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        committee.Member) v i
    let s1 ← lift (Array.to_slice m1.key)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let i2 ← i + 1#usize
    ok (cont (out2, i2))
  else ok (done out)

/-- [chain_core::committee::{chain_core::committee::Committee}::encode]: loop 0:
    Source: 'core/src/committee.rs' -/
@[rust_loop]
def _root_.chain_core.committee.Committee.encode_loop
  (v : alloc.vec.Vec committee.Member) (out : alloc.vec.Vec Std.U8)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (out1, i1) => committee.Committee.encode_loop.body v out1 i1)
    (out, i)

/-- [chain_core::committee::{chain_core::committee::Committee}::encode]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.Committee.encode
  (self : committee.Committee) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.members
  let out ← bytes.put_u16 (alloc.vec.Vec.new Std.U8) i
  committee.Committee.encode_loop self.members out 0#usize

/-- [chain_core::committee::{chain_core::committee::Committee}::digest]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.Committee.digest
  (self : committee.Committee) : Result (Array Std.U8 48#usize) := do
  let v ← committee.Committee.encode self
  let s := alloc.vec.Vec.deref v
  hash.committee s

/-- [chain_core::committee::repeats]: loop body 0:
    Source: 'core/src/committee.rs' -/
@[rust_loop_body]
def _root_.chain_core.committee.repeats_loop.body
  (members : Slice committee.Member) («at» : Std.Usize) (found : Bool)
  (i : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  if found
  then ok (done true)
  else
    if i < «at»
    then
      let m ← Slice.index_usize members i
      let s ← lift (Array.to_slice m.id)
      let m1 ← Slice.index_usize members «at»
      let s1 ← lift (Array.to_slice m1.id)
      let found1 ← bytes.same s s1
      let i1 ← i + 1#usize
      ok (cont (found1, i1))
    else ok (done false)

/-- [chain_core::committee::repeats]: loop 0:
    Source: 'core/src/committee.rs' -/
@[rust_loop]
def _root_.chain_core.committee.repeats_loop
  (members : Slice committee.Member) («at» : Std.Usize) (found : Bool)
  (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (found1, i1) => committee.repeats_loop.body members «at» found1 i1)
    (found, i)

/-- [chain_core::committee::repeats]:
    Source: 'core/src/committee.rs' -/
@[reducible]
def _root_.chain_core.committee.repeats
  (members : Slice committee.Member) («at» : Std.Usize) : Result Bool := do
  committee.repeats_loop members «at» false 0#usize

/-- [chain_core::committee::MAX_MEMBERS]
    Source: 'core/src/committee.rs' -/
@[global_simps, irreducible]
def _root_.chain_core.committee.MAX_MEMBERS : Std.Usize := 1024#usize

/-- [chain_core::committee::well_formed]: loop body 0:
    Source: 'core/src/committee.rs' -/
@[rust_loop_body]
def _root_.chain_core.committee.well_formed_loop.body
  (members : Slice committee.Member) (fine : Bool) («at» : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  if fine
  then
    let i := Slice.len members
    if «at» < i
    then
      let b ← committee.repeats members «at»
      let at1 ← «at» + 1#usize
      ok (cont (¬ b, at1))
    else ok (done true)
  else ok (done false)

/-- [chain_core::committee::well_formed]: loop 0:
    Source: 'core/src/committee.rs' -/
@[rust_loop]
def _root_.chain_core.committee.well_formed_loop
  (members : Slice committee.Member) (fine : Bool) («at» : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (fine1, at1) => committee.well_formed_loop.body members fine1 at1)
    (fine, «at»)

/-- [chain_core::committee::well_formed]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.well_formed
  (members : Slice committee.Member) : Result Bool := do
  let b ← core.slice.Slice.is_empty members
  let fine : Bool ←
    if b
    then ok false
    else let i := Slice.len members
         ok (i <= committee.MAX_MEMBERS)
  committee.well_formed_loop members fine 0#usize

/-- [chain_core::committee::{chain_core::committee::Committee}::new]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.Committee.new
  (members : alloc.vec.Vec committee.Member) :
  Result (Option committee.Committee)
  := do
  let s := alloc.vec.Vec.deref members
  let b ← committee.well_formed s
  if b
  then ok (some { members })
  else ok none

/-- [chain_core::committee::MEMBER]
    Source: 'core/src/committee.rs' -/
@[global_simps, irreducible]
def _root_.chain_core.committee.MEMBER : Result Std.Usize := DIGEST + KEY

/-- [chain_core::committee::get_member]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.get_member
  (input : Slice Std.U8) («at» : Std.Usize) : Result committee.Member := do
  let key := Array.repeat 1952#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut key)
  let i ← «at» + DIGEST
  let i1 ← committee.MEMBER
  let i2 ← «at» + i1
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) input { start := i, «end» := i2 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let a ← bytes.get_digest input «at»
  let key1 := to_slice_mut_back s2
  ok { id := a, key := key1 }

/-- [chain_core::committee::{chain_core::committee::Committee}::decode]: loop body 0:
    Source: 'core/src/committee.rs' -/
@[rust_loop_body]
def _root_.chain_core.committee.Committee.decode_loop.body
  (input : Slice Std.U8) (n : Std.Usize)
  (members : alloc.vec.Vec committee.Member) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec committee.Member) × Std.Usize)
    (alloc.vec.Vec committee.Member))
  := do
  if i < n
  then
    let i1 ← committee.MEMBER
    let i2 ← i * i1
    let i3 ← 2#usize + i2
    let m ← committee.get_member input i3
    let members1 ← alloc.vec.Vec.push members m
    let i4 ← i + 1#usize
    ok (cont (members1, i4))
  else ok (done members)

/-- [chain_core::committee::{chain_core::committee::Committee}::decode]: loop 0:
    Source: 'core/src/committee.rs' -/
@[rust_loop]
def _root_.chain_core.committee.Committee.decode_loop
  (input : Slice Std.U8) (n : Std.Usize)
  (members : alloc.vec.Vec committee.Member) (i : Std.Usize) :
  Result (alloc.vec.Vec committee.Member)
  := do
  loop
    (fun (members1, i1) => committee.Committee.decode_loop.body input n
      members1 i1)
    (members, i)

/-- [chain_core::committee::{chain_core::committee::Committee}::decode]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.Committee.decode
  (input : Slice Std.U8) : Result (Option committee.Committee) := do
  let i := Slice.len input
  if i < 2#usize
  then ok none
  else
    let i1 := Slice.len input
    let i2 ← bytes.get_u16 input
    let i3 ← committee.MEMBER
    let i4 ← i2 * i3
    let i5 ← 2#usize + i4
    if i1 != i5
    then ok none
    else
      let n ← bytes.get_u16 input
      let members ←
        committee.Committee.decode_loop input n (alloc.vec.Vec.new
          committee.Member) 0#usize
      committee.Committee.new members

/-- [chain_core::committee::{chain_core::committee::Committee}::members]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.Committee.impl.members
  (self : committee.Committee) : Result (Slice committee.Member) := do
  ok (alloc.vec.Vec.deref self.members)

/-- [chain_core::committee::{chain_core::committee::Committee}::size]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.Committee.size
  (self : committee.Committee) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.members)

/-- [chain_core::committee::faults]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.faults (n : Std.Usize) : Result Std.Usize := do
  let i ← n - 1#usize
  i / 3#usize

/-- [chain_core::committee::quorum]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_core.committee.quorum (n : Std.Usize) : Result Std.Usize := do
  let i ← committee.faults n
  n - i

/-- Trait implementation: [chain_core::committee::{impl core::clone::Clone for chain_core::committee::Committee}]
    Source: 'core/src/committee.rs' -/
@[reducible]
def _root_.chain_core.committee.Committee.Insts.CoreCloneClone : core.clone.Clone
  committee.Committee := {
  clone := committee.Committee.Insts.CoreCloneClone.clone
}

end chain_core
