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

/-- [chain_core::header::{chain_core::header::Header}::is_turn]:
    Source: 'core/src/header.rs' -/
def _root_.chain_core.header.Header.is_turn (self : header.Header) : Result Bool := do
  let s ← lift (Array.to_slice self.next)
  let s1 ← lift (Array.to_slice NONE)
  let b ← bytes.same s s1
  ok (¬ b)

/-- [chain_core::header::{chain_core::header::Header}::encode]:
    Source: 'core/src/header.rs' -/
def _root_.chain_core.header.Header.encode
  (self : header.Header) : Result (alloc.vec.Vec Std.U8) := do
  let out ← bytes.put_u64 (alloc.vec.Vec.new Std.U8) self.height
  let s ← lift (Array.to_slice self.parent)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice self.domain)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 ← lift (Array.to_slice self.next)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 ← lift (Array.to_slice self.body)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3

/-- [chain_core::header::{chain_core::header::Header}::digest]:
    Source: 'core/src/header.rs' -/
def _root_.chain_core.header.Header.digest
  (self : header.Header) : Result (Array Std.U8 48#usize) := do
  let v ← header.Header.encode self
  let s := alloc.vec.Vec.deref v
  hash.header s

/-- [chain_core::header::epoch]:
    Source: 'core/src/header.rs' -/
def _root_.chain_core.header.epoch (length : Std.U64) (height : Std.U64) : Result Std.U64 := do
  height / length

/-- [chain_core::header::HEADER]
    Source: 'core/src/header.rs' -/
@[global_simps, irreducible]
def _root_.chain_core.header.HEADER : Result Std.Usize := do let i ← 4#usize * DIGEST
                                                             8#usize + i

/-- [chain_core::header::{impl core::clone::Clone for chain_core::header::Header}::clone]:
    Source: 'core/src/header.rs' -/
def _root_.chain_core.header.Header.Insts.CoreCloneClone.clone
  (self : header.Header) : Result header.Header := do
  let i ← lift (core.clone.impls.CloneU64.clone self.height)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.parent
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.domain
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.next
  let a3 ← core.array.CloneArray.clone core.clone.CloneU8 self.body
  ok { height := i, parent := a, domain := a1, next := a2, body := a3 }

/-- Trait implementation: [chain_core::header::{impl core::clone::Clone for chain_core::header::Header}]
    Source: 'core/src/header.rs' -/
@[reducible]
def _root_.chain_core.header.Header.Insts.CoreCloneClone : core.clone.Clone header.Header := {
  clone := header.Header.Insts.CoreCloneClone.clone
}

/-- [chain_core::header::{chain_core::header::Header}::decode]:
    Source: 'core/src/header.rs' -/
def _root_.chain_core.header.Header.decode
  (input : Slice Std.U8) : Result (Option header.Header) := do
  let i := Slice.len input
  let i1 ← header.HEADER
  if i != i1
  then ok none
  else
    let i2 ← bytes.get_u64 input 0#usize
    let a ← bytes.get_digest input 8#usize
    let i3 ← 8#usize + DIGEST
    let a1 ← bytes.get_digest input i3
    let i4 ← 2#usize * DIGEST
    let i5 ← 8#usize + i4
    let a2 ← bytes.get_digest input i5
    let i6 ← 3#usize * DIGEST
    let i7 ← 8#usize + i6
    let a3 ← bytes.get_digest input i7
    ok (some
      { height := i2, parent := a, domain := a1, next := a2, body := a3 })

/-- [chain_core::header::is_last]:
    Source: 'core/src/header.rs' -/
def _root_.chain_core.header.is_last (length : Std.U64) (height : Std.U64) : Result Bool := do
  let i ← height % length
  let i1 ← length - 1#u64
  ok (i = i1)

/-- [chain_core::header::domain_after]:
    Source: 'core/src/header.rs' -/
def _root_.chain_core.header.domain_after
  (parent : header.Header) : Result (Array Std.U8 48#usize) := do
  let b ← header.Header.is_turn parent
  if b
  then header.Header.digest parent
  else ok parent.domain

/-- [chain_core::header::follows]:
    Source: 'core/src/header.rs' -/
def _root_.chain_core.header.follows
  (length : Std.U64) (parent : header.Header) (child : header.Header) :
  Result Bool
  := do
  if length >= 2#u64
  then
    if parent.height < core.num.U64.MAX
    then
      let i ← parent.height + 1#u64
      if child.height = i
      then
        let s ← lift (Array.to_slice child.parent)
        let a ← header.Header.digest parent
        let s1 ← lift (Array.to_slice a)
        let b ← bytes.same s s1
        if b
        then
          let s2 ← lift (Array.to_slice child.domain)
          let a1 ← header.domain_after parent
          let s3 ← lift (Array.to_slice a1)
          let b1 ← bytes.same s2 s3
          if b1
          then
            let b2 ← header.Header.is_turn child
            if b2
            then header.is_last length child.height
            else ok true
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

end chain_core
