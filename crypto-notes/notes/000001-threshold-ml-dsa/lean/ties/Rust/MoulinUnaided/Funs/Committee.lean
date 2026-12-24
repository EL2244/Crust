-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinCore.Models.Hash
import Rust.MoulinUnaided.Funs.Binding
import Rust.MoulinUnaided.Funs.Ext
import Rust.MoulinUnaided.Funs.Labels
import Rust.MoulinUnaided.Funs.Secret
import Rust.MoulinUnaided.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::size]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.size
  (self : committee.Committee) : Result Std.Usize := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self
      1#usize
  ok (UScalar.cast .Usize i)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::threshold]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.threshold
  (self : committee.Committee) : Result Std.Usize := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self
      0#usize
  ok (UScalar.cast .Usize i)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::is_quorum]: loop body 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.committee.Committee.is_quorum_loop.body
  (self : committee.Committee) (signers : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) (last : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.U8) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some i =>
    let i1 ← Slice.index_usize signers i
    let b : Bool ←
      if last < i1
      then
        do
        let i2 ← Slice.index_usize signers i
        let i3 ← lift (UScalar.cast .Usize i2)
        let i4 ← committee.Committee.size self
        ok (i3 <= i4)
      else ok false
    let last1 ← Slice.index_usize signers i
    ok (cont (iter1, holds && b, last1))

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::is_quorum]: loop 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_unaided.committee.Committee.is_quorum_loop
  (iter : core.ops.range.Range Std.Usize) (self : committee.Committee)
  (signers : Slice Std.U8) (holds : Bool) (last : Std.U8) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1, last1) => committee.Committee.is_quorum_loop.body self
      signers iter1 holds1 last1)
    (iter, holds, last)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::is_quorum]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.is_quorum
  (self : committee.Committee) (signers : Slice Std.U8) : Result Bool := do
  let i := Slice.len signers
  let i1 ← committee.Committee.threshold self
  let i2 := Slice.len signers
  committee.Committee.is_quorum_loop { start := 0#usize, «end» := i2 } self
    signers (i >= i1) 0#u8

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::set]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.set (self : committee.Committee) : Result Std.U8 := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self
    2#usize

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::params]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.params
  (self : committee.Committee) (signers : Std.Usize) :
  Result (core.result.Result moulin_core.params.Params moulin_mpc.error.Abort)
  := do
  let i ← committee.Committee.set self
  let o ← binding.params i signers
  match o with
  | none => ok (core.result.Result.Err moulin_mpc.error.Abort.Task)
  | some params => ok (core.result.Result.Ok params)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::hash]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.hash
  (self : committee.Committee) : Result (Array Std.U8 64#usize) := do
  let s := alloc.vec.Vec.deref self
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  moulin_core.hash.hash labels.COMMITTEE s1

/-- [moulin_unaided::committee::HEAD]
    Source: 'moulin/unaided/src/committee.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.committee.HEAD : Std.Usize := 3#usize

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::order]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.order
  (self : committee.Committee) : Result Std.U64 := do
  let i ← committee.Committee.size self
  let i1 ← ext.KEM_KEY * i
  let i2 ← committee.HEAD + i1
  let «at» ← i2 + 32#usize
  let bytes := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let i3 ← «at» + 8#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self { start := «at», «end» := i3 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let bytes1 := to_slice_mut_back s2
  ok (core.num.U64.from_le_bytes bytes1)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::key]:
    Source: 'moulin/unaided/src/lib.rs' -/
def _root_.moulin_unaided.committee.Committee.key
  (self : committee.Committee) (index : Std.U8) : Result (Slice Std.U8) := do
  let i ← lift (UScalar.cast .Usize index)
  let i1 ← i - 1#usize
  let i2 ← ext.KEM_KEY * i1
  let start ← committee.HEAD + i2
  let i3 ← start + ext.KEM_KEY
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) self
    { start, «end» := i3 }

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::first_place]: loop body 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.committee.Committee.first_place_loop.body
  (self : committee.Committee) (key : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let i1 ← committee.Committee.size self
    if found = i1
    then
      let i2 ← lift (UScalar.cast .U8 i)
      let i3 ← i2 + 1#u8
      let s ← committee.Committee.key self i3
      let b ← moulin_mpc.channel.same s key
      if b
      then ok (cont (iter1, i))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::first_place]: loop 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_unaided.committee.Committee.first_place_loop
  (iter : core.ops.range.Range Std.Usize) (self : committee.Committee)
  (key : Slice Std.U8) (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => committee.Committee.first_place_loop.body self key
      iter1 found1)
    (iter, found)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::first_place]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.first_place
  (self : committee.Committee) (key : Slice Std.U8) : Result Std.Usize := do
  let found ← committee.Committee.size self
  let i ← committee.Committee.size self
  committee.Committee.first_place_loop { start := 0#usize, «end» := i } self
    key found

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::place_of]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.place_of
  (self : committee.Committee) (identity : committee.Identity) :
  Result (core.result.Result Std.Usize moulin_mpc.error.Abort)
  := do
  let s := alloc.vec.Vec.deref identity.public
  let place ← committee.Committee.first_place self s
  let i ← committee.Committee.size self
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task (place < i)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok place)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::shares_no_key]: loop body 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.committee.Committee.shares_no_key_loop.body
  (self : committee.Committee) (other : committee.Committee)
  (iter : core.ops.range.Range Std.Usize) (apart : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some i =>
    let i1 ← lift (UScalar.cast .U8 i)
    let i2 ← i1 + 1#u8
    let s ← committee.Committee.key self i2
    let i3 ← committee.Committee.first_place other s
    let i4 ← committee.Committee.size other
    ok (cont (iter1, apart && (i3 = i4)))

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::shares_no_key]: loop 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_unaided.committee.Committee.shares_no_key_loop
  (iter : core.ops.range.Range Std.Usize) (self : committee.Committee)
  (other : committee.Committee) (apart : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, apart1) => committee.Committee.shares_no_key_loop.body self
      other iter1 apart1)
    (iter, apart)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::shares_no_key]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.shares_no_key
  (self : committee.Committee) (other : committee.Committee) :
  Result Bool
  := do
  let i ← committee.Committee.size self
  committee.Committee.shares_no_key_loop { start := 0#usize, «end» := i } self
    other true

/-- [moulin_unaided::binding::may_follow]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.may_follow
  (old : committee.Committee) (new : committee.Committee) : Result Bool := do
  let i ← committee.Committee.order new
  let i1 ← committee.Committee.order old
  if i > i1
  then committee.Committee.shares_no_key old new
  else ok false

/-- [moulin_unaided::committee::{moulin_unaided::committee::Identity}::of]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Identity.of
  (seed : Array Std.U8 64#usize) : Result committee.Identity := do
  let (kem, coins) ← binding.identity_keys seed
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) kem
  let s := alloc.vec.Vec.deref v
  let v1 ← ext.kem_public s
  ok { kem, coins, «public» := v1 }

/-- [moulin_unaided::committee::{moulin_unaided::committee::Identity}::new]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Identity.new
  (seed : Array Std.U8 64#usize) : Result committee.Identity := do
  let identity ← committee.Identity.of seed
  let _ ← secret.erase seed
  ok identity

/-- [moulin_unaided::committee::{moulin_unaided::committee::Identity}::public_key]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Identity.public_key
  (self : committee.Identity) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.public)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Identity}::coin_secret]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Identity.coin_secret
  (self : committee.Identity) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  ok self.coins

/-- [moulin_unaided::committee::TRAILER]
    Source: 'moulin/unaided/src/committee.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.committee.TRAILER : Std.Usize := 40#usize

/-- [moulin_unaided::committee::{impl core::clone::Clone for moulin_unaided::committee::Committee}::clone]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.Insts.CoreCloneClone.clone
  (self : committee.Committee) : Result committee.Committee := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self
  ok v

/-- Trait implementation: [moulin_unaided::committee::{impl core::clone::Clone for moulin_unaided::committee::Committee}]
    Source: 'moulin/unaided/src/committee.rs' -/
@[reducible]
def _root_.moulin_unaided.committee.Committee.Insts.CoreCloneClone : core.clone.Clone
  committee.Committee := {
  clone := committee.Committee.Insts.CoreCloneClone.clone
}

/-- [moulin_unaided::committee::WIDE_BLOCKS]
    Source: 'moulin/unaided/src/committee.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.committee.WIDE_BLOCKS : Std.U8 := 6#u8

/-- [moulin_unaided::committee::BLOCKS]
    Source: 'moulin/unaided/src/committee.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.committee.BLOCKS : Std.U8 := 5#u8

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::key_params]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.key_params
  (self : committee.Committee) (signers : Std.Usize) :
  Result (core.result.Result moulin_core.params.Params moulin_mpc.error.Abort)
  := do
  let i ← committee.Committee.set self
  let blocks : Bool ←
    if i = committee.WIDE_BLOCKS
    then ok true
    else
      do
      let i1 ← committee.Committee.set self
      if i1 = committee.BLOCKS
      then ok (signers <= 40#usize)
      else ok false
  let i1 ← if blocks
           then ok 0#u8
           else committee.Committee.set self
  let o ← binding.params i1 signers
  match o with
  | none => ok (core.result.Result.Err moulin_mpc.error.Abort.Task)
  | some params => ok (core.result.Result.Ok params)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::read]: loop body 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.committee.Committee.read_loop.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (distinct : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done distinct)
  | some i =>
    let i1 ← lift (UScalar.cast .U8 i)
    let i2 ← i1 + 1#u8
    let s ← committee.Committee.key v i2
    let i3 ← committee.Committee.first_place v s
    ok (cont (iter1, distinct && (i3 = i)))

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::read]: loop 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_unaided.committee.Committee.read_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (distinct : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, distinct1) => committee.Committee.read_loop.body v iter1
      distinct1)
    (iter, distinct)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::read]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.read
  (bytes : Slice Std.U8) : Result (Option committee.Committee) := do
  let i := Slice.len bytes
  if i < committee.HEAD
  then ok none
  else
    let i1 := Slice.len bytes
    let i2 ← Slice.index_usize bytes 1#usize
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← ext.KEM_KEY * i3
    let i5 ← committee.HEAD + i4
    let i6 ← i5 + committee.TRAILER
    if i1 != i6
    then ok none
    else
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
      let t ← committee.Committee.threshold v
      let n ← committee.Committee.size v
      if t < 2#usize
      then ok none
      else
        if t > n
        then ok none
        else
          if n > 128#usize
          then ok none
          else
            let r ← committee.Committee.key_params v t
            let b ← core.result.Result.is_err r
            if b
            then ok none
            else
              let distinct ←
                committee.Committee.read_loop { start := 0#usize, «end» := n }
                  v true
              if distinct
              then ok (some v)
              else ok none

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::new]: loop body 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.committee.Committee.new_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) (formed : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bytes, formed))
  | some i =>
    let v ← Slice.index_usize keys i
    let i1 := alloc.vec.Vec.len v
    let v1 ← Slice.index_usize keys i
    let s := alloc.vec.Vec.deref v1
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1, formed && (i1 = ext.KEM_KEY)))

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::new]: loop 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_unaided.committee.Committee.new_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (bytes : alloc.vec.Vec Std.U8) (formed : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, bytes1, formed1) => committee.Committee.new_loop.body keys
      iter1 bytes1 formed1)
    (iter, bytes, formed)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::new]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.new
  (threshold : Std.U8) (set : Std.U8) (keys : Slice (alloc.vec.Vec Std.U8))
  (label : Array Std.U8 32#usize) (order : Std.U64) :
  Result (Option committee.Committee)
  := do
  let i := Slice.len keys
  let i1 ← lift (UScalar.cast .U8 i)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ threshold, i1, set ] : Array
      Std.U8 3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i2 := Slice.len keys
  let i3 := Slice.len keys
  let (bytes, formed) ←
    committee.Committee.new_loop { start := 0#usize, «end» := i3 } keys ret (i2
      <= 128#usize)
  let s ← lift (Array.to_slice label)
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
  let a ← lift (core.num.U64.to_le_bytes order)
  let s1 ← lift (Array.to_slice a)
  let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s1
  if formed
  then let s2 := alloc.vec.Vec.deref bytes2
       committee.Committee.read s2
  else ok none

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::bytes]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.bytes
  (self : committee.Committee) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::indices]: loop body 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.committee.Committee.indices_loop.body
  (iter : core.ops.range.Range Std.Usize) (indices : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done indices)
  | some i =>
    let i1 ← lift (UScalar.cast .U8 i)
    let i2 ← i1 + 1#u8
    let indices1 ← alloc.vec.Vec.push indices i2
    ok (cont (iter1, indices1))

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::indices]: loop 0:
    Source: 'moulin/unaided/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_unaided.committee.Committee.indices_loop
  (iter : core.ops.range.Range Std.Usize) (indices : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, indices1) => committee.Committee.indices_loop.body iter1
      indices1)
    (iter, indices)

/-- [moulin_unaided::committee::{moulin_unaided::committee::Committee}::indices]:
    Source: 'moulin/unaided/src/committee.rs' -/
def _root_.moulin_unaided.committee.Committee.indices
  (self : committee.Committee) : Result (alloc.vec.Vec Std.U8) := do
  let i ← committee.Committee.size self
  let indices := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 ← committee.Committee.size self
  committee.Committee.indices_loop { start := 0#usize, «end» := i1 } indices

end moulin_unaided
