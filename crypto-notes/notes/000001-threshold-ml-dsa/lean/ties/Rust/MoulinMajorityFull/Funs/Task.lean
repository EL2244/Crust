-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.CoreSrcOption
import Rust.MoulinMajorityFull.Funs.CoreSrcSliceCmp
import Rust.MoulinMajorityFull.Funs.Dist
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::task::{impl core::cmp::PartialEq<moulin_majority_full::task::Kind> for moulin_majority_full::task::Kind}::eq]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : task.Kind) (other : task.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [moulin_majority_full::task::{moulin_majority_full::task::Kind}::is_batch]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Kind.is_batch (self : task.Kind) : Result Bool := do
  match self with
  | task.Kind.KeyGeneration => ok false
  | task.Kind.Batch => ok true
  | task.Kind.Resharing => ok false
  | task.Kind.Packed => ok true

/-- [moulin_majority_full::task::counted]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.counted (numbers : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len numbers
  let i1 ← i + 1#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len numbers
  let i3 ← lift (UScalar.cast .U8 i2)
  let out1 ← alloc.vec.Vec.push out i3
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 numbers

/-- [moulin_majority_full::task::widened]: loop body 0:
    Source: 'moulin/majority-full/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.task.widened_loop.body
  (parties : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize parties i
    let out1 ← alloc.vec.Vec.push out i1
    let out2 ← alloc.vec.Vec.push out1 0#u8
    ok (cont (iter1, out2))

/-- [moulin_majority_full::task::widened]: loop 0:
    Source: 'moulin/majority-full/src/task.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.task.widened_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => task.widened_loop.body parties iter1 out1)
    (iter, out)

/-- [moulin_majority_full::task::widened]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.widened (parties : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len parties
  let i1 ← 2#usize * i
  let i2 ← i1 + 1#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := Slice.len parties
  let i4 ← lift (UScalar.cast .U8 i3)
  let out1 ← alloc.vec.Vec.push out i4
  let i5 := Slice.len parties
  task.widened_loop { start := 0#usize, «end» := i5 } parties out1

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::parties_part]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.parties_part
  (self : task.Task) : Result (alloc.vec.Vec Std.U8) := do
  match self.kind with
  | task.Kind.KeyGeneration =>
    let s := alloc.vec.Vec.deref self.parties
    task.counted s
  | task.Kind.Batch => let s := alloc.vec.Vec.deref self.parties
                       task.counted s
  | task.Kind.Resharing =>
    let s := alloc.vec.Vec.deref self.parties
    task.widened s
  | task.Kind.Packed =>
    let s := alloc.vec.Vec.deref self.parties
    task.counted s

/-- [moulin_majority_full::task::push_if]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.push_if
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (hash1 : Option (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  match hash1 with
  | none => ok parts
  | some hash2 =>
    let s ← lift (Array.to_slice hash2)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    alloc.vec.Vec.push parts v

/-- [moulin_majority_full::task::or_empty]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.or_empty
  (hash1 : Option (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match hash1 with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some hash2 =>
    let s ← lift (Array.to_slice hash2)
    alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [moulin_majority_full::task::{moulin_majority_full::task::Kind}::number]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Kind.number (self : task.Kind) : Result Std.U8 := do
  match self with
  | task.Kind.KeyGeneration => ok 1#u8
  | task.Kind.Batch => ok 2#u8
  | task.Kind.Resharing => ok 3#u8
  | task.Kind.Packed => ok 4#u8

/-- [moulin_majority_full::task::VERSION]
    Source: 'moulin/majority-full/src/task.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.task.VERSION : Slice Std.U8 :=
  Array.to_slice
    (Array.make 10#usize [
      109#u8, 111#u8, 117#u8, 108#u8, 105#u8, 110#u8, 45#u8, 109#u8, 45#u8,
      49#u8
      ])

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::parts]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.parts
  (self : task.Task) : Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 task.VERSION
  let parts ← alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v
  let i ← task.Kind.number self.kind
  let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let parts1 ← alloc.vec.Vec.push parts v1
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ self.attempts ]))
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let parts2 ← alloc.vec.Vec.push parts1 v2
  let s2 ← lift (Array.to_slice self.committee)
  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  let parts3 ← alloc.vec.Vec.push parts2 v3
  let v4 ← task.Task.parties_part self
  let parts4 ← alloc.vec.Vec.push parts3 v4
  let v5 ← task.or_empty self.key_share
  let parts5 ← alloc.vec.Vec.push parts4 v5
  let parts6 ← task.push_if parts5 self.new
  let parts7 ←
    match self.kind with
    | task.Kind.KeyGeneration => ok parts6
    | task.Kind.Batch => ok parts6
    | task.Kind.Resharing => ok parts6
    | task.Kind.Packed =>
      do
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ self.k, self.w ]))
      let v6 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      alloc.vec.Vec.push parts6 v6
  task.push_if parts7 self.key

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::rid]: loop body 0:
    Source: 'moulin/majority-full/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.task.Task.rid_loop.body
  (nonces : Slice Std.U8) (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (place : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len nonces
  if place < i
  then
    let i1 := Slice.len nonces
    let i2 ← i1 - place
    let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 64#usize
    let «end» ← place + i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) nonces { start := place, «end» }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let parts1 ← alloc.vec.Vec.push parts v
    ok (cont (parts1, «end»))
  else ok (done parts)

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::rid]: loop 0:
    Source: 'moulin/majority-full/src/task.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.task.Task.rid_loop
  (nonces : Slice Std.U8) (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (place : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (parts1, place1) => task.Task.rid_loop.body nonces parts1 place1)
    (parts, place)

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::rid]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.rid
  (self : task.Task) (nonces : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let parts ← task.Task.parts self
  let parts1 ← task.Task.rid_loop nonces parts 0#usize
  let s := alloc.vec.Vec.deref parts1
  hash.hash_owned (Rust.toStr "rid") s

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::write]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.write (self : task.Task) : Result (alloc.vec.Vec Std.U8) := do
  let v ← task.Task.parts self
  let s := alloc.vec.Vec.deref v
  let s1 ← hash.encode_owned s
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s1
  let s2 := alloc.vec.Vec.deref v1
  alloc.slice.Slice.to_vec core.clone.CloneU8 s2

/-- [moulin_majority_full::task::{impl core::clone::Clone for moulin_majority_full::task::Kind}::clone]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Kind.Insts.CoreCloneClone.clone
  (self : task.Kind) : Result task.Kind := do
  ok self

/-- [moulin_majority_full::task::{impl core::clone::Clone for moulin_majority_full::task::Task}::clone]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.Insts.CoreCloneClone.clone
  (self : task.Task) : Result task.Task := do
  let k ← task.Kind.Insts.CoreCloneClone.clone self.kind
  let i ← lift (core.clone.impls.CloneU8.clone self.attempts)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.committee
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.parties
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
      64#usize core.clone.CloneU8) self.key_share
  let o1 ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
      64#usize core.clone.CloneU8) self.new
  let o2 ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
      64#usize core.clone.CloneU8) self.key
  let i1 ← lift (core.clone.impls.CloneU8.clone self.k)
  let i2 ← lift (core.clone.impls.CloneU8.clone self.w)
  ok
    {
      kind := k,
      attempts := i,
      committee := a,
      parties := v,
      key_share := o,
      new := o1,
      key := o2,
      k := i1,
      w := i2
    }

/-- [moulin_majority_full::task::batch_attempts]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.batch_attempts (attempts : Std.Usize) : Result Bool := do
  let i ← dist.ATTEMPTS
  let i1 ← attempts % i
  if i1 = 0#usize
  then
    let i2 ← dist.ATTEMPTS
    if i2 <= attempts
    then ok (attempts <= dist.MOST_ATTEMPTS)
    else ok false
  else ok false

/-- [moulin_majority_full::task::rises]: loop body 0:
    Source: 'moulin/majority-full/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.task.rises_loop.body
  (numbers : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let i1 ← i - 1#usize
    let i2 ← Slice.index_usize numbers i1
    let i3 ← Slice.index_usize numbers i
    if i2 >= i3
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority_full::task::rises]: loop 0:
    Source: 'moulin/majority-full/src/task.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.task.rises_loop
  (iter : core.ops.range.Range Std.Usize) (numbers : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => task.rises_loop.body numbers iter1)
    iter

/-- [moulin_majority_full::task::rises]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.rises (numbers : Slice Std.U8) : Result Bool := do
  let i := Slice.len numbers
  task.rises_loop { start := 1#usize, «end» := i } numbers

/-- [moulin_majority_full::task::rising]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.rising
  (bytes : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U8)) := do
  let b ← core.slice.Slice.is_empty bytes
  if b
  then ok none
  else
    let i ← Slice.index_usize bytes 0#usize
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 := Slice.len bytes
    let i3 ← i2 - 1#usize
    if i1 != i3
    then ok none
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
          { start := 1#usize }
      let b1 ← task.rises s
      if b1
      then
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
            { start := 1#usize }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        ok (some v)
      else ok none

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::hash]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.hash (self : task.Task) : Result (Array Std.U8 64#usize) := do
  let v ← task.Task.parts self
  let s := alloc.vec.Vec.deref v
  hash.hash_owned (Rust.toStr "task") s

/-- [moulin_majority_full::task::narrowed]: loop body 0:
    Source: 'moulin/majority-full/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.task.narrowed_loop.body
  (wide : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (Option (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← i1 + 2#usize
    let i3 ← Slice.index_usize wide i2
    if i3 != 0#u8
    then ok (done none)
    else
      let i4 ← 2#usize * i
      let i5 ← i4 + 1#usize
      let i6 ← Slice.index_usize wide i5
      let out1 ← alloc.vec.Vec.push out i6
      ok (cont (iter1, out1))

/-- [moulin_majority_full::task::narrowed]: loop 0:
    Source: 'moulin/majority-full/src/task.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.task.narrowed_loop
  (iter : core.ops.range.Range Std.Usize) (wide : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => task.narrowed_loop.body wide iter1 out1)
    (iter, out)

/-- [moulin_majority_full::task::narrowed]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.narrowed
  (wide : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U8)) := do
  let i := Slice.len wide
  let i1 ← i % 2#usize
  if i1 = 0#usize
  then ok none
  else
    let i2 := Slice.len wide
    let i3 ← i2 / 2#usize
    let i4 ← i3 + 1#usize
    let out := alloc.vec.Vec.with_capacity Std.U8 i4
    let i5 ← Slice.index_usize wide 0#usize
    let out1 ← alloc.vec.Vec.push out i5
    let i6 := Slice.len wide
    let i7 ← i6 / 2#usize
    task.narrowed_loop { start := 0#usize, «end» := i7 } wide out1

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::resharing]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.resharing
  (attempts : Std.U8) (committee : Array Std.U8 64#usize)
  (bytes : Slice Std.U8) (parts : Slice hash.Span) :
  Result (Option task.Task)
  := do
  let i := Slice.len parts
  if i != 8#usize
  then ok none
  else
    let s ← Slice.index_usize parts 4#usize
    let s1 ← hash.Span.of s bytes
    let o ← task.narrowed s1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val
      let o1 ← task.rising s2
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s3 ← Slice.index_usize parts 5#usize
        let s4 ← hash.Span.of s3 bytes
        let o2 ← hash.digest s4
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s5 ← Slice.index_usize parts 6#usize
          let s6 ← hash.Span.of s5 bytes
          let o3 ← hash.digest s6
          let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let s7 ← Slice.index_usize parts 7#usize
            let s8 ← hash.Span.of s7 bytes
            let o4 ← hash.digest s8
            let cf4 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let i1 := alloc.vec.Vec.len val1
              let w ← lift (UScalar.cast .U8 i1)
              ok (some
                {
                  kind := task.Kind.Resharing,
                  attempts,
                  committee,
                  parties := val1,
                  key_share := (some val2),
                  new := (some val3),
                  key := (some val4),
                  k := 1#u8,
                  w
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                task.Task residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              task.Task residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            task.Task residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          task.Task residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        task.Task residual

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::packed]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.packed
  (attempts : Std.U8) (committee : Array Std.U8 64#usize)
  (bytes : Slice Std.U8) (parts : Slice hash.Span) :
  Result (Option task.Task)
  := do
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice hash.Span)
      parts 6#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let part ← hash.Span.of val bytes
    let i := Slice.len parts
    if i != 8#usize
    then ok none
    else
      let i1 := Slice.len part
      if i1 != 2#usize
      then ok none
      else
        let s ← Slice.index_usize parts 4#usize
        let s1 ← hash.Span.of s bytes
        let o1 ← task.rising s1
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s2 ← Slice.index_usize parts 5#usize
          let s3 ← hash.Span.of s2 bytes
          let o2 ← hash.digest s3
          let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s4 ← Slice.index_usize parts 7#usize
            let s5 ← hash.Span.of s4 bytes
            let o3 ← hash.digest s5
            let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let i2 ← Slice.index_usize part 0#usize
              let i3 ← Slice.index_usize part 1#usize
              ok (some
                {
                  kind := task.Kind.Packed,
                  attempts,
                  committee,
                  parties := val1,
                  key_share := (some val2),
                  new := none,
                  key := (some val3),
                  k := i2,
                  w := i3
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                task.Task residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              task.Task residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            task.Task residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      task.Task residual

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::batch]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.batch
  (attempts : Std.U8) (committee : Array Std.U8 64#usize)
  (bytes : Slice Std.U8) (parts : Slice hash.Span) :
  Result (Option task.Task)
  := do
  let i := Slice.len parts
  if i != 7#usize
  then ok none
  else
    let s ← Slice.index_usize parts 4#usize
    let s1 ← hash.Span.of s bytes
    let o ← task.rising s1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 ← Slice.index_usize parts 5#usize
      let s3 ← hash.Span.of s2 bytes
      let o1 ← hash.digest s3
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s4 ← Slice.index_usize parts 6#usize
        let s5 ← hash.Span.of s4 bytes
        let o2 ← hash.digest s5
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i1 := alloc.vec.Vec.len val
          let w ← lift (UScalar.cast .U8 i1)
          ok (some
            {
              kind := task.Kind.Batch,
              attempts,
              committee,
              parties := val,
              key_share := (some val1),
              new := none,
              key := (some val2),
              k := 1#u8,
              w
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            task.Task residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          task.Task residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        task.Task residual

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::key_generation]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.key_generation
  (attempts : Std.U8) (committee : Array Std.U8 64#usize)
  (bytes : Slice Std.U8) (parts : Slice hash.Span) :
  Result (Option task.Task)
  := do
  let i := Slice.len parts
  if i != 6#usize
  then ok none
  else
    let s ← Slice.index_usize parts 5#usize
    let s1 ← hash.Span.of s bytes
    let b ← core.slice.Slice.is_empty s1
    if b
    then
      let s2 ← Slice.index_usize parts 4#usize
      let s3 ← hash.Span.of s2 bytes
      let o ← task.rising s3
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 := alloc.vec.Vec.len val
        let w ← lift (UScalar.cast .U8 i1)
        ok (some
          {
            kind := task.Kind.KeyGeneration,
            attempts,
            committee,
            parties := val,
            key_share := none,
            new := none,
            key := none,
            k := 1#u8,
            w
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          task.Task residual
    else ok none

/-- [moulin_majority_full::task::byte]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.byte (part : Slice Std.U8) : Result (Option Std.U8) := do
  let i := Slice.len part
  if i = 1#usize
  then let i1 ← Slice.index_usize part 0#usize
       ok (some i1)
  else ok none

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::read]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.read (bytes : Slice Std.U8) : Result (Option task.Task) := do
  let o ← hash.spans_most bytes 8#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    if i < 6#usize
    then ok none
    else
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span)
          val 0#usize
      let s1 ← hash.Span.of s bytes
      let b ←
        core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s1 task.VERSION
      if b
      then ok none
      else
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span)
            val 1#usize
        let s3 ← hash.Span.of s2 bytes
        let o1 ← task.byte s3
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              hash.Span) val 2#usize
          let s5 ← hash.Span.of s4 bytes
          let o2 ← task.byte s5
          let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s6 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                hash.Span) val 3#usize
            let s7 ← hash.Span.of s6 bytes
            let o3 ← hash.digest s7
            let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              match val1 with
              | 1#uscalar =>
                let s8 := alloc.vec.Vec.deref val
                task.Task.key_generation val2 val3 bytes s8
              | 2#uscalar =>
                let s8 := alloc.vec.Vec.deref val
                task.Task.batch val2 val3 bytes s8
              | 3#uscalar =>
                let s8 := alloc.vec.Vec.deref val
                task.Task.resharing val2 val3 bytes s8
              | 4#uscalar =>
                let s8 := alloc.vec.Vec.deref val
                task.Task.packed val2 val3 bytes s8
              | _ => ok none
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                task.Task residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              task.Task residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            task.Task residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      task.Task residual

/-- [moulin_majority_full::task::{moulin_majority_full::task::Task}::names]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Task.names
  (self : task.Task) (key1 : Array Std.U8 64#usize) : Result Bool := do
  match self.key with
  | none => ok false
  | some named =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 named key1

/-- Trait implementation: [moulin_majority_full::task::{impl core::cmp::PartialEq<moulin_majority_full::task::Kind> for moulin_majority_full::task::Kind}]
    Source: 'moulin/majority-full/src/task.rs' -/
@[reducible]
impl_def task.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq task.Kind
  task.Kind := {
  eq := task.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    task.Kind.Insts.CoreCmpPartialEqKind
}

/-- Trait implementation: [moulin_majority_full::task::{impl core::clone::Clone for moulin_majority_full::task::Kind}]
    Source: 'moulin/majority-full/src/task.rs' -/
@[reducible]
def _root_.moulin_majority_full.task.Kind.Insts.CoreCloneClone : core.clone.Clone task.Kind := {
  clone := task.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::task::{impl core::marker::Copy for moulin_majority_full::task::Kind}]
    Source: 'moulin/majority-full/src/task.rs' -/
@[reducible]
def _root_.moulin_majority_full.task.Kind.Insts.CoreMarkerCopy : core.marker.Copy task.Kind := {
  cloneInst := task.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::task::{impl core::marker::StructuralPartialEq for moulin_majority_full::task::Kind}]
    Source: 'moulin/majority-full/src/task.rs' -/
@[reducible]
def _root_.moulin_majority_full.task.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq task.Kind := {
}

/-- [moulin_majority_full::task::{impl core::cmp::Eq for moulin_majority_full::task::Kind}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/task.rs' -/
def _root_.moulin_majority_full.task.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : task.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::task::{impl core::cmp::Eq for moulin_majority_full::task::Kind}]
    Source: 'moulin/majority-full/src/task.rs' -/
@[reducible]
def _root_.moulin_majority_full.task.Kind.Insts.CoreCmpEq : core.cmp.Eq task.Kind := {
  partialEqInst := task.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := task.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [moulin_majority_full::task::{impl core::clone::Clone for moulin_majority_full::task::Task}]
    Source: 'moulin/majority-full/src/task.rs' -/
@[reducible]
def _root_.moulin_majority_full.task.Task.Insts.CoreCloneClone : core.clone.Clone task.Task := {
  clone := task.Task.Insts.CoreCloneClone.clone
}

end moulin_majority_full
