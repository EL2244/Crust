-- Written by code/translate.sh from the crate moulin-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinHelped.Types
import Rust.MoulinCore.Models.Hash
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_helped

variable [X : moulin_majority.Ext]

/-- Trait implementation: [core::tuple::{impl core::default::Default for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.moulin_helped.Pair.Insts.CoreDefaultDefault {U : Type} {T : Type} (defaultDefaultInst :
  core.default.Default U) (defaultDefaultInst1 : core.default.Default T) :
  core.default.Default (U × T) := {
  default := Pair.Insts.CoreDefaultDefault.default defaultDefaultInst
    defaultDefaultInst1
}

/-- Trait implementation: [alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}]
    Source: 'alloc/src/vec/mod.rs' -/
@[reducible]
def _root_.moulin_helped.alloc.vec.Vec.Insts.CoreDefaultDefault (T : Type) : core.default.Default
  (alloc.vec.Vec T) := {
  default := alloc.vec.Vec.Insts.CoreDefaultDefault.default T
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_helped.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- [moulin_helped::committee::VERSION]
    Source: 'moulin/helped/src/committee.rs' -/
@[global_simps, irreducible]
def _root_.moulin_helped.committee.VERSION : Slice Std.U8 :=
  Array.to_slice
    (Array.make 10#usize [
      109#u8, 111#u8, 117#u8, 108#u8, 105#u8, 110#u8, 45#u8, 104#u8, 45#u8,
      49#u8
      ])

/-- [moulin_helped::committee::PARAMETERS]
    Source: 'moulin/helped/src/committee.rs' -/
@[global_simps, irreducible] def _root_.moulin_helped.committee.PARAMETERS : Std.U8 := 72#u8

/-- [moulin_helped::tags::KEY_EXTRA]
    Source: 'moulin/helped/src/tags.rs' -/
@[global_simps, irreducible]
def _root_.moulin_helped.tags.KEY_EXTRA : Result (Array (Array Std.Usize 2#usize) 2#usize) := do
  let i ← 10#usize * moulin_majority.suite.D
  let i1 ← moulin_majority.committee.SHARE + i
  let i2 ← 10#usize * moulin_majority.suite.DQ
  let i3 ← moulin_core.fips.LEN_L
  let i4 ← i3 + i2
  let i5 ← 3#usize * moulin_majority.suite.D
  let i6 ← moulin_majority.committee.SHARE + i5
  let i7 ← 3#usize * moulin_majority.suite.DQ
  let i8 ← moulin_core.fips.LEN_L
  let i9 ← i8 + i7
  ok
    (Array.make 2#usize [
      Array.make 2#usize [ i1, i4 ], Array.make 2#usize [ i6, i9 ]
      ])

/-- [moulin_helped::tags::HELD]
    Source: 'moulin/helped/src/tags.rs' -/
@[global_simps, irreducible]
def _root_.moulin_helped.tags.HELD : Result (Array Std.Usize 2#usize) := do
  let i ← 2#usize * moulin_majority.committee.SHARE
  let i1 ← 3#usize * moulin_majority.suite.D
  let i2 ← i + i1
  let i3 ← moulin_core.fips.LEN_L
  let i4 ← 2#usize * i3
  let i5 ← 3#usize * moulin_majority.suite.DQ
  let i6 ← i4 + i5
  ok (Array.make 2#usize [ i2, i6 ])

/-- [moulin_helped::committee::read]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.read
  (bytes : Slice Std.U8) :
  Result (Option moulin_majority.committee.Committee)
  := do
  let i := Slice.len bytes
  if i < 4#usize
  then ok none
  else
    let i1 ← Slice.index_usize bytes 2#usize
    if i1 != committee.PARAMETERS
    then ok none
    else
      let i2 ← Slice.index_usize bytes 3#usize
      if i2 < 1#u8
      then ok none
      else
        let i3 ← Slice.index_usize bytes 3#usize
        let i4 ← Slice.index_usize bytes 0#usize
        if i3 >= i4
        then ok none
        else
          let i5 ← Slice.index_usize bytes 3#usize
          let f ← lift (UScalar.cast .Usize i5)
          let version ←
            alloc.slice.Slice.to_vec core.clone.CloneU8 committee.VERSION
          let a ← tags.HELD
          let a1 ← tags.KEY_EXTRA
          moulin_majority.committee.Committee.with bytes
            {
              header := 4#usize,
              context := moulin_majority.committee.CONTEXT,
              f,
              version,
              held := a,
              key_extra := a1
            }

/-- [moulin_helped::committee::new]: loop body 0:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.committee.new_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let v ← Slice.index_usize keys i
    let s := alloc.vec.Vec.deref v
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [moulin_helped::committee::new]: loop 0:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_helped.committee.new_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => committee.new_loop.body keys iter1 bytes1)
    (iter, bytes)

/-- [moulin_helped::committee::new]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.new
  (t : Std.U8) (f : Std.U8) (keys : Slice (alloc.vec.Vec Std.U8))
  (context : Array Std.U8 96#usize) :
  Result (Option moulin_majority.committee.Committee)
  := do
  let b ← moulin_majority.committee.sized keys
  if b
  then
    let i := Slice.len keys
    let i1 ← lift (UScalar.cast .U8 i)
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ t, i1, committee.PARAMETERS, f ]))
    let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i2 := Slice.len keys
    let bytes1 ←
      committee.new_loop { start := 0#usize, «end» := i2 } keys bytes
    let s1 ← lift (Array.to_slice context)
    let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s1
    let s2 := alloc.vec.Vec.deref bytes2
    committee.read s2
  else ok none

/-- [moulin_helped::committee::read_share]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.read_share
  (bytes : Slice Std.U8) :
  Result (Option moulin_majority.committee.Share)
  := do
  let o ← moulin_majority.committee.Share.intact bytes
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := val }
    let o1 ← moulin_core.hash.spans s 8#usize
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) val1 1#usize
      let s2 ← moulin_core.hash.Span.of s1 bytes
      let o2 ← committee.read s2
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        moulin_majority.committee.Share.read_on bytes val2
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          moulin_majority.committee.Share residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        moulin_majority.committee.Share residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      moulin_majority.committee.Share residual

/-- [moulin_helped::committee::ours]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.ours
  (committee1 : moulin_majority.committee.Committee) : Result Bool := do
  let f ← moulin_majority.committee.Committee.impl.form committee1
  alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
    core.cmp.PartialEqU8 f.version committee.VERSION

/-- [moulin_helped::committee::whole]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.whole
  (share : moulin_majority.committee.Share) : Result Bool := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share.mod_p
  let i := alloc.vec.Vec.len v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) share.mod_q
  let i1 := alloc.vec.Vec.len v1
  let b ← committee.ours share.public.committee
  if b
  then
    let a ← tags.HELD
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
        (Array.make 2#usize [ i, i1 ]) a
    if b1
    then
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) share.pair_keys
      let i2 := alloc.vec.Vec.len v2
      let i3 ← moulin_majority.committee.Committee.n share.public.committee
      let i4 ← moulin_majority.committee.KEY * i3
      ok (i2 = i4)
    else ok false
  else ok false

/-- [moulin_helped::committee::lists]: loop body 0:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.committee.lists_loop.body
  (indices : Slice Std.U8) (index : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    if found
    then ok (cont (iter1, true))
    else let i1 ← Slice.index_usize indices i
         ok (cont (iter1, i1 = index))

/-- [moulin_helped::committee::lists]: loop 0:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_helped.committee.lists_loop
  (iter : core.ops.range.Range Std.Usize) (indices : Slice Std.U8)
  (index : Std.U8) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => committee.lists_loop.body indices index iter1
      found1)
    (iter, found)

/-- [moulin_helped::committee::lists]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.lists
  (indices : Slice Std.U8) (index : Std.U8) : Result Bool := do
  let i := Slice.len indices
  committee.lists_loop { start := 0#usize, «end» := i } indices index false

/-- [moulin_helped::committee::holders]: loop body 0:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.committee.holders_loop.body
  (set : Slice Std.U8) (signers : Slice Std.U8) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (others : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some i =>
    let i1 ← Slice.index_usize set i
    let b ← committee.lists signers i1
    if b
    then
      let places1 ← alloc.vec.Vec.push places i
      ok (cont (iter1, places1, others))
    else
      let i2 := Slice.len signers
      let i3 ← i2 + others
      if i3 < w
      then
        let places1 ← alloc.vec.Vec.push places i
        let others1 ← others + 1#usize
        ok (cont (iter1, places1, others1))
      else ok (cont (iter1, places, others))

/-- [moulin_helped::committee::holders]: loop 0:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_helped.committee.holders_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.U8)
  (signers : Slice Std.U8) (w : Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (others : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1, others1) => committee.holders_loop.body set signers w
      iter1 places1 others1)
    (iter, places, others)

/-- [moulin_helped::committee::holders]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.holders
  (set : Slice Std.U8) (signers : Slice Std.U8) (w : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len set
  committee.holders_loop { start := 0#usize, «end» := i } set signers w
    (alloc.vec.Vec.new Std.Usize) 0#usize

/-- [moulin_helped::deposit::GUARD]
    Source: 'moulin/helped/src/deposit.rs' -/
@[global_simps, irreducible]
def _root_.moulin_helped.deposit.GUARD : Result Std.Usize := do
  let i ← moulin_core.fips.LEN_L
  4#usize + i

/-- [moulin_helped::deposit::guard_counts]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.guard_counts
  (attempts : Std.Usize) (signers : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  let i ← deposit.GUARD
  let i1 ← i * attempts
  let i2 ← 4#usize + i1
  let i3 ← 8#usize * signers
  let i4 ← 8#usize + i3
  let i5 ← i4 * attempts
  let i6 ← moulin_core.fips.LEN_K
  let i7 ← i6 + i5
  ok (Array.make 2#usize [ i2, i7 ])

/-- [moulin_helped::committee::batch]: loop body 0:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.committee.batch_loop.body
  (set : Slice Std.U8) (signers : Slice Std.U8)
  (task : moulin_majority.committee.Task)
  (iter : core.ops.range.Range Std.Usize) (inside : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool)
    (moulin_majority.committee.Task × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (task, inside))
  | some i =>
    if inside
    then
      let i1 ← Slice.index_usize signers i
      let i2 ← moulin_majority.prepare.place_of task.group i1
      let i3 := Slice.len set
      ok (cont (iter1, i2 < i3))
    else ok (cont (iter1, false))

/-- [moulin_helped::committee::batch]: loop 0:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_helped.committee.batch_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.U8)
  (signers : Slice Std.U8) (task : moulin_majority.committee.Task)
  (inside : Bool) :
  Result (moulin_majority.committee.Task × Bool)
  := do
  loop
    (fun (iter1, inside1) => committee.batch_loop.body set signers task iter1
      inside1)
    (iter, inside)

/-- [moulin_helped::committee::batch]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.batch
  (on : moulin_majority.committee.Shared) (set : Slice Std.U8)
  (signers : Slice Std.U8) (attempts : Std.Usize) (k : Std.Usize)
  (w : Std.Usize) :
  Result (Option moulin_majority.committee.Task)
  := do
  let b ← committee.ours on.committee
  if b
  then
    let o ← moulin_majority.committee.Task.batch on set attempts k w
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len signers
      let i1 ← moulin_majority.committee.Committee.t on.committee
      let inside : Bool ←
        if i = i1
        then moulin_majority.committee.Committee.admits on.committee signers
        else ok false
      let i2 := Slice.len signers
      let (task, inside1) ←
        committee.batch_loop { start := 0#usize, «end» := i2 } set signers val
          inside
      if inside1
      then
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            (alloc.vec.Vec Std.U8)) task.parts { «end» := 6#usize }
        let parts ←
          alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec
            core.clone.CloneU8) s
        let v ← moulin_majority.committee.counted signers
        let parts1 ← alloc.vec.Vec.push parts v
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            (alloc.vec.Vec Std.U8)) task.parts { start := 6#usize }
        let parts2 ←
          alloc.vec.Vec.extend_from_slice (core.clone.CloneallocvecVec
            core.clone.CloneU8) parts1 s1
        let g ←
          if k > 0#usize
          then
            do
            let v1 ← committee.holders set signers w
            ok { task.group with holders := v1 }
          else ok task.group
        let i3 := Slice.len signers
        let a ← deposit.guard_counts attempts i3
        ok (some { task with group := g, extra := a, parts := parts2 })
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        moulin_majority.committee.Task residual
  else ok none

/-- [moulin_helped::committee::read_batch]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.read_batch
  (bytes : Slice Std.U8) (on : moulin_majority.committee.Shared) :
  Result (Option moulin_majority.committee.Task)
  := do
  let o ← moulin_core.hash.spans_most bytes 9#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    if i < 8#usize
    then ok none
    else
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) val 2#usize
      let attempts ← moulin_core.hash.Span.of s bytes
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) val 4#usize
      let set ← moulin_core.hash.Span.of s1 bytes
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) val 6#usize
      let signers ← moulin_core.hash.Span.of s2 bytes
      let i1 := alloc.vec.Vec.len val
      let shape ←
        if i1 = 9#usize
        then
          do
          let s3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              moulin_core.hash.Span) val 7#usize
          let s4 ← moulin_core.hash.Span.of s3 bytes
          alloc.slice.Slice.to_vec core.clone.CloneU8 s4
        else
          do
          let a := Array.repeat 2#usize 0#u8
          let s3 ← lift (Array.to_slice a)
          alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      let i2 := Slice.len attempts
      if i2 != 1#usize
      then ok none
      else
        let b ← core.slice.Slice.is_empty set
        if b
        then ok none
        else
          let b1 ← core.slice.Slice.is_empty signers
          if b1
          then ok none
          else
            let i3 := alloc.vec.Vec.len shape
            if i3 != 2#usize
            then ok none
            else
              let s3 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) set
                  { start := 1#usize }
              let s4 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  signers { start := 1#usize }
              let i4 ← Slice.index_usize attempts 0#usize
              let i5 ← lift (UScalar.cast .Usize i4)
              let i6 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.U8) shape 0#usize
              let i7 ← lift (UScalar.cast .Usize i6)
              let i8 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.U8) shape 1#usize
              let i9 ← lift (UScalar.cast .Usize i8)
              let o1 ← committee.batch on s3 s4 i5 i7 i9
              let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let v ← moulin_majority.committee.Task.write val1
                let b2 ←
                  alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
                    core.cmp.PartialEqU8 v bytes
                if b2
                then ok (some val1)
                else ok none
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  moulin_majority.committee.Task residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      moulin_majority.committee.Task residual

/-- [moulin_helped::committee::signers]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.signers
  (task : moulin_majority.committee.Task) : Result (alloc.vec.Vec Std.U8) := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) task.parts 6#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := 1#usize }
  alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [moulin_helped::committee::named]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.named
  (task : moulin_majority.committee.Task) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) task.parts 3#usize
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) task.parts 5#usize
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v2
  ok (v1, v3)

/-- [moulin_helped::committee::pick_signers]: loop body 0:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.committee.pick_signers_loop0.body
  (picked : Slice Std.U8) (queue : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (first : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some i =>
    let i1 ← Slice.index_usize picked i
    let b ← committee.lists queue i1
    if b
    then ok (cont (iter1, first))
    else
      let i2 ← Slice.index_usize picked i
      let first1 ← alloc.vec.Vec.push first i2
      ok (cont (iter1, first1))

/-- [moulin_helped::committee::pick_signers]: loop 0:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_helped.committee.pick_signers_loop0
  (iter : core.ops.range.Range Std.Usize) (picked : Slice Std.U8)
  (queue : Slice Std.U8) (first : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, first1) => committee.pick_signers_loop0.body picked queue
      iter1 first1)
    (iter, first)

/-- [moulin_helped::committee::pick_signers]: loop body 1:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.committee.pick_signers_loop1.body
  (picked : Slice Std.U8) (queue : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (first : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some i =>
    let i1 ← Slice.index_usize queue i
    let b ← committee.lists picked i1
    if b
    then
      let i2 ← Slice.index_usize queue i
      let first1 ← alloc.vec.Vec.push first i2
      ok (cont (iter1, first1))
    else ok (cont (iter1, first))

/-- [moulin_helped::committee::pick_signers]: loop 1:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_helped.committee.pick_signers_loop1
  (iter : core.ops.range.Range Std.Usize) (picked : Slice Std.U8)
  (queue : Slice Std.U8) (first : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, first1) => committee.pick_signers_loop1.body picked queue
      iter1 first1)
    (iter, first)

/-- [moulin_helped::committee::pick_signers]: loop body 2:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.committee.pick_signers_loop2.body
  (picked : Slice Std.U8) (first : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (signers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done signers)
  | some i =>
    let s := alloc.vec.Vec.deref first
    let i1 ← Slice.index_usize picked i
    let b ← committee.lists s i1
    if b
    then
      let i2 ← Slice.index_usize picked i
      let signers1 ← alloc.vec.Vec.push signers i2
      ok (cont (iter1, signers1))
    else ok (cont (iter1, signers))

/-- [moulin_helped::committee::pick_signers]: loop 2:
    Source: 'moulin/helped/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_helped.committee.pick_signers_loop2
  (iter : core.ops.range.Range Std.Usize) (picked : Slice Std.U8)
  (first : alloc.vec.Vec Std.U8) (signers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, signers1) => committee.pick_signers_loop2.body picked first
      iter1 signers1)
    (iter, signers)

/-- [moulin_helped::committee::pick_signers]:
    Source: 'moulin/helped/src/committee.rs' -/
def _root_.moulin_helped.committee.pick_signers
  (selector : moulin_majority.select.Selector) (picked : Slice Std.U8)
  (t : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let queue ← moulin_majority.select.Selector.impl.queue selector
  let i := Slice.len picked
  let first ←
    committee.pick_signers_loop0 { start := 0#usize, «end» := i } picked queue
      (alloc.vec.Vec.new Std.U8)
  let i1 := Slice.len queue
  let first1 ←
    committee.pick_signers_loop1 { start := 0#usize, «end» := i1 } picked queue
      first
  let first2 ← alloc.vec.Vec.truncate Global first1 t
  let i2 := Slice.len picked
  committee.pick_signers_loop2 { start := 0#usize, «end» := i2 } picked first2
    (alloc.vec.Vec.new Std.U8)

/-- [moulin_helped::coordinator::senders]: loop body 0:
    Source: 'moulin/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.coordinator.senders_loop.body
  (field : moulin_majority.wire.Field)
  (messages : Slice (Option (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ← alloc.vec.Vec.push out (some (alloc.vec.Vec.new Std.U8))
    let s := alloc.vec.Vec.deref field.from
    let b ← moulin_majority.group.has s j
    if b
    then
      let (message, came) ← moulin_majority.coordinator.heard messages j
      if came
      then
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option (alloc.vec.Vec Std.U8))) out1 j
        let out2 := index_mut_back (some message)
        ok (cont (iter1, out2))
      else
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option (alloc.vec.Vec Std.U8))) out1 j
        let out2 := index_mut_back none
        ok (cont (iter1, out2))
    else ok (cont (iter1, out1))

/-- [moulin_helped::coordinator::senders]: loop 0:
    Source: 'moulin/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_helped.coordinator.senders_loop
  (iter : core.ops.range.Range Std.Usize) (field : moulin_majority.wire.Field)
  (messages : Slice (Option (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => coordinator.senders_loop.body field messages iter1
      out1)
    (iter, out)

/-- [moulin_helped::coordinator::senders]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.senders
  (field : moulin_majority.wire.Field) (group : moulin_majority.group.Group)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  let i ← moulin_majority.group.Group.size group
  coordinator.senders_loop { start := 0#usize, «end» := i } field messages
    (alloc.vec.Vec.new (Option (alloc.vec.Vec Std.U8)))

/-- [moulin_helped::coordinator::sums]: loop body 0:
    Source: 'moulin/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.coordinator.sums_loop.body
  (v : alloc.vec.Vec Std.Usize) (cuts : alloc.vec.Vec moulin_majority.wire.Cut)
  (form : alloc.vec.Vec moulin_core.pack.Vector)
  (iter : core.ops.range.Range Std.Usize)
  (p : alloc.vec.Vec moulin_core.field.Fp)
  (q : alloc.vec.Vec moulin_core.field.Fq) (start : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec moulin_core.field.Fq) × Std.Usize)
    ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, q))
  | some v1 =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) form v1
    let v3 ← moulin_core.pack.Vector.values 0#usize
    let (p1, q1) ←
      if v2.modulus = v3.modulus
      then
        do
        let s := alloc.vec.Vec.deref cuts
        let s1 := alloc.vec.Vec.deref v
        let v4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.pack.Vector) form v1
        let p2 ←
          moulin_majority.wire.sum
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s s1 0#usize
            start v4
        ok (p2, q)
      else
        do
        let s := alloc.vec.Vec.deref cuts
        let s1 := alloc.vec.Vec.deref v
        let v4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.pack.Vector) form v1
        let q2 ←
          moulin_majority.wire.sum
            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s s1 0#usize
            start v4
        ok (p, q2)
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) form v1
    let i ← moulin_core.pack.Vector.len v4
    let start1 ← start + i
    ok (cont (iter1, p1, q1, start1))

/-- [moulin_helped::coordinator::sums]: loop 0:
    Source: 'moulin/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_helped.coordinator.sums_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (cuts : alloc.vec.Vec moulin_majority.wire.Cut)
  (form : alloc.vec.Vec moulin_core.pack.Vector)
  (p : alloc.vec.Vec moulin_core.field.Fp)
  (q : alloc.vec.Vec moulin_core.field.Fq) (start : Std.Usize) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, p1, q1, start1) => coordinator.sums_loop.body v cuts form
      iter1 p1 q1 start1)
    (iter, p, q, start)

/-- [moulin_helped::coordinator::sums]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.sums
  (fields : Slice moulin_majority.wire.Field)
  (group : moulin_majority.group.Group) (set : Slice Std.U8)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq))) moulin_majority.coordinator.Failure)
  := do
  let field ← Slice.index_usize fields 0#usize
  let v ← coordinator.senders field group messages
  let s := alloc.vec.Vec.deref v
  let r ← moulin_majority.coordinator.take fields group set s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let form ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.pack.Vector)) field.entry 0#usize
    let i := alloc.vec.Vec.len form
    let (p, q) ←
      coordinator.sums_loop { start := 0#usize, «end» := i } field.from val
        form (alloc.vec.Vec.new moulin_core.field.Fp) (alloc.vec.Vec.new
        moulin_core.field.Fq) 0#usize
    let s1 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p
    let s2 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) q
    ok (core.result.Result.Ok (s1, s2))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
      (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
      (core.convert.FromSame moulin_majority.coordinator.Failure) residual

/-- [moulin_helped::deposit::GRAM]
    Source: 'moulin/helped/src/deposit.rs' -/
@[global_simps, irreducible]
def _root_.moulin_helped.deposit.GRAM : Result Std.Usize := do
  let i ← moulin_core.ntt.N / 2#usize
  4#usize * i

/-- [moulin_helped::deposit::ROW]
    Source: 'moulin/helped/src/deposit.rs' -/
@[global_simps, irreducible]
def _root_.moulin_helped.deposit.ROW : Result Std.Usize := do
  let i ← moulin_core.ntt.N + 1#usize
  i + moulin_core.dist.CELLS

/-- [moulin_helped::deposit::TERM]
    Source: 'moulin/helped/src/deposit.rs' -/
@[global_simps, irreducible]
def _root_.moulin_helped.deposit.TERM : Result Std.Usize := do
  let i ← deposit.ROW
  let i1 ← 4#usize * i
  let i2 ← moulin_core.fips.LEN_L
  i1 + i2

/-- [moulin_helped::deposit::guard_at]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.guard_at
  (batch : moulin_majority.sign.Batch)
  (random : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (term : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (width : Std.Usize) (i : Std.Usize) :
  Result (Option deposit.Guard)
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      moulin_majority.sign.Attempt)) batch.attempts i
  let b := core.option.Option.is_none o
  if b
  then ok none
  else
    let (s, s1) := random
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← deposit.GUARD
    let i2 ← i1 * i
    let i3 ← 4#usize + i2
    let i4 ← i + 1#usize
    let i5 ← deposit.GUARD
    let i6 ← i5 * i4
    let i7 ← 4#usize + i6
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i3, «end» := i7 }
    let v1 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s2
    let x ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
    let i8 ← width * i
    let i9 ← moulin_core.fips.LEN_K
    let i10 ← i9 + i8
    let i11 ← i + 1#usize
    let i12 ← width * i11
    let i13 ← moulin_core.fips.LEN_K
    let i14 ← i13 + i12
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fq) v2 { start := i10, «end» := i14 }
    let v3 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s3
    let y ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v3
    let (s4, s5) := term
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
    let i15 ← deposit.TERM
    let i16 ← i15 * i
    let i17 ← deposit.GRAM
    let i18 ← i17 + i16
    let i19 ← i + 1#usize
    let i20 ← deposit.TERM
    let i21 ← i20 * i19
    let i22 ← deposit.GRAM
    let i23 ← i22 + i21
    let s6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v4 { start := i18, «end» := i23 }
    let v5 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s6
    let p ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v5
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s5
    let i24 ← width * i
    let i25 ← i + 1#usize
    let i26 ← width * i25
    let s7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fq) v6 { start := i24, «end» := i26 }
    let v7 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s7
    let q ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v7
    ok (some { random := (x, y), term := (p, q) })

/-- [moulin_helped::deposit::guards_of]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.guards_of_loop.body
  (c : moulin_majority.channel.Channel) (pk : moulin_core.fips.PublicKey)
  (ot : moulin_core.pick.OffsetTable) (p : moulin_core.params.Params)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (v1 : alloc.vec.Vec (Option moulin_majority.sign.Attempt))
  (p1 : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (random : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (term : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (guards : alloc.vec.Vec (Option deposit.Guard)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option deposit.Guard))) (alloc.vec.Vec (Option deposit.Guard)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done guards)
  | some i =>
    let o1 ←
      deposit.guard_at
        {
          ch := c,
          key := pk,
          table := ot,
          params := p,
          difference := v,
          gram := s,
          s1,
          attempts := v1,
          extra := p1
        } random term width i
    let guards1 ← alloc.vec.Vec.push guards o1
    ok (cont (iter1, guards1))

/-- [moulin_helped::deposit::guards_of]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.guards_of_loop
  (iter : core.ops.range.Range Std.Usize) (c : moulin_majority.channel.Channel)
  (pk : moulin_core.fips.PublicKey) (ot : moulin_core.pick.OffsetTable)
  (p : moulin_core.params.Params) (v : alloc.vec.Vec moulin_core.field.Fp)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (v1 : alloc.vec.Vec (Option moulin_majority.sign.Attempt))
  (p1 : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (random : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (term : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (width : Std.Usize) (guards : alloc.vec.Vec (Option deposit.Guard)) :
  Result (alloc.vec.Vec (Option deposit.Guard))
  := do
  loop
    (fun (iter1, guards1) => deposit.guards_of_loop.body c pk ot p v s s1 v1 p1
      random term width iter1 guards1)
    (iter, guards)

/-- [moulin_helped::deposit::guards_of]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.guards_of
  (batch : moulin_majority.sign.Batch)
  (random : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (term : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (width : Std.Usize) :
  Result (alloc.vec.Vec (Option deposit.Guard))
  := do
  let i := alloc.vec.Vec.len batch.attempts
  deposit.guards_of_loop { start := 0#usize, «end» := i } batch.ch batch.key
    batch.table batch.params batch.difference batch.gram batch.s1
    batch.attempts batch.extra random term width (alloc.vec.Vec.new (Option
    deposit.Guard))

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::of]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.of
  (batch : moulin_majority.sign.Batch) (signers : alloc.vec.Vec Std.Usize)
  (random : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (term : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))) :
  Result deposit.Ready
  := do
  let i := alloc.vec.Vec.len signers
  let i1 ← 8#usize * i
  let i2 ← 8#usize + i1
  let guards ← deposit.guards_of batch random term i2
  let (s, s1) := random
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) v { «end» := 4#usize }
  let v1 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s2
  let delta ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
  let i3 ← moulin_core.fips.LEN_K
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fq) v2 { «end» := i3 }
  let v3 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s3
  let delta_w ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v3
  let (s4, _) := term
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
  let i4 ← deposit.GRAM
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) v4 { «end» := i4 }
  let v5 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s5
  let gram ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v5
  ok
    {
      batch,
      signers,
      keys := (delta, delta_w),
      gram,
      guards,
      dropped := false,
      set := (alloc.vec.Vec.new Std.U8),
      named := (alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8)
    }

/-- [moulin_helped::deposit::places]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.places_loop.body
  (group : moulin_majority.group.Group) (indices : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize indices i
    let i2 ← moulin_majority.prepare.place_of group i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [moulin_helped::deposit::places]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.places_loop
  (iter : core.ops.range.Range Std.Usize) (group : moulin_majority.group.Group)
  (indices : Slice Std.U8) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => deposit.places_loop.body group indices iter1 out1)
    (iter, out)

/-- [moulin_helped::deposit::places]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.places
  (group : moulin_majority.group.Group) (indices : Slice Std.U8) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len indices
  deposit.places_loop { start := 0#usize, «end» := i } group indices
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::collected]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.collected
  (batch : moulin_majority.sign.Batch) (set : Slice Std.U8)
  (signers : Slice Std.U8)
  (named : ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  (sums : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))) :
  Result deposit.Ready
  := do
  let i := alloc.vec.Vec.len batch.attempts
  let i1 := Slice.len signers
  let a ← deposit.guard_counts i i1
  let x ← Array.index_usize a 0#usize
  let y ← Array.index_usize a 1#usize
  let signers1 ← deposit.places batch.ch.group signers
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO x
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    alloc.vec.from_elem moulin_core.field.Fq.Insts.CoreCloneClone
      moulin_core.field.Fq.ZERO y
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v1
  let ready ← deposit.Ready.of batch signers1 (s, s1) sums
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 set
  ok { ready with set := v2, named }

/-- [moulin_helped::deposit::field]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.field_loop.body
  (signers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (helpers : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done helpers)
  | some i =>
    let s := alloc.vec.Vec.deref signers
    let b ← moulin_majority.group.has s i
    if b
    then ok (cont (iter1, helpers))
    else
      let helpers1 ← alloc.vec.Vec.push helpers i
      ok (cont (iter1, helpers1))

/-- [moulin_helped::deposit::field]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.field_loop
  (iter : core.ops.range.Range Std.Usize) (helpers : alloc.vec.Vec Std.Usize)
  (signers : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, helpers1) => deposit.field_loop.body signers iter1 helpers1)
    (iter, helpers)

/-- [moulin_helped::deposit::field]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.field
  (batch : moulin_majority.sign.Batch) (signers : Slice Std.U8) :
  Result moulin_majority.wire.Field
  := do
  let count := alloc.vec.Vec.len batch.attempts
  let signers1 ← deposit.places batch.ch.group signers
  let i ← moulin_majority.group.Group.size batch.ch.group
  let helpers ←
    deposit.field_loop { start := 0#usize, «end» := i } (alloc.vec.Vec.new
      Std.Usize) signers1
  let i1 ← deposit.TERM
  let i2 ← i1 * count
  let i3 ← deposit.GRAM
  let i4 ← i3 + i2
  let v ← moulin_core.pack.Vector.values i4
  let i5 := alloc.vec.Vec.len signers1
  let i6 ← 8#usize * i5
  let i7 ← 8#usize + i6
  let i8 ← i7 * count
  let v1 ← moulin_core.pack.Vector.values_q i8
  let s := alloc.vec.Vec.deref helpers
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  moulin_majority.wire.Field.plain batch.ch.group
    moulin_majority.wire.Route.Sum s s1

/-- [moulin_helped::coordinator::collect]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.collect
  (batch : moulin_majority.sign.Batch) (task : moulin_majority.committee.Task)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result deposit.Ready moulin_majority.coordinator.Failure)
  := do
  let signers ← committee.signers task
  let s := alloc.vec.Vec.deref signers
  let field ← deposit.field batch s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ field ]))
  let s2 := alloc.vec.Vec.deref task.group.old
  let terms ← coordinator.sums s1 batch.ch.group s2 messages
  let s3 := alloc.vec.Vec.deref task.group.old
  let f ← moulin_majority.coordinator.complaints batch.ch.group s3 messages
  match terms with
  | core.result.Result.Ok terms1 =>
    let b ← alloc.vec.Vec.is_empty Global f.disputes
    if b
    then
      let s4 := alloc.vec.Vec.deref task.group.old
      let s5 := alloc.vec.Vec.deref signers
      let p ← committee.named task
      let r ← deposit.Ready.collected batch s4 s5 p terms1
      ok (core.result.Result.Ok r)
    else
      let s4 := alloc.vec.Vec.deref task.group.old
      let f1 ←
        moulin_majority.coordinator.complaints batch.ch.group s4 messages
      ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Found
        f1))
  | core.result.Result.Err f1 =>
    match f1 with
    | moulin_majority.coordinator.Failure.Found found =>
      ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Found
        { found with disputes := f.disputes }))
    | moulin_majority.coordinator.Failure.Disclose =>
      let s4 := alloc.vec.Vec.deref task.group.old
      let f2 ←
        moulin_majority.coordinator.complaints batch.ch.group s4 messages
      ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Found
        f2))
    | moulin_majority.coordinator.Failure.Abort _ =>
      let s4 := alloc.vec.Vec.deref task.group.old
      let f2 ←
        moulin_majority.coordinator.complaints batch.ch.group s4 messages
      ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Found
        f2))

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Batching}::start]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Batching.start
  (on : moulin_majority.committee.Shared)
  (task : moulin_majority.committee.Task)
  (strings : Array (Array Std.U8 64#usize) 2#usize) :
  Result (Option (coordinator.Batching × (alloc.vec.Vec Std.U8)))
  := do
  let v ← moulin_majority.committee.Task.write task
  let s := alloc.vec.Vec.deref v
  let o ← committee.read_batch s on
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let t ← moulin_majority.committee.Task.Insts.CoreCloneClone.clone val
    let (rounds, bytes) ←
      moulin_majority.coordinator.Preparing.start_on
        moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram on t
        strings
    ok (some ({ rounds, task := val }, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (coordinator.Batching × (alloc.vec.Vec Std.U8)) residual

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Batching}::group]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Batching.group
  (self : coordinator.Batching) : Result moulin_majority.group.Group := do
  moulin_majority.coordinator.Preparing.group
    moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
    self.rounds

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Batching}::round]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Batching.round
  (self : coordinator.Batching)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (moulin_majority.coordinator.Turn
    coordinator.Prepared) moulin_majority.coordinator.Failure) ×
    coordinator.Batching)
  := do
  let (r, p) ←
    moulin_majority.coordinator.Preparing.round
      moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
      self.rounds messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | moulin_majority.coordinator.Turn.Reply reply =>
      ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Reply reply),
        { self with rounds := p })
    | moulin_majority.coordinator.Turn.Done batch reply =>
      let t ←
        moulin_majority.committee.Task.Insts.CoreCloneClone.clone self.task
      ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Done
        { batch, task := t } reply), { self with rounds := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.coordinator.Turn coordinator.Prepared)
        (core.convert.FromSame moulin_majority.coordinator.Failure) residual
    ok (r1, { self with rounds := p })

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Batching}::identify]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Batching.identify
  (self : coordinator.Batching)
  (disclosures : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result moulin_majority.select.Findings
  := do
  moulin_majority.identify.Preparing.identify
    moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
    self.rounds disclosures

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Prepared}::collect]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Prepared.collect
  (self : coordinator.Prepared)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result deposit.Ready moulin_majority.coordinator.Failure)
  := do
  coordinator.collect self.batch self.task messages

/-- [moulin_helped::coordinator::{moulin_helped::deposit::Ready}::complaints]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Ready.complaints
  (self : deposit.Ready) (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result moulin_majority.select.Findings
  := do
  let s := alloc.vec.Vec.deref self.set
  moulin_majority.coordinator.complaints self.batch.ch.group s messages

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::led]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.led
  (self : deposit.Ready) (set : Slice Std.U8) : Result Bool := do
  let b ← moulin_majority.channel.Channel.is_party self.batch.ch
  if b
  then ok false
  else
    let s := alloc.vec.Vec.deref self.set
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 set s
    if b1
    then ok true
    else
      let i := alloc.vec.Vec.len self.batch.ch.group.old
      let i1 ← self.batch.ch.group.f + 1#usize
      ok (i = i1)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::spend]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.Ready.spend_loop.body
  (spent : moulin_majority.sign.Spent) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option deposit.Guard))
  (guards : alloc.vec.Vec (Option deposit.Guard)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option deposit.Guard)) × (alloc.vec.Vec (Option deposit.Guard)))
    ((alloc.vec.Vec (Option deposit.Guard)) × moulin_majority.sign.Spent ×
    (alloc.vec.Vec (Option deposit.Guard))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, spent, guards))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        spent.numbers i
    let i2 ← lift (UScalar.cast .Usize i1)
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        deposit.Guard)) v i2
    let (o2, o3) := core.option.Option.take o1
    let guards1 ← alloc.vec.Vec.push guards o2
    let v1 := index_mut_back o3
    ok (cont (iter1, v1, guards1))

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::spend]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.Ready.spend_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option deposit.Guard))
  (spent : moulin_majority.sign.Spent)
  (guards : alloc.vec.Vec (Option deposit.Guard)) :
  Result ((alloc.vec.Vec (Option deposit.Guard)) × moulin_majority.sign.Spent ×
    (alloc.vec.Vec (Option deposit.Guard)))
  := do
  loop
    (fun (iter1, v1, guards1) => deposit.Ready.spend_loop.body spent iter1 v1
      guards1)
    (iter, v, guards)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::spend]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.spend
  (self : deposit.Ready) (request : Slice Std.U8) (message : Slice Std.U8)
  (kind : Std.U8) :
  Result ((core.result.Result (moulin_majority.sign.Spent × (alloc.vec.Vec
    (Option deposit.Guard))) moulin_majority.Abort) × deposit.Ready)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ kind ]))
  let (r, b) ← moulin_majority.sign.Batch.spend self.batch request message s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b1 ← alloc.vec.Vec.is_empty Global self.guards
    let (spent, i) ←
      if b1
      then ok (val, 0#usize)
      else let i1 := alloc.vec.Vec.len val.numbers
           ok (val, i1)
    let (v, spent1, guards) ←
      deposit.Ready.spend_loop { start := 0#usize, «end» := i } self.guards
        spent (alloc.vec.Vec.new (Option deposit.Guard))
    ok (core.result.Result.Ok (spent1, guards),
      { self with batch := b, guards := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.sign.Spent × (alloc.vec.Vec (Option deposit.Guard)))
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, { self with batch := b })

/-- [moulin_helped::deposit::LONG]
    Source: 'moulin/helped/src/deposit.rs' -/
@[global_simps, irreducible] def _root_.moulin_helped.deposit.LONG : Std.U8 := 2#u8

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::signing]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.signing
  (self : deposit.Ready) (request : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.sign.Signing × (alloc.vec.Vec
    Std.U8)) moulin_majority.Abort) × deposit.Ready)
  := do
  let i := alloc.vec.Vec.len self.batch.ch.group.old
  let i1 ← 2#usize * self.batch.ch.group.f
  let r ← moulin_majority.require (i > i1) moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self1) ← deposit.Ready.spend self request message deposit.LONG
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s, _) := val
      let p ← moulin_majority.sign.Signing.start s
      ok (core.result.Result.Ok p, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.sign.Signing × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.sign.Signing × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::coordinator::long]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.long
  (ready : deposit.Ready) (set : Slice Std.U8) (numbers : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.coordinator.Online ×
    (alloc.vec.Vec Std.U8)) moulin_majority.Abort) × deposit.Ready)
  := do
  let b ← deposit.Ready.led ready set
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← lift (Array.to_slice (Array.make 1#usize [ deposit.LONG ]))
    let request ←
      moulin_majority.sign.Batch.request ready.batch numbers message s
    let s1 := alloc.vec.Vec.deref request
    let (r1, ready1) ← deposit.Ready.signing ready s1 message
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s2, _) := val
      let o ← moulin_majority.coordinator.Online.on s2 set
      ok (core.result.Result.Ok (o, request), ready1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.coordinator.Online × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r2, ready1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.coordinator.Online × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, ready)

/-- [moulin_helped::coordinator::add]: loop body 0:
    Source: 'moulin/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.coordinator.add_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (own : Slice F) (iter : core.ops.range.Range Std.Usize) (sums : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let t ← Slice.index_usize sums k
    let t1 ← Slice.index_usize own k
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let s ← Slice.update sums k t2
    ok (cont (iter1, s))

/-- [moulin_helped::coordinator::add]: loop 0:
    Source: 'moulin/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_helped.coordinator.add_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice F) (own : Slice F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, sums1) => coordinator.add_loop.body moulin_corefieldScalarInst
      own iter1 sums1)
    (iter, sums)

/-- [moulin_helped::coordinator::add]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.add
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (sums : Slice F) (own : Slice F) :
  Result (Slice F)
  := do
  let i := Slice.len sums
  coordinator.add_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } sums own

/-- [moulin_helped::short::{moulin_helped::short::Short}::own]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.own
  (self : short.Short) (ready : deposit.Ready) (k : Std.Usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len ready.signers
  let i1 ← k % i
  let s := alloc.vec.Vec.deref ready.signers
  let i2 ← moulin_majority.group.position s self.ch.me
  ok (i1 = i2)

/-- [moulin_helped::short::padded]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.padded
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : moulin_majority.channel.Channel) (context : Array Std.U8 64#usize)
  (signers : Slice Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) values
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ←
    moulin_majority.channel.Channel.mask moulin_corefieldScalarInst ch
      moulin_majority.suite.PAD context signers s
  let v1 := deref_mut_back1 s1
  ok (deref_mut_back v1)

/-- [moulin_helped::short::{moulin_helped::short::Short}::send]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.send_loop.body
  (self : short.Short) (ready : deposit.Ready)
  (iter : core.ops.range.Range Std.Usize)
  (shown : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (short.Short × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shown))
  | some k =>
    if self.ch.round = 3#usize
    then
      let b ← short.Short.own self ready k
      if b
      then
        let (v, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) shown
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fq) v k
        let v1 := index_mut_back moulin_core.field.Fq.ZERO
        let shown1 := deref_mut_back v1
        ok (cont (iter1, shown1))
      else ok (cont (iter1, shown))
    else ok (cont (iter1, shown))

/-- [moulin_helped::short::{moulin_helped::short::Short}::send]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.send_loop
  (iter : core.ops.range.Range Std.Usize) (self : short.Short)
  (ready : deposit.Ready)
  (shown : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (short.Short × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq)))
  := do
  loop
    (fun (iter1, shown1) => short.Short.send_loop.body self ready iter1 shown1)
    (iter, shown)

/-- [moulin_helped::short::{moulin_helped::short::Short}::send]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.send
  (self : short.Short) (ready : deposit.Ready)
  (both : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (pads : Bool) :
  Result ((alloc.vec.Vec Std.U8) × short.Short)
  := do
  let (p, q) := both
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p
  let b ← alloc.vec.Vec.is_empty Global v
  let form ←
    if b
    then ok (alloc.vec.Vec.new moulin_core.pack.Vector)
    else
      do
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p
      let i := alloc.vec.Vec.len v1
      let v2 ← moulin_core.pack.Vector.values i
      alloc.vec.Vec.push (alloc.vec.Vec.new moulin_core.pack.Vector) v2
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) q
  let b1 ← alloc.vec.Vec.is_empty Global v1
  let form1 ←
    if b1
    then ok form
    else
      do
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) q
      let i := alloc.vec.Vec.len v2
      let v3 ← moulin_core.pack.Vector.values_q i
      alloc.vec.Vec.push form v3
  let (self1, ready1, p1, q1) ←
    if pads
    then
      do
      let b2 ← moulin_majority.channel.Channel.is_party self.ch
      let (r, s, s1) ←
        if b2
        then
          do
          let s2 := alloc.vec.Vec.deref ready.signers
          let p2 ←
            short.padded moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
              self.ch self.context s2 p
          let s3 := alloc.vec.Vec.deref ready.signers
          let q2 ←
            short.padded moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
              self.ch self.context s3 q
          ok (ready, p2, q2)
        else ok (ready, p, q)
      ok (self, r, s, s1)
    else ok (self, ready, p, q)
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p1
  let s := alloc.vec.Vec.deref v2
  let bytes ←
    moulin_majority.channel.entry
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) q1
  let s1 := alloc.vec.Vec.deref v3
  let v4 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s1
  let shown ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v4
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) shown
  let i := alloc.vec.Vec.len v5
  let (self2, shown1) ←
    short.Short.send_loop { start := 0#usize, «end» := i } self1 ready1 shown
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) shown1
  let s2 := alloc.vec.Vec.deref v6
  let s3 ←
    moulin_majority.channel.entry
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s2
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s3
  let s4 := alloc.vec.Vec.deref v7
  let bytes1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      U8.Insts.ZeroizeDefaultIsZeroes bytes s4
  let s5 := alloc.vec.Vec.deref ready1.signers
  let s6 := alloc.vec.Vec.deref form1
  let field ←
    moulin_majority.wire.Field.plain self2.ch.group
      moulin_majority.wire.Route.Sum s5 s6
  let p2 ← moulin_majority.channel.single field bytes1
  let (v8, c) ← moulin_majority.channel.Channel.send self2.ch p2
  ok (v8, { self2 with ch := c, last := (p1, q1) })

/-- [moulin_helped::deposit::weigh]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.weigh_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (weight : F) (iter : core.ops.range.Range Std.Usize) (values : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some k =>
    let t ← Slice.index_usize values k
    let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul weight t
    let s ← Slice.update values k t1
    ok (cont (iter1, s))

/-- [moulin_helped::deposit::weigh]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.weigh_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F) (weight : F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, values1) => deposit.weigh_loop.body moulin_corefieldScalarInst
      weight iter1 values1)
    (iter, values)

/-- [moulin_helped::deposit::weigh]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.weigh
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (group : moulin_majority.group.Group) (places : Slice Std.Usize)
  (me : Std.Usize) (values : Slice F) :
  Result (Slice F)
  := do
  let weight ←
    moulin_majority.group.Group.weight moulin_corefieldScalarInst group places
      me
  let i := Slice.len values
  deposit.weigh_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } values weight

/-- [moulin_helped::short::{moulin_helped::short::Short}::start]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.start_loop.body
  (c : moulin_majority.channel.Channel) (iter : core.ops.range.Range Std.Usize)
  (ready : deposit.Ready)
  (v : alloc.vec.Vec (Option moulin_majority.sign.Attempt))
  (guards : alloc.vec.Vec (Option deposit.Guard))
  (waiting : alloc.vec.Vec (Option (moulin_majority.sign.Attempt ×
  deposit.Guard)))
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposit.Ready ×
    (alloc.vec.Vec (Option moulin_majority.sign.Attempt)) × (alloc.vec.Vec
    (Option deposit.Guard)) × (alloc.vec.Vec (Option
    (moulin_majority.sign.Attempt × deposit.Guard))) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (deposit.Ready × (alloc.vec.Vec (Option (moulin_majority.sign.Attempt ×
    deposit.Guard))) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ready, waiting, w))
  | some i =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        moulin_majority.sign.Attempt)) v i
    let (o2, o3) := core.option.Option.take o1
    let (o4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        deposit.Guard)) guards i
    let (o5, o6) := core.option.Option.take o4
    match o2 with
    | none =>
      let guards1 := index_mut_back1 o6
      let v1 := index_mut_back o3
      ok (cont (iter1, ready, v1, guards1, waiting, w))
    | some attempt =>
      match o5 with
      | none =>
        let guards1 := index_mut_back1 o6
        let v1 := index_mut_back o3
        ok (cont (iter1, ready, v1, guards1, waiting, w))
      | some guard =>
        let b ← moulin_majority.channel.Channel.is_party c
        let (ready1, w1, attempt1) ←
          if b
          then
            do
            let (v1, deref_mut_back) ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) w
            let i1 ← moulin_core.fips.LEN_K
            let i2 ← i1 * i
            let i3 ← i + 1#usize
            let i4 ← moulin_core.fips.LEN_K
            let i5 ← i4 * i3
            let (s, index_mut_back2) ←
              alloc.vec.Vec.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice
                moulin_core.field.Fq) v1 { start := i2, «end» := i5 }
            let v2 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) attempt.mask
            let s1 := alloc.vec.Vec.deref v2
            let s2 ← moulin_majority.sign.image ready.batch.key s1
            let v3 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
            let s3 := alloc.vec.Vec.deref v3
            let s4 ←
              core.slice.Slice.copy_from_slice
                moulin_core.field.Fq.Insts.CoreMarkerCopy s s3
            let v4 := index_mut_back2 s4
            let w2 := deref_mut_back v4
            ok (ready, w2, attempt)
          else ok (ready, w, attempt)
        let waiting1 ← alloc.vec.Vec.push waiting (some (attempt1, guard))
        let guards1 := index_mut_back1 o6
        let v1 := index_mut_back o3
        ok (cont (iter1, ready1, v1, guards1, waiting1, w1))

/-- [moulin_helped::short::{moulin_helped::short::Short}::start]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.start_loop
  (iter : core.ops.range.Range Std.Usize) (ready : deposit.Ready)
  (c : moulin_majority.channel.Channel)
  (v : alloc.vec.Vec (Option moulin_majority.sign.Attempt))
  (guards : alloc.vec.Vec (Option deposit.Guard))
  (waiting : alloc.vec.Vec (Option (moulin_majority.sign.Attempt ×
  deposit.Guard)))
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (deposit.Ready × (alloc.vec.Vec (Option (moulin_majority.sign.Attempt
    × deposit.Guard))) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq)))
  := do
  loop
    (fun (iter1, ready1, v1, guards1, waiting1, w1) =>
      short.Short.start_loop.body c iter1 ready1 v1 guards1 waiting1 w1)
    (iter, ready, v, guards, waiting, w)

/-- [moulin_helped::short::{moulin_helped::short::Short}::start]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.start
  (ready : deposit.Ready) (spent : moulin_majority.sign.Spent)
  (guards : alloc.vec.Vec (Option deposit.Guard)) (message : Slice Std.U8) :
  Result (short.Short × (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len spent.live
  let i1 ← moulin_core.fips.LEN_K
  let i2 ← i1 * i
  let v ←
    alloc.vec.from_elem moulin_core.field.Fq.Insts.CoreCloneClone
      moulin_core.field.Fq.ZERO i2
  let w ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v
  let i3 := alloc.vec.Vec.len spent.live
  let (ready1, waiting, w1) ←
    short.Short.start_loop { start := 0#usize, «end» := i3 } ready spent.ch
      spent.live guards (alloc.vec.Vec.new (Option
      (moulin_majority.sign.Attempt × deposit.Guard))) w
  let s := alloc.vec.Vec.deref ready1.signers
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) w1
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s2 ←
    deposit.weigh moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
      spent.ch.group s spent.ch.me s1
  let mu ← moulin_core.fips.PublicKey.mu ready1.batch.key message
  let p ← moulin_majority.deal.none
  let s3 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let v2 := deref_mut_back1 s2
  let w2 := deref_mut_back v2
  let (first, phase) ←
    short.Short.send
      {
        ch := spent.ch,
        mu,
        numbers := spent.numbers,
        context := spent.ch.view,
        waiting,
        live := (alloc.vec.Vec.new short.Live),
        last := p
      } ready1 (s3, w2) true
  ok (phase, first)

/-- [moulin_helped::deposit::SHORT]
    Source: 'moulin/helped/src/deposit.rs' -/
@[global_simps, irreducible] def _root_.moulin_helped.deposit.SHORT : Std.U8 := 1#u8

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::opening]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.opening
  (self : deposit.Ready) (request : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result (short.Short × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.guards
  let r ← moulin_majority.require (¬ b) moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self1) ← deposit.Ready.spend self request message deposit.SHORT
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (spent, guards) := val
      let p ← short.Short.start self1 spent guards message
      ok (core.result.Result.Ok p, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (short.Short × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (short.Short × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::FourRounds}::start]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.FourRounds.start
  (ready : deposit.Ready) (set : Slice Std.U8) (numbers : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result (coordinator.FourRounds × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let b ← deposit.Ready.led ready set
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← lift (Array.to_slice (Array.make 1#usize [ deposit.SHORT ]))
    let request ←
      moulin_majority.sign.Batch.request ready.batch numbers message s
    let s1 := alloc.vec.Vec.deref request
    let (r1, ready1) ← deposit.Ready.opening ready s1 message
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s2, _) := val
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 set
      ok (core.result.Result.Ok ({ follower := s2, set := v, ended := false },
        request), ready1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.FourRounds × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r2, ready1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.FourRounds × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, ready)

/-- [moulin_helped::short::{moulin_helped::short::Short}::spends]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.spends
  (self : short.Short) (ready : deposit.Ready) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      ready.batch.ch.session self.ch.session
  if b
  then ok (ready.batch.ch.me = self.ch.me)
  else ok false

/-- [moulin_helped::short::{moulin_helped::short::Short}::belongs]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.belongs
  (self : short.Short) (ready : deposit.Ready) : Result Bool := do
  if ready.dropped
  then ok false
  else short.Short.spends self ready

/-- [moulin_helped::short::{moulin_helped::short::Short}::signatures]: loop body 1:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.signatures_loop0_loop0.body
  (sums : Slice moulin_core.field.Fp) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some k =>
    let i1 ← moulin_core.fips.LEN_L
    let i2 ← i1 * i
    let i3 ← i2 + k
    let f ← Slice.index_usize sums i3
    let i4 ← moulin_core.field.Fp.value f
    let f1 ← moulin_core.field.Fq.reduce i4
    let z1 ← alloc.vec.Vec.push z f1
    ok (cont (iter1, z1))

/-- [moulin_helped::short::{moulin_helped::short::Short}::signatures]: loop 1:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.signatures_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice moulin_core.field.Fp)
  (i : Std.Usize) (z : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, z1) => short.Short.signatures_loop0_loop0.body sums i iter1
      z1)
    (iter, z)

/-- [moulin_helped::short::{moulin_helped::short::Short}::signatures]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.signatures_loop0.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec short.Live)
  (ready : deposit.Ready) (sums : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (signatures : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done signatures)
  | some i =>
    let live ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice short.Live) v
        i
    let i1 ← moulin_core.fips.LEN_L
    let z := alloc.vec.Vec.with_capacity moulin_core.field.Fq i1
    let i2 ← moulin_core.fips.LEN_L
    let z1 ←
      short.Short.signatures_loop0_loop0 { start := 0#usize, «end» := i2 } sums
        i z
    let s := alloc.vec.Vec.deref z1
    let o1 ←
      moulin_majority.sign.signature ready.batch a live.pick live.attempt s
    match o1 with
    | none => ok (cont (iter1, signatures))
    | some signature =>
      let signatures1 ← alloc.vec.Vec.push signatures signature
      ok (cont (iter1, signatures1))

/-- [moulin_helped::short::{moulin_helped::short::Short}::signatures]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.signatures_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec short.Live) (ready : deposit.Ready)
  (sums : Slice moulin_core.field.Fp)
  (signatures : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, signatures1) => short.Short.signatures_loop0.body a v ready
      sums iter1 signatures1)
    (iter, signatures)

/-- [moulin_helped::short::{moulin_helped::short::Short}::signatures]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.signatures
  (self : short.Short) (ready : deposit.Ready)
  (sums : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len self.live
  short.Short.signatures_loop0 { start := 0#usize, «end» := i } self.mu
    self.live ready sums (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [moulin_helped::short::{moulin_helped::short::Short}::live]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.impl.live (self : short.Short) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.live)

/-- [moulin_helped::tags::times_each]: loop body 1:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.times_each_loop0_loop0.body
  {F : Type} {W : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar
  F) (moulin_corefieldElementInst : moulin_core.field.Element W F)
  (n : Std.Usize) (e : Std.Usize) (product : W)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let t ← moulin_corefieldElementInst.value product c
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out
    let i ← n * c
    let i1 ← i + e
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) v i1
    let v1 := index_mut_back t
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [moulin_helped::tags::times_each]: loop 1:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.times_each_loop0_loop0
  {F : Type} {W : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar
  F) (moulin_corefieldElementInst : moulin_core.field.Element W F)
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) (e : Std.Usize)
  (product : W) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => tags.times_each_loop0_loop0.body
      moulin_corefieldScalarInst moulin_corefieldElementInst n e product iter1
      out1)
    (iter, out)

/-- [moulin_helped::tags::times_each]: loop body 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.times_each_loop0.body
  {F : Type} {W : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar
  F) (moulin_corefieldElementInst : moulin_core.field.Element W F)
  (values : Slice F) (x : W) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let t ← moulin_corefieldElementInst.read values e
    let product ← moulin_corefieldElementInst.coreopsarithMulInst.mul t x
    let i ← moulin_corefieldElementInst.DEGREE
    let out1 ←
      tags.times_each_loop0_loop0 moulin_corefieldScalarInst
        moulin_corefieldElementInst { start := 0#usize, «end» := i } n out e
        product
    ok (cont (iter1, out1))

/-- [moulin_helped::tags::times_each]: loop 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.times_each_loop0
  {F : Type} {W : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar
  F) (moulin_corefieldElementInst : moulin_core.field.Element W F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F) (x : W)
  (n : Std.Usize) (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => tags.times_each_loop0.body moulin_corefieldScalarInst
      moulin_corefieldElementInst values x n iter1 out1)
    (iter, out)

/-- [moulin_helped::tags::times_each]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.times_each
  {F : Type} {W : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar
  F) (moulin_corefieldElementInst : moulin_core.field.Element W F)
  (values : Slice F) (x : W) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len values
  let i1 ← moulin_corefieldElementInst.DEGREE
  let n ← i / i1
  let i2 := Slice.len values
  let t ← moulin_corefieldScalarInst.ZERO
  let v ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t i2
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  tags.times_each_loop0 moulin_corefieldScalarInst moulin_corefieldElementInst
    { start := 0#usize, «end» := n } values x n out

/-- [moulin_helped::short::add]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.add_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (a : Slice F) (b : Slice F) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let t ← Slice.index_usize a k
    let t1 ← Slice.index_usize b k
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out t2
    ok (cont (iter1, out1))

/-- [moulin_helped::short::add]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.add_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) (a : Slice F)
  (b : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => short.add_loop.body moulin_corefieldScalarInst a b
      iter1 out1)
    (iter, out)

/-- [moulin_helped::short::add]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.add
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) (a : Slice F)
  (b : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len a
  short.add_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i }
    out a b

/-- [moulin_helped::short::{moulin_helped::short::Short}::fourth]: loop body 1:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.fourth_loop0_loop0.body
  (first : Std.Usize)
  (z : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (iter : core.ops.range.Range Std.Usize)
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p
    let i ← first + k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) z
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v1 k
    let i1 ← moulin_core.field.Fq.value f1
    let i2 ← lift (UScalar.cast .U64 i1)
    let f2 ← moulin_core.field.Fp.reduce i2
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f2
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p
    let i3 ← first + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i3
    let v3 := index_mut_back f3
    let p1 := deref_mut_back v3
    ok (cont (iter1, p1))

/-- [moulin_helped::short::{moulin_helped::short::Short}::fourth]: loop 1:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.fourth_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (first : Std.Usize)
  (z : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, p1) => short.Short.fourth_loop0_loop0.body first z iter1 p1)
    (iter, p)

/-- [moulin_helped::short::{moulin_helped::short::Short}::fourth]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.fourth_loop0.body
  (c : moulin_majority.channel.Channel) (v : alloc.vec.Vec short.Live)
  (ready : deposit.Ready) (opened : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let live ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice short.Live) v
        i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p
    let first := alloc.vec.Vec.len v1
    let (s, _) := live.guard.term
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← deposit.ROW
    let i2 ← 4#usize * i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) v2 { start := i2 }
    let (s2, _) := live.guard.random
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) v3 { start := 4#usize }
    let f ← moulin_core.field.F4.Insts.Moulin_coreFieldElementFp.read opened i
    let s4 ←
      tags.times_each moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        moulin_core.field.F4.Insts.Moulin_coreFieldElementFp s3 f
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
    let s5 := alloc.vec.Vec.deref v4
    let p1 ←
      short.add moulin_core.field.Fp.Insts.Moulin_coreFieldScalar p s1 s5
    let b ← moulin_majority.channel.Channel.is_party c
    if b
    then
      let z ← moulin_majority.sign.response ready.batch live.pick live.attempt
      let s6 := alloc.vec.Vec.deref ready.signers
      let (v5, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) z
      let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v5)
      let s8 ←
        deposit.weigh moulin_core.field.Fq.Insts.Moulin_coreFieldScalar 
          c.group s6 c.me s7
      let i3 ← moulin_core.fips.LEN_L
      let v6 := deref_mut_back1 s8
      let z1 := deref_mut_back v6
      let p2 ←
        short.Short.fourth_loop0_loop0 { start := 0#usize, «end» := i3 } p1
          first z1
      ok (cont (iter1, p2))
    else ok (cont (iter1, p1))

/-- [moulin_helped::short::{moulin_helped::short::Short}::fourth]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.fourth_loop0
  (iter : core.ops.range.Range Std.Usize) (c : moulin_majority.channel.Channel)
  (v : alloc.vec.Vec short.Live) (ready : deposit.Ready)
  (opened : Slice moulin_core.field.Fp)
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, p1) => short.Short.fourth_loop0.body c v ready opened iter1
      p1)
    (iter, p)

/-- [moulin_helped::short::{moulin_helped::short::Short}::fourth]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.fourth
  (self : short.Short) (ready : deposit.Ready)
  (opened : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let p ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let i := alloc.vec.Vec.len self.live
  short.Short.fourth_loop0 { start := 0#usize, «end» := i } self.ch self.live
    ready opened p

/-- [moulin_helped::short::{moulin_helped::short::Short}::passes]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.passes_loop.body
  (ready : deposit.Ready) (sums : Slice moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize) (self : short.Short) (zero : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × short.Short × Bool)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done zero)
  | some k =>
    let b ← short.Short.own self ready k
    let (self1, b1) ←
      if b
      then
        do
        let f ← Slice.index_usize sums k
        let (_, s) := self.last
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fq) v k
        let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
        let b2 ←
          moulin_core.field.Fq.Insts.CoreCmpPartialEqFq.eq f2
            moulin_core.field.Fq.ZERO
        ok (self, b2)
      else ok (self, true)
    ok (cont (iter1, self1, zero && b1))

/-- [moulin_helped::short::{moulin_helped::short::Short}::passes]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.passes_loop
  (iter : core.ops.range.Range Std.Usize) (self : short.Short)
  (ready : deposit.Ready) (sums : Slice moulin_core.field.Fq) (zero : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, self1, zero1) => short.Short.passes_loop.body ready sums iter1
      self1 zero1)
    (iter, self, zero)

/-- [moulin_helped::short::{moulin_helped::short::Short}::passes]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.passes
  (self : short.Short) (ready : deposit.Ready)
  (sums : Slice moulin_core.field.Fq) :
  Result Bool
  := do
  let i := Slice.len sums
  short.Short.passes_loop { start := 0#usize, «end» := i } self ready sums true

/-- [moulin_helped::deposit::MASK]
    Source: 'moulin/helped/src/deposit.rs' -/
@[global_simps, irreducible] def _root_.moulin_helped.deposit.MASK : Str := Rust.toStr "m/1/mask"

/-- [moulin_helped::short::{moulin_helped::short::Short}::turn]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.turn
  (self : short.Short) (facts : Slice Std.U8)
  (landed : moulin_majority.wire.Landed) :
  Result short.Short
  := do
  let s ← lift (Array.to_slice self.context)
  let s1 ← moulin_majority.wire.Cut.all landed.common
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, facts, s1 ]))
  let a ← moulin_core.hash.hash deposit.MASK s2
  ok { self with context := a }

/-- [moulin_helped::short::{moulin_helped::short::Short}::finish]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.finish
  (self : short.Short) (ready : deposit.Ready)
  (landed : moulin_majority.wire.Landed) :
  Result ((moulin_majority.Step Bool) × short.Short)
  := do
  let opened ←
    moulin_majority.wire.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize 0#usize
  let v ←
    moulin_majority.wire.Landed.values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar landed 0#usize 1#usize
  let s := alloc.vec.Vec.deref v
  let b ← short.Short.passes self ready s
  let passes ← ct.open core.core.marker.CopyBool b
  let (self1, z) ←
    if passes
    then
      do
      let s1 := alloc.vec.Vec.deref opened
      let z1 ← short.Short.fourth self ready s1
      ok (self, z1)
    else
      do
      let i := alloc.vec.Vec.len self.live
      let i1 ← moulin_core.fips.LEN_L
      let i2 ← i1 * i
      let v1 ←
        alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
          moulin_core.field.Fp.ZERO i2
      let z1 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
      ok (self, z1)
  let s1 := alloc.vec.Vec.deref opened
  let v1 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
  let s2 := alloc.vec.Vec.deref v1
  let self2 ← short.Short.turn self1 s2 landed
  let s3 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fq)
  let (bytes, self3) ← short.Short.send self2 ready (z, s3) passes
  let b1 ← moulin_majority.channel.Channel.is_party self3.ch
  if b1
  then
    let c ← moulin_majority.channel.Channel.close self3.ch
    let p ← moulin_majority.deal.none
    ok (moulin_majority.Step.Done passes bytes,
      { self3 with ch := c, live := (alloc.vec.Vec.new short.Live), last := p })
  else ok (moulin_majority.Step.Done passes bytes, self3)

/-- [moulin_helped::short::accepted_at]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.accepted_at_loop.body
  (cells : Slice Bool) (row : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let b ← Slice.index_usize cells j
    if b
    then
      let i ← moulin_core.ntt.N + 1#usize
      let i1 ← i + j
      let f ← Slice.index_usize row i1
      let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add sum f
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [moulin_helped::short::accepted_at]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.accepted_at_loop
  (iter : core.ops.range.Range Std.Usize) (cells : Slice Bool)
  (row : Slice moulin_core.field.Fp) (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => short.accepted_at_loop.body cells row iter1 sum1)
    (iter, sum)

/-- [moulin_helped::short::accepted_at]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.accepted_at
  (term : Slice moulin_core.field.Fp) (cells : Slice Bool) (a : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i ← deposit.ROW
  let i1 ← i * a
  let i2 ← a + 1#usize
  let i3 ← deposit.ROW
  let i4 ← i3 * i2
  let row ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) term { start := i1, «end» := i4 }
  let i5 := Slice.len cells
  short.accepted_at_loop { start := 0#usize, «end» := i5 } cells row
    moulin_core.field.Fp.ZERO

/-- [moulin_helped::short::value_at]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.value_at
  (ready : deposit.Ready) (term : Slice moulin_core.field.Fp)
  (factors : Slice moulin_core.field.Fp) (a : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i ← deposit.ROW
  let i1 ← i * a
  let i2 ← a + 1#usize
  let i3 ← deposit.ROW
  let i4 ← i3 * i2
  let row ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) term { start := i1, «end» := i4 }
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) ready.gram
  let i5 ← moulin_core.ntt.N / 2#usize
  let i6 ← i5 * a
  let i7 ← moulin_core.ntt.N / 2#usize
  let i8 ← a + 1#usize
  let i9 ← i7 * i8
  let gram ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) v { start := i6, «end» := i9 }
  let i10 ← moulin_core.statistic.GRAM
  let i11 ← i10 - moulin_core.ntt.N
  let i12 ← moulin_core.statistic.GRAM
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) factors { start := i11, «end» := i12 }
  let f ← moulin_core.field.Fp.dot s row
  let i13 ← moulin_core.statistic.GRAM
  let i14 ← moulin_core.statistic.MASKED_NOISE
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) factors { start := i13, «end» := i14 }
  let f1 ← moulin_core.field.Fp.dot s1 gram
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  let f3 ← Slice.index_usize row moulin_core.ntt.N
  moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f3

/-- [moulin_helped::short::gap]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.gap
  (ready : deposit.Ready) (live : short.Live) (v : moulin_core.field.Fp) :
  Result moulin_core.field.F4
  := do
  let (term, _) := live.guard.term
  let s := alloc.vec.Vec.deref ready.batch.difference
  let factors ←
    moulin_core.statistic.factors_on moulin_core.statistic.Gram.Scaled
      ready.batch.params live.pick.c live.pick.cc s
  let cells ← moulin_core.statistic.admitted ready.batch.params v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) term
  let s1 := alloc.vec.Vec.deref v1
  let s2 := alloc.vec.Vec.deref factors
  let f ← short.value_at ready s1 s2 0#usize
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) term
  let s3 := alloc.vec.Vec.deref v2
  let s4 := alloc.vec.Vec.deref factors
  let f1 ← short.value_at ready s3 s4 1#usize
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) term
  let s5 := alloc.vec.Vec.deref v3
  let s6 := alloc.vec.Vec.deref factors
  let f2 ← short.value_at ready s5 s6 2#usize
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) term
  let s7 := alloc.vec.Vec.deref v4
  let s8 := alloc.vec.Vec.deref factors
  let f3 ← short.value_at ready s7 s8 3#usize
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) term
  let s9 := alloc.vec.Vec.deref v5
  let s10 ← lift (Array.to_slice cells)
  let f4 ← short.accepted_at s9 s10 0#usize
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) term
  let s11 := alloc.vec.Vec.deref v6
  let s12 ← lift (Array.to_slice cells)
  let f5 ← short.accepted_at s11 s12 1#usize
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) term
  let s13 := alloc.vec.Vec.deref v7
  let s14 ← lift (Array.to_slice cells)
  let f6 ← short.accepted_at s13 s14 2#usize
  let v8 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) term
  let s15 := alloc.vec.Vec.deref v8
  let s16 ← lift (Array.to_slice cells)
  let f7 ← short.accepted_at s15 s16 3#usize
  let (s17, _) := ready.keys
  let v9 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s17
  let s18 := alloc.vec.Vec.deref v9
  let delta ←
    moulin_core.field.F4.Insts.Moulin_coreFieldElementFp.read s18 0#usize
  let f8 ← moulin_core.field.F4.scale delta v
  let f9 ←
    moulin_core.field.F4.Insts.CoreOpsArithSubF4F4.sub
      (Array.make 4#usize [ f, f1, f2, f3 ]) f8
  let f10 ←
    moulin_core.field.F4.Insts.CoreOpsArithSubF4F4.sub
      (Array.make 4#usize [ f4, f5, f6, f7 ]) delta
  let f11 ←
    moulin_core.field.F4.Insts.CoreOpsArithMulF4F4.mul
      (Array.make 4#usize [
        moulin_core.field.Fp.ZERO, moulin_core.field.Fp.ONE,
        moulin_core.field.Fp.ZERO, moulin_core.field.Fp.ZERO
        ]) f10
  let f12 ← moulin_core.field.F4.Insts.CoreOpsArithAddF4F4.add f9 f11
  let (s19, _) := live.guard.random
  let v10 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s19
  let s20 := alloc.vec.Vec.deref v10
  let f13 ←
    moulin_core.field.F4.Insts.Moulin_coreFieldElementFp.read s20 0#usize
  moulin_core.field.F4.Insts.CoreOpsArithSubF4F4.sub f12 f13

/-- [moulin_helped::short::{moulin_helped::short::Short}::third]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.third_loop.body
  (v : alloc.vec.Vec short.Live) (ready : deposit.Ready)
  (v1 : Slice moulin_core.field.Fp) (opened : Slice moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, q))
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice short.Live) v
        i
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice short.Live) v
        i
    let f ← Slice.index_usize v1 i
    let f1 ← short.gap ready l1 f
    let s ← lift (Array.to_slice f1)
    let p1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes p s
    let (_, s1) := l.guard.term
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fq) v2 { start := 8#usize }
    let (_, s3) := l.guard.random
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s3
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fq) v3 { start := 8#usize }
    let f2 ← moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.read opened i
    let s5 ←
      tags.times_each moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
        moulin_core.field.F8.Insts.Moulin_coreFieldElementFq s4 f2
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s5
    let s6 := alloc.vec.Vec.deref v4
    let q1 ←
      short.add moulin_core.field.Fq.Insts.Moulin_coreFieldScalar q s2 s6
    ok (cont (iter1, p1, q1))

/-- [moulin_helped::short::{moulin_helped::short::Short}::third]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.third_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec short.Live)
  (ready : deposit.Ready) (v1 : Slice moulin_core.field.Fp)
  (opened : Slice moulin_core.field.Fq)
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  loop
    (fun (iter1, p1, q1) => short.Short.third_loop.body v ready v1 opened iter1
      p1 q1)
    (iter, p, q)

/-- [moulin_helped::short::{moulin_helped::short::Short}::third]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.third
  (self : short.Short) (ready : deposit.Ready) (v : Slice moulin_core.field.Fp)
  (opened : Slice moulin_core.field.Fq) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (p, q) ← moulin_majority.deal.none
  let i := alloc.vec.Vec.len self.live
  short.Short.third_loop { start := 0#usize, «end» := i } self.live ready v
    opened p q

/-- [moulin_helped::deposit::inner]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.inner_loop.body
  (x : Slice moulin_core.field.Fq) (y : Slice moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_core.field.F8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.F8)
    moulin_core.field.F8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some e =>
    let f ← moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.read x e
    let f1 ← moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.read y e
    let f2 ← moulin_core.field.F8.Insts.CoreOpsArithMulF8F8.mul f f1
    let sum1 ← moulin_core.field.F8.Insts.CoreOpsArithAddF8F8.add sum f2
    ok (cont (iter1, sum1))

/-- [moulin_helped::deposit::inner]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.inner_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fq)
  (y : Slice moulin_core.field.Fq) (sum : moulin_core.field.F8) :
  Result moulin_core.field.F8
  := do
  loop
    (fun (iter1, sum1) => deposit.inner_loop.body x y iter1 sum1)
    (iter, sum)

/-- [moulin_helped::deposit::inner]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.inner
  (x : Slice moulin_core.field.Fq) (y : Slice moulin_core.field.Fq) :
  Result moulin_core.field.F8
  := do
  let i ← moulin_core.fips.LEN_K
  let i1 ← i / 8#usize
  deposit.inner_loop { start := 0#usize, «end» := i1 } x y
    moulin_core.field.F8.ZERO

/-- [moulin_helped::short::{moulin_helped::short::Short}::second]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.second_loop.body
  (c : moulin_majority.channel.Channel) (v : alloc.vec.Vec short.Live)
  (ready : deposit.Ready) (iter : core.ops.range.Range Std.Usize)
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (deposit.Ready × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ready, p, q))
  | some i =>
    let live ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice short.Live) v
        i
    let b ← moulin_majority.channel.Channel.is_party c
    if b
    then
      let f ← moulin_majority.sign.statistic ready.batch live.pick live.attempt
      let p1 ←
        moulin_core.secret.SecretVec.push
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes p f
      let (_, s) := live.guard.term
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s
      let s1 := alloc.vec.Vec.deref v1
      let term ←
        moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.read s1 0#usize
      let (_, s2) := live.guard.random
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
      let s3 := alloc.vec.Vec.deref v2
      let mask ←
        moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.read s3 0#usize
      let (_, s4) := ready.keys
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s4
      let s5 := alloc.vec.Vec.deref v3
      let s6 := alloc.vec.Vec.deref live.w
      let f1 ← deposit.inner s5 s6
      let f2 ← moulin_core.field.F8.Insts.CoreOpsArithSubF8F8.sub term f1
      let f3 ← moulin_core.field.F8.Insts.CoreOpsArithSubF8F8.sub f2 mask
      let s7 ← lift (Array.to_slice f3)
      let q1 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes q s7
      ok (cont (iter1, p1, q1))
    else
      let p1 ←
        moulin_core.secret.SecretVec.push
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes p
          moulin_core.field.Fp.ZERO
      let (_, s) := live.guard.term
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s
      let s1 := alloc.vec.Vec.deref v1
      let term ←
        moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.read s1 0#usize
      let (_, s2) := live.guard.random
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
      let s3 := alloc.vec.Vec.deref v2
      let mask ←
        moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.read s3 0#usize
      let (_, s4) := ready.keys
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s4
      let s5 := alloc.vec.Vec.deref v3
      let s6 := alloc.vec.Vec.deref live.w
      let f ← deposit.inner s5 s6
      let f1 ← moulin_core.field.F8.Insts.CoreOpsArithSubF8F8.sub term f
      let f2 ← moulin_core.field.F8.Insts.CoreOpsArithSubF8F8.sub f1 mask
      let s7 ← lift (Array.to_slice f2)
      let q1 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes q s7
      ok (cont (iter1, p1, q1))

/-- [moulin_helped::short::{moulin_helped::short::Short}::second]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.second_loop
  (iter : core.ops.range.Range Std.Usize) (c : moulin_majority.channel.Channel)
  (v : alloc.vec.Vec short.Live) (ready : deposit.Ready)
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (deposit.Ready × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq)))
  := do
  loop
    (fun (iter1, p1, q1) => short.Short.second_loop.body c v ready iter1 p1 q1)
    (iter, p, q)

/-- [moulin_helped::short::{moulin_helped::short::Short}::second]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.second
  (self : short.Short) (ready : deposit.Ready) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (p, q) ← moulin_majority.deal.none
  let i := alloc.vec.Vec.len self.live
  let (ready1, p1, q1) ←
    short.Short.second_loop { start := 0#usize, «end» := i } self.ch 
      self.live ready p q
  let s := alloc.vec.Vec.deref ready1.signers
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p1
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s2 ←
    deposit.weigh moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      self.ch.group s self.ch.me s1
  let v1 := deref_mut_back1 s2
  let p2 := deref_mut_back v1
  ok (p2, q1)

/-- [moulin_helped::short::picked]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.picked_loop0.body
  (p : moulin_core.pick.Pick) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (moulin_core.pick.Pick × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, out))
  | some k =>
    let i ← Array.index_usize p.c k
    let i1 ← i + 3#i64
    let i2 ← lift (IScalar.hcast .U8 i1)
    let i3 ← i2 % 3#u8
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [moulin_helped::short::picked]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.picked_loop0
  (iter : core.ops.range.Range Std.Usize) (p : moulin_core.pick.Pick)
  (out : alloc.vec.Vec Std.U8) :
  Result (moulin_core.pick.Pick × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => short.picked_loop0.body p iter1 out1)
    (iter, out)

/-- [moulin_helped::short::picked]: loop body 1:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.picked_loop1.body
  (p : moulin_core.pick.Pick) (iter : core.ops.range.Range Std.Usize)
  (half : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done half)
  | some k =>
    let i ← Array.index_usize p.cc k
    let f ← moulin_core.field.Fp.from_i64 i
    let half1 ← alloc.vec.Vec.push half f
    ok (cont (iter1, half1))

/-- [moulin_helped::short::picked]: loop 1:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.picked_loop1
  (iter : core.ops.range.Range Std.Usize) (p : moulin_core.pick.Pick)
  (half : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, half1) => short.picked_loop1.body p iter1 half1)
    (iter, half)

/-- [moulin_helped::short::picked]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.picked (live : short.Live) : Result (alloc.vec.Vec Std.U8) := do
  let i ← moulin_core.ntt.N / 2#usize
  let half := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) live.number
  let (p, out1) ←
    short.picked_loop0 { start := 0#usize, «end» := moulin_core.ntt.N }
      live.pick out
  let i1 ← moulin_core.ntt.N / 2#usize
  let half1 ← short.picked_loop1 { start := 0#usize, «end» := i1 } p half
  let s := alloc.vec.Vec.deref half1
  let v ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let s1 := alloc.vec.Vec.deref v
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 := alloc.vec.Vec.deref live.w
  let v1 ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s2
  let s3 := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3

/-- [moulin_helped::short::{moulin_helped::short::Short}::picks]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.picks_loop.body
  (v : alloc.vec.Vec short.Live) (iter : core.ops.range.Range Std.Usize)
  (facts : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done facts)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice short.Live) v
        i
    let v1 ← short.picked l
    let s := alloc.vec.Vec.deref v1
    let facts1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 facts s
    ok (cont (iter1, facts1))

/-- [moulin_helped::short::{moulin_helped::short::Short}::picks]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.picks_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec short.Live)
  (facts : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, facts1) => short.Short.picks_loop.body v iter1 facts1)
    (iter, facts)

/-- [moulin_helped::short::{moulin_helped::short::Short}::picks]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.picks
  (self : short.Short) (ready : deposit.Ready) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.live
  let facts ←
    short.Short.picks_loop { start := 0#usize, «end» := i } self.live
      (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref ready.batch.difference
  let v ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let s1 := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 facts s1

/-- [moulin_helped::short::{moulin_helped::short::Short}::pick]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.Short.pick_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (ready : deposit.Ready) (w : Slice moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Option (moulin_majority.sign.Attempt × deposit.Guard)))
  (v2 : alloc.vec.Vec short.Live) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (moulin_majority.sign.Attempt × deposit.Guard))) × (alloc.vec.Vec
    short.Live)) ((alloc.vec.Vec (Option (moulin_majority.sign.Attempt ×
    deposit.Guard))) × (alloc.vec.Vec short.Live)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2))
  | some i =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        (moulin_majority.sign.Attempt × deposit.Guard))) v1 i
    let (o2, o3) := core.option.Option.take o1
    match o2 with
    | none => let v3 := index_mut_back o3
              ok (cont (iter1, v3, v2))
    | some p =>
      let (attempt, guard) := p
      let i1 ← moulin_core.fips.LEN_K
      let i2 ← i1 * i
      let i3 ← i + 1#usize
      let i4 ← moulin_core.fips.LEN_K
      let i5 ← i4 * i3
      let w1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fq) w
          { start := i2, «end» := i5 }
      let o4 ← moulin_majority.sign.challenge ready.batch a attempt w1
      match o4 with
      | none => let v3 := index_mut_back o3
                ok (cont (iter1, v3, v2))
      | some pick =>
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v
            i
        let v3 ←
          alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone w1
        let v4 ←
          alloc.vec.Vec.push v2
            ({ attempt, guard, pick, number := i6, w := v3 } : short.Live)
        let v5 := index_mut_back o3
        ok (cont (iter1, v5, v4))

/-- [moulin_helped::short::{moulin_helped::short::Short}::pick]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.Short.pick_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Option (moulin_majority.sign.Attempt × deposit.Guard)))
  (v2 : alloc.vec.Vec short.Live) (ready : deposit.Ready)
  (w : Slice moulin_core.field.Fq) :
  Result ((alloc.vec.Vec (Option (moulin_majority.sign.Attempt ×
    deposit.Guard))) × (alloc.vec.Vec short.Live))
  := do
  loop
    (fun (iter1, v3, v4) => short.Short.pick_loop.body a v ready w iter1 v3 v4)
    (iter, v1, v2)

/-- [moulin_helped::short::{moulin_helped::short::Short}::pick]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.pick
  (self : short.Short) (ready : deposit.Ready) (w : Slice moulin_core.field.Fq)
  :
  Result short.Short
  := do
  let i := alloc.vec.Vec.len self.waiting
  let (v, v1) ←
    short.Short.pick_loop { start := 0#usize, «end» := i } self.mu self.numbers
      self.waiting self.live ready w
  ok { self with waiting := v, live := v1 }

/-- [moulin_helped::short::reported]: loop body 1:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.reported_loop0_loop0.body
  (cells : Array Bool 120#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let b ← Array.index_usize cells j
    let i ← lift (UScalar.cast_fromBool .U8 b)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [moulin_helped::short::reported]: loop 1:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.reported_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (cells : Array Bool 120#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => short.reported_loop0_loop0.body cells iter1 out1)
    (iter, out)

/-- [moulin_helped::short::reported]: loop body 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.short.reported_loop0.body
  (ready : deposit.Ready) (v : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize v i
    let cells ← moulin_core.statistic.admitted ready.batch.params f
    let s ← lift (Array.to_slice cells)
    let i1 := Slice.len s
    let out1 ←
      short.reported_loop0_loop0 { start := 0#usize, «end» := i1 } out cells
    ok (cont (iter1, out1))

/-- [moulin_helped::short::reported]: loop 0:
    Source: 'moulin/helped/src/short.rs' -/
@[rust_loop]
def _root_.moulin_helped.short.reported_loop0
  (iter : core.ops.range.Range Std.Usize) (ready : deposit.Ready)
  (v : Slice moulin_core.field.Fp) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => short.reported_loop0.body ready v iter1 out1)
    (iter, out)

/-- [moulin_helped::short::reported]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.reported
  (ready : deposit.Ready) (v : Slice moulin_core.field.Fp)
  (opened : Slice moulin_core.field.Fq) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar v
  let i := Slice.len v
  let out1 ← short.reported_loop0 { start := 0#usize, «end» := i } ready v out
  let v1 ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar opened
  let s := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s

/-- [moulin_helped::short::{moulin_helped::short::Short}::step]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.step
  (self : short.Short) (ready : deposit.Ready) (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.Step Bool)
    moulin_majority.Abort) × short.Short)
  := do
  let b ← short.Short.belongs self ready
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, c) ← moulin_majority.channel.Channel.take self.ch incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match c.round.val with
      | 2 =>
        let v ←
          moulin_majority.wire.Landed.values
            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar val 0#usize
            0#usize
        let s := alloc.vec.Vec.deref v
        let self1 ← short.Short.pick { self with ch := c } ready s
        let facts ← short.Short.picks self1 ready
        let s1 := alloc.vec.Vec.deref facts
        let self2 ← short.Short.turn self1 s1 val
        let shares ← short.Short.second self2 ready
        let b1 ← alloc.vec.Vec.is_empty Global self2.live
        if b1
        then
          let p ← moulin_majority.deal.none
          ok (core.result.Result.Ok (moulin_majority.Step.Done true
            (alloc.vec.Vec.new Std.U8)), { self2 with last := p })
        else
          let (v1, self3) ← short.Short.send self2 ready shares true
          ok (core.result.Result.Ok (moulin_majority.Step.Send v1), self3)
      | 3 =>
        let v ←
          moulin_majority.wire.Landed.values
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar val 0#usize
            0#usize
        let opened ←
          moulin_majority.wire.Landed.values
            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar val 0#usize
            1#usize
        let s := alloc.vec.Vec.deref v
        let s1 := alloc.vec.Vec.deref opened
        let v1 ← short.reported ready s s1
        let s2 := alloc.vec.Vec.deref v1
        let self1 ← short.Short.turn { self with ch := c } s2 val
        let s3 := alloc.vec.Vec.deref v
        let s4 := alloc.vec.Vec.deref opened
        let shares ← short.Short.third self1 ready s3 s4
        let b1 ← alloc.vec.Vec.is_empty Global self1.live
        if b1
        then
          let p ← moulin_majority.deal.none
          ok (core.result.Result.Ok (moulin_majority.Step.Done true
            (alloc.vec.Vec.new Std.U8)), { self1 with last := p })
        else
          let (v2, self2) ← short.Short.send self1 ready shares true
          ok (core.result.Result.Ok (moulin_majority.Step.Send v2), self2)
      | _ =>
        let (s, self1) ← short.Short.finish { self with ch := c } ready val
        ok (core.result.Result.Ok s, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.Step Bool) (core.convert.FromSame
          moulin_majority.Abort) residual
      ok (r2, { self with ch := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.Step Bool) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::FourRounds}::turn]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.FourRounds.turn
  (self : coordinator.FourRounds) (ready : deposit.Ready)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (moulin_majority.coordinator.Turn (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) moulin_majority.coordinator.Failure) ×
    coordinator.FourRounds)
  := do
  let s ← moulin_majority.channel.Channel.impl.fields self.follower.ch
  let s1 := alloc.vec.Vec.deref self.set
  let r ← coordinator.sums s self.follower.ch.group s1 messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (p, q) := val
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (s3, s4) := self.follower.last
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
    let s5 := alloc.vec.Vec.deref v1
    let s6 ←
      coordinator.add moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2 s5
    let (v2, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) q
    let (s7, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v2)
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s4
    let s8 := alloc.vec.Vec.deref v3
    let s9 ←
      coordinator.add moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s7 s8
    if self.follower.ch.round = 4#usize
    then
      let v4 := deref_mut_back1 s6
      let p1 := deref_mut_back v4
      let v5 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p1
      let s10 := alloc.vec.Vec.deref v5
      let v6 ← short.Short.signatures self.follower ready s10
      let r1 ← moulin_majority.wire.Reply.Insts.CoreDefaultDefault.default
      ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Done v6 r1),
        self)
    else
      let v4 := deref_mut_back1 s6
      let p1 := deref_mut_back v4
      let v5 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p1
      let s10 := alloc.vec.Vec.deref v5
      let v6 ←
        moulin_core.pack.write_values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s10
      let i ← moulin_majority.group.Group.size self.follower.ch.group
      let v7 ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) i
      let v8 := deref_mut_back3 s9
      let q1 := deref_mut_back2 v8
      let v9 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) q1
      let s11 := alloc.vec.Vec.deref v9
      let v10 ←
        moulin_core.pack.write_values
          moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s11
      let s12 := alloc.vec.Vec.deref v10
      let v11 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s12
      let v12 ←
        moulin_majority.wire.Reply.shared { common := v11, «private» := v7 }
      let s13 := alloc.vec.Vec.deref v12
      let (r1, s14) ← short.Short.step self.follower ready s13
      match r1 with
      | core.result.Result.Ok _ =>
        let i1 ← short.Short.impl.live s14
        if i1 = 0#usize
        then
          ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Done
            (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
            { common := v11, «private» := v7 }), { self with follower := s14 })
        else
          ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Reply
            { common := v11, «private» := v7 }), { self with follower := s14 })
      | core.result.Result.Err abort =>
        ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Abort
          abort), { self with follower := s14 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.coordinator.Turn (alloc.vec.Vec (alloc.vec.Vec
        Std.U8))) (core.convert.FromSame moulin_majority.coordinator.Failure)
        residual
    ok (r1, self)

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::FourRounds}::round]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.FourRounds.round
  (self : coordinator.FourRounds) (ready : deposit.Ready)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (moulin_majority.coordinator.Turn (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) moulin_majority.coordinator.Failure) ×
    coordinator.FourRounds)
  := do
  if self.ended
  then
    ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Abort
      moulin_majority.Abort.OutOfTurn), self)
  else
    let b ← short.Short.belongs self.follower ready
    if b
    then
      let (turn, self1) ← coordinator.FourRounds.turn self ready messages
      let (self2, turn1, b1) ←
        match turn with
        | core.result.Result.Ok t =>
          do
          let b2 : Bool ←
            match t with
            | moulin_majority.coordinator.Turn.Reply _ => ok true
            | moulin_majority.coordinator.Turn.Done _ _ => ok false
          ok (self1, turn, b2)
        | core.result.Result.Err _ => ok (self1, turn, false)
      ok (turn1, { self2 with ended := (¬ b1) })
    else
      ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Abort
        moulin_majority.Abort.OutOfTurn), self)

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Fallback}::new]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Fallback.new
  (limit : Std.Usize) : Result coordinator.Fallback := do
  ok
    {
      limit,
      since := 0#usize,
      messages := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
      counts := (alloc.vec.Vec.new Std.Usize)
    }

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Fallback}::place]: loop body 0:
    Source: 'moulin/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.coordinator.Fallback.place_loop.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (message : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a message
    if b
    then ok (cont (iter1, i))
    else ok (cont (iter1, place))

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Fallback}::place]: loop 0:
    Source: 'moulin/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_helped.coordinator.Fallback.place_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (message : Array Std.U8 64#usize)
  (place : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, place1) => coordinator.Fallback.place_loop.body v message
      iter1 place1)
    (iter, place)

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Fallback}::place]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Fallback.place
  (self : coordinator.Fallback) (message : Array Std.U8 64#usize) :
  Result Std.Usize
  := do
  let place := alloc.vec.Vec.len self.messages
  let i := alloc.vec.Vec.len self.messages
  coordinator.Fallback.place_loop { start := 0#usize, «end» := i }
    self.messages message place

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Fallback}::next]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Fallback.next
  (self : coordinator.Fallback) (message : Array Std.U8 64#usize)
  (offered : Std.Usize) (linked : Bool) :
  Result ((Std.Usize × Std.U8) × coordinator.Fallback)
  := do
  let place ← coordinator.Fallback.place self message
  let i := alloc.vec.Vec.len self.messages
  let (v, v1) ←
    if place = i
    then
      do
      let v2 ← alloc.vec.Vec.push self.messages message
      let v3 ← alloc.vec.Vec.push self.counts 0#usize
      ok (v2, v3)
    else ok (self.messages, self.counts)
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
      place
  let count ←
    if self.since > i1
    then ok self.since
    else
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        place
  if count >= self.limit
  then
    if linked
    then
      ok ((offered, deposit.LONG), { self with messages := v, counts := v1 })
    else
      let taken ←
        if count < self.limit
        then
          do
          let i2 ← self.limit - count
          if i2 < offered
          then self.limit - count
          else ok offered
        else ok offered
      let i2 ← self.since + taken
      let (i3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) v1 place
      let i4 ← i3 + taken
      let v2 := index_mut_back i4
      ok ((taken, deposit.SHORT),
        { self with since := i2, messages := v, counts := v2 })
  else
    let taken ←
      if count < self.limit
      then
        do
        let i2 ← self.limit - count
        if i2 < offered
        then self.limit - count
        else ok offered
      else ok offered
    let i2 ← self.since + taken
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v1 place
    let i4 ← i3 + taken
    let v2 := index_mut_back i4
    ok ((taken, deposit.SHORT),
      { self with since := i2, messages := v, counts := v2 })

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Fallback}::signed]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Fallback.signed
  (self : coordinator.Fallback) (message : Array Std.U8 64#usize) :
  Result coordinator.Fallback
  := do
  let place ← coordinator.Fallback.place self message
  let i := alloc.vec.Vec.len self.messages
  if place < i
  then
    let i1 := alloc.vec.Vec.len self.messages
    let last ← i1 - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.messages last
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.counts last
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) self.messages place
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.counts place
    let v := index_mut_back a
    let v1 ← alloc.vec.Vec.truncate Global v last
    let v2 := index_mut_back1 i2
    let v3 ← alloc.vec.Vec.truncate Global v2 last
    ok { self with since := 0#usize, messages := v1, counts := v3 }
  else ok { self with since := 0#usize }

/-- [moulin_helped::keygen::{moulin_helped::keygen::KeyGen}::follow]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.KeyGen.follow
  (committee1 : moulin_majority.committee.Committee) :
  Result keygen.KeyGen
  := do
  let kg ← moulin_majority.keygen.KeyGen.follow committee1
  ok { inner := kg, testing := none }

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Keying}::keygen]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Keying.keygen
  (committee1 : moulin_majority.committee.Committee) :
  Result (Option (coordinator.Keying × (alloc.vec.Vec Std.U8)))
  := do
  let b ← committee.ours committee1
  if b
  then
    let kg ← keygen.KeyGen.follow committee1
    let t ← moulin_majority.committee.Task.keygen committee1
    let v ← moulin_majority.committee.Task.write t
    ok (some
      ({
         follower := (coordinator.Follower.KeyGen kg),
         made := none,
         ended := false
       }, v))
  else ok none

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::new]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.new
  (task : moulin_majority.committee.Task)
  («from» : moulin_majority.committee.Shared)
  («to» : moulin_majority.committee.Committee)
  (start : (moulin_majority.channel.Channel × moulin_majority.pairs.Greeting ×
  ((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
  (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))) :
  Result (reshare.Reshare × (alloc.vec.Vec Std.U8))
  := do
  let (ch, greeting, first) := start
  let (message, ch1) ← moulin_majority.channel.Channel.send ch first
  let a := Array.repeat 64#usize 0#u8
  let c ← moulin_majority.committee.Committee.Insts.CoreCloneClone.clone «to»
  let pk ← moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone «from».key
  let p ← moulin_majority.deal.none
  let p1 ← moulin_majority.deal.none
  ok
    ({
       ch := ch1,
       task,
       next := { «name» := a, committee := c, key := pk },
       greeting,
       own := p,
       held := p1,
       test := none
     }, message)

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::follow]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.follow
  (task : moulin_majority.committee.Task)
  («from» : moulin_majority.committee.Shared)
  («to» : moulin_majority.committee.Committee) :
  Result reshare.Reshare
  := do
  let s ← moulin_majority.channel.empty
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let first ← moulin_majority.pairs.Greeting.fields task.group s s1
  let t ← moulin_majority.committee.Task.Insts.CoreCloneClone.clone task
  let g ← moulin_majority.group.Group.Insts.CoreCloneClone.clone task.group
  let c ← moulin_majority.channel.Channel.follower g
  let g1 ← moulin_majority.pairs.Greeting.Insts.CoreDefaultDefault.default
  let (r, _) ← reshare.Reshare.new t «from» «to» (c, g1, first)
  ok r

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Keying}::reshare]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Keying.reshare
  («from» : moulin_majority.committee.Shared) (set : Slice Std.U8)
  («to» : moulin_majority.committee.Committee) :
  Result (Option (coordinator.Keying × (alloc.vec.Vec Std.U8)))
  := do
  let b ← committee.ours «from».committee
  if b
  then
    let b1 ← committee.ours «to»
    if b1
    then
      let o ← moulin_majority.committee.Task.reshare «from» set «to»
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r ← reshare.Reshare.follow val «from» «to»
        let v ← moulin_majority.committee.Task.write val
        ok (some
          ({
             follower := (coordinator.Follower.Reshare r),
             made := none,
             ended := false
           }, v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (coordinator.Keying × (alloc.vec.Vec Std.U8)) residual
    else ok none
  else ok none

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Keying}::on]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Keying.on
  (follower : coordinator.Follower) : Result coordinator.Keying := do
  ok { follower, made := none, ended := false }

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::channel]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.channel
  (self : reshare.Reshare) : Result moulin_majority.channel.Channel := do
  ok self.ch

/-- [moulin_helped::keygen::{moulin_helped::keygen::KeyGen}::channel]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.KeyGen.channel
  (self : keygen.KeyGen) : Result moulin_majority.channel.Channel := do
  ok self.inner.ch

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Keying}::channel]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Keying.channel
  (self : coordinator.Keying) : Result moulin_majority.channel.Channel := do
  match self.follower with
  | coordinator.Follower.KeyGen follower => keygen.KeyGen.channel follower
  | coordinator.Follower.Reshare follower => reshare.Reshare.channel follower

/-- [moulin_helped::tags::testers]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.testers
  (ch : moulin_majority.channel.Channel) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  if ch.group.new = 0#usize
  then let v ← moulin_majority.group.Group.olds ch.group
       ok (v, ch.group.f)
  else let v ← moulin_majority.group.Group.news ch.group
       ok (v, ch.group.new_f)

/-- [moulin_helped::tags::stored]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.stored
  (ch : moulin_majority.channel.Channel) :
  Result ((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let (places, _) ← tags.testers ch
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8 ]))
  let s1 := alloc.vec.Vec.deref places
  let s2 := alloc.vec.Vec.deref places
  let s3 ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
  let f ←
    moulin_majority.wire.Field.new ch.group moulin_majority.wire.Route.Echo s
      s1 s2 s3
  let s4 ← moulin_majority.channel.empty
  moulin_majority.channel.single f s4

/-- [moulin_helped::tags::{moulin_helped::tags::TagTest}::held]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.TagTest.held
  (self : tags.TagTest) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  ok (self.p.held, self.q.held)

/-- [moulin_helped::tags::{moulin_helped::tags::Side<F, N>}::at]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.Side.at
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : tags.Side F N) (k : Std.Usize) :
  Result (moulin_majority.extension.Ext F N)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) self.test
  let s := alloc.vec.Vec.deref v
  moulin_majority.extension.Ext.at N moulin_corefieldScalarInst s k

/-- [moulin_helped::tags::weighed]: loop body 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.weighed_loop.body
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (r : moulin_majority.extension.Ext F N)
  (values : Slice F) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : moulin_majority.extension.Ext F N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_majority.extension.Ext F N)) (moulin_majority.extension.Ext F N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some back =>
    let i ← n - 1#usize
    let i1 ← i - back
    let e ←
      moulin_majority.extension.Ext.at N moulin_corefieldScalarInst values i1
    let e1 ←
      moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt.add
        moulin_corefieldScalarInst sum e
    let sum1 ←
      moulin_majority.extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_corefieldScalarInst r e1
    ok (cont (iter1, sum1))

/-- [moulin_helped::tags::weighed]: loop 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.weighed_loop
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.Usize)
  (r : moulin_majority.extension.Ext F N) (values : Slice F) (n : Std.Usize)
  (sum : moulin_majority.extension.Ext F N) :
  Result (moulin_majority.extension.Ext F N)
  := do
  loop
    (fun (iter1, sum1) => tags.weighed_loop.body moulin_corefieldScalarInst r
      values n iter1 sum1)
    (iter, sum)

/-- [moulin_helped::tags::weighed]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.weighed
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (r : moulin_majority.extension.Ext F N)
  (values : Slice F) :
  Result (moulin_majority.extension.Ext F N)
  := do
  let i := Slice.len values
  let n ← i / N
  let sum ← moulin_majority.extension.Ext.ZERO N moulin_corefieldScalarInst
  tags.weighed_loop moulin_corefieldScalarInst { start := 0#usize, «end» := n }
    r values n sum

/-- [moulin_helped::tags::key_part]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.key_part
  {F : Type} (held : Slice F) (d : Std.Usize) : Result Std.Usize := do
  let i := Slice.len held
  let i1 ← 3#usize * d
  let i2 ← i - i1
  i2 / 2#usize

/-- [moulin_helped::tags::tags]: loop body 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.tags_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (held : Slice F) (d : Std.Usize) (first : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k % d
    let i1 ← count * i
    let i2 ← first + i1
    let i3 ← k / d
    let i4 ← i2 + i3
    let t ← Slice.index_usize held i4
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out t
    ok (cont (iter1, out1))

/-- [moulin_helped::tags::tags]: loop 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.tags_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (held : Slice F) (d : Std.Usize)
  (first : Std.Usize) (count : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => tags.tags_loop.body moulin_corefieldScalarInst held d
      first count iter1 out1)
    (iter, out)

/-- [moulin_helped::tags::tags]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.tags
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (held : Slice F) (d : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let i ← tags.key_part held d
  let i1 ← 2#usize * d
  let first ← i + i1
  let i2 ← tags.key_part held d
  let i3 ← i2 / d
  let count ← i3 + 1#usize
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new
      F)
  let i4 ← d * count
  tags.tags_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i4 }
    held d first count out

/-- [moulin_helped::tags::{moulin_helped::tags::Side<F, N>}::third]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.Side.third
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : tags.Side F N)
  (o1 : moulin_majority.extension.Ext F N)
  (o2 : moulin_majority.extension.Ext F N) :
  Result (moulin_majority.extension.Ext F N)
  := do
  let e ← tags.Side.at moulin_corefieldScalarInst self 1#usize
  let e1 ←
    moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt.add
      moulin_corefieldScalarInst o2 e
  let e2 ←
    moulin_majority.extension.Ext.Insts.CoreOpsArithMulExtExt.mul
      moulin_corefieldScalarInst o1 e1
  let e3 ← tags.Side.at moulin_corefieldScalarInst self 0#usize
  let e4 ←
    moulin_majority.extension.Ext.Insts.CoreOpsArithMulExtExt.mul
      moulin_corefieldScalarInst o2 e3
  let e5 ←
    moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt.add
      moulin_corefieldScalarInst e2 e4
  let e6 ← tags.Side.at moulin_corefieldScalarInst self 2#usize
  let e7 ←
    moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt.add
      moulin_corefieldScalarInst e5 e6
  let s := alloc.vec.Vec.deref self.sums
  let e8 ←
    moulin_majority.extension.Ext.at N moulin_corefieldScalarInst s 0#usize
  let product ←
    moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt.add
      moulin_corefieldScalarInst e7 e8
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) self.held
  let s1 := alloc.vec.Vec.deref v
  let s2 ← tags.tags moulin_corefieldScalarInst s1 N
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) s2
  let s3 := alloc.vec.Vec.deref v1
  let e9 ← tags.weighed moulin_corefieldScalarInst self.coin s3
  let e10 ←
    moulin_majority.extension.Ext.Insts.CoreOpsArithSubExtExt.sub
      moulin_corefieldScalarInst product e9
  let e11 ← tags.Side.at moulin_corefieldScalarInst self 4#usize
  moulin_majority.extension.Ext.Insts.CoreOpsArithSubExtExt.sub
    moulin_corefieldScalarInst e10 e11

/-- [moulin_helped::tags::tag_key]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.tag_key
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (held : Slice F) :
  Result (moulin_majority.extension.Ext F N)
  := do
  let i ← tags.key_part held N
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice F) held { start := i }
  moulin_majority.extension.Ext.at N moulin_corefieldScalarInst s 1#usize

/-- [moulin_helped::tags::elements]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.elements
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (held : Slice F) (d : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let n ← tags.key_part held d
  let i ← n + d
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice F)
      held { start := n, «end» := i }
  let v ←
    alloc.slice.Slice.to_vec
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      F) held { «end» := n }
  moulin_core.secret.SecretVec.extend_from_slice
    moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out s1

/-- [moulin_helped::tags::{moulin_helped::tags::Side<F, N>}::second]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.Side.second
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : tags.Side F N) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) self.held
  let s := alloc.vec.Vec.deref v
  let e ← tags.tag_key N moulin_corefieldScalarInst s
  let e1 ← tags.Side.at moulin_corefieldScalarInst self 0#usize
  let e2 ←
    moulin_majority.extension.Ext.Insts.CoreOpsArithSubExtExt.sub
      moulin_corefieldScalarInst e e1
  let s1 ← lift (Array.to_slice e2)
  let v1 ←
    alloc.slice.Slice.to_vec
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s1
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) self.held
  let s2 := alloc.vec.Vec.deref v2
  let s3 ← tags.elements moulin_corefieldScalarInst s2 N
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) s3
  let s4 := alloc.vec.Vec.deref v3
  let e3 ← tags.weighed moulin_corefieldScalarInst self.coin s4
  let e4 ← tags.Side.at moulin_corefieldScalarInst self 1#usize
  let e5 ←
    moulin_majority.extension.Ext.Insts.CoreOpsArithSubExtExt.sub
      moulin_corefieldScalarInst e3 e4
  let s5 ← lift (Array.to_slice e5)
  let out1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out s5
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) self.dealt
  let b ← alloc.vec.Vec.is_empty Global v4
  if b
  then ok out1
  else
    let s6 ← lift (Array.to_slice (Std.Array.empty F))
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) self.dealt
    let s7 := alloc.vec.Vec.deref v5
    let s8 ←
      moulin_majority.open.fit_sum moulin_corefieldScalarInst
        (moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement N
        moulin_corefieldScalarInst) self.coin s6 s7
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) s8
    let s9 := alloc.vec.Vec.deref v6
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out1 s9

/-- [moulin_helped::tags::{moulin_helped::tags::Side<F, N>}::points]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.Side.points
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : tags.Side F N) (step : Std.Usize)
  (opened : Slice F) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec F)) × (tags.Side F N))
  := do
  if step = 1#usize
  then
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) self.test
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) self.test
    let i := alloc.vec.Vec.len v1
    let i1 ← i - N
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F) v
        { start := i1 }
    let v2 ←
      alloc.slice.Slice.to_vec
        moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s
    let points ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v2
    ok (points, self)
  else
    if step = 2#usize
    then
      let e ←
        moulin_majority.extension.Ext.at N moulin_corefieldScalarInst opened
          0#usize
      let points ←
        tags.Side.second moulin_corefieldScalarInst { self with coin := e }
      let s ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst)
          (alloc.vec.Vec.new F)
      ok (points, { self with dealt := s, coin := e })
    else
      if step = 3#usize
      then
        let e ←
          moulin_majority.extension.Ext.at N moulin_corefieldScalarInst opened
            0#usize
        let e1 ←
          moulin_majority.extension.Ext.at N moulin_corefieldScalarInst opened
            1#usize
        let e2 ← tags.Side.third moulin_corefieldScalarInst self e e1
        let s ← lift (Array.to_slice e2)
        let v ←
          alloc.slice.Slice.to_vec
            moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s
        let points ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
        ok (points, self)
      else
        let e ←
          moulin_majority.extension.Ext.at N moulin_corefieldScalarInst opened
            0#usize
        let e1 ← tags.Side.at moulin_corefieldScalarInst self 3#usize
        let e2 ←
          moulin_majority.extension.Ext.Insts.CoreOpsArithMulExtExt.mul
            moulin_corefieldScalarInst e e1
        let e3 ← tags.Side.at moulin_corefieldScalarInst self 5#usize
        let e4 ←
          moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt.add
            moulin_corefieldScalarInst e2 e3
        let s := alloc.vec.Vec.deref self.sums
        let e5 ←
          moulin_majority.extension.Ext.at N moulin_corefieldScalarInst s
            1#usize
        let e6 ←
          moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt.add
            moulin_corefieldScalarInst e4 e5
        let s1 ← lift (Array.to_slice e6)
        let v ←
          alloc.slice.Slice.to_vec
            moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s1
        let points ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
        ok (points, self)

/-- [moulin_helped::tags::{moulin_helped::tags::TagTest}::entry]: loop body 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.TagTest.entry_loop.body
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x
    let i ← moulin_majority.suite.D * e
    let i1 ← e + 1#usize
    let i2 ← moulin_majority.suite.D * i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i, «end» := i2 }
    let s1 ←
      moulin_majority.channel.entry
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v1
    let out1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes out s2
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) y
    let i3 ← moulin_majority.suite.DQ * e
    let i4 ← e + 1#usize
    let i5 ← moulin_majority.suite.DQ * i4
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fq) v2 { start := i3, «end» := i5 }
    let s4 ←
      moulin_majority.channel.entry
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s3
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s4
    let s5 := alloc.vec.Vec.deref v3
    let out2 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes out1 s5
    ok (cont (iter1, out2))

/-- [moulin_helped::tags::{moulin_helped::tags::TagTest}::entry]: loop 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.TagTest.entry_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => tags.TagTest.entry_loop.body x y iter1 out1)
    (iter, out)

/-- [moulin_helped::tags::{moulin_helped::tags::TagTest}::entry]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.TagTest.entry
  (self : tags.TagTest) (p : Slice moulin_core.field.Fp)
  (q : Slice moulin_core.field.Fq) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) × tags.TagTest)
  := do
  let (x, s) ←
    tags.Side.points moulin_core.field.Fp.Insts.Moulin_coreFieldScalar 
      self.p self.step p
  let (y, s1) ←
    tags.Side.points moulin_core.field.Fq.Insts.Moulin_coreFieldScalar 
      self.q self.step q
  let out ← moulin_majority.channel.empty
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x
  let i := alloc.vec.Vec.len v
  let i1 ← i / moulin_majority.suite.D
  let out1 ← tags.TagTest.entry_loop { start := 0#usize, «end» := i1 } x y out
  ok (out1, { self with p := s, q := s1 })

/-- [moulin_helped::tags::{moulin_helped::tags::TagTest}::list]: loop body 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.TagTest.list_loop.body
  (iter : core.ops.range.Range Std.I32)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done form)
  | some _ =>
    let v ← moulin_core.pack.Vector.values moulin_majority.suite.D
    let v1 ← moulin_core.pack.Vector.values_q moulin_majority.suite.DQ
    let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
    let form1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone form s
    ok (cont (iter1, form1))

/-- [moulin_helped::tags::{moulin_helped::tags::TagTest}::list]: loop 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.TagTest.list_loop
  (iter : core.ops.range.Range Std.I32)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => tags.TagTest.list_loop.body iter1 form1)
    (iter, form)

/-- [moulin_helped::tags::{moulin_helped::tags::TagTest}::list]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.TagTest.list
  (self : tags.TagTest) (ch : moulin_majority.channel.Channel)
  (p : Slice moulin_core.field.Fp) (q : Slice moulin_core.field.Fq) :
  Result (((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × tags.TagTest)
  := do
  let i ← self.step + 1#usize
  let (places, _) ← tags.testers ch
  let «name» ←
    match i.val with
    | 1 =>
      do
      let s ←
        lift (Array.to_slice
          (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
      alloc.slice.Slice.to_vec core.clone.CloneU8 s
    | 2 =>
      do
      let s ←
        lift (Array.to_slice
          (Array.make 7#usize [
            116#u8, 97#u8, 103#u8, 32#u8, 107#u8, 101#u8, 121#u8
            ]))
      alloc.slice.Slice.to_vec core.clone.CloneU8 s
    | 3 =>
      do
      let s ←
        lift (Array.to_slice
          (Array.make 7#usize [
            116#u8, 97#u8, 103#u8, 32#u8, 103#u8, 97#u8, 112#u8
            ]))
      alloc.slice.Slice.to_vec core.clone.CloneU8 s
    | _ =>
      do
      let s ←
        lift (Array.to_slice
          (Array.make 8#usize [
            116#u8, 97#u8, 103#u8, 32#u8, 116#u8, 101#u8, 115#u8, 116#u8
            ]))
      alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let second ← if ch.group.new = 0#usize
               then ok 2#i32
               else ok 3#i32
  let i1 ← if i = 2#usize
           then ok second
           else ok 1#i32
  let form ←
    tags.TagTest.list_loop { start := 0#i32, «end» := i1 } (alloc.vec.Vec.new
      moulin_core.pack.Vector)
  let b ← moulin_majority.channel.Channel.is_party ch
  let (self1, points) ←
    if b
    then
      do
      let (points1, self2) ← tags.TagTest.entry { self with step := i } p q
      ok (self2, points1)
    else
      do
      let points1 ← moulin_majority.channel.empty
      ok ({ self with step := i }, points1)
  let s := alloc.vec.Vec.deref «name»
  let s1 := alloc.vec.Vec.deref places
  let s2 := alloc.vec.Vec.deref places
  let s3 := alloc.vec.Vec.deref form
  let f ←
    moulin_majority.wire.Field.new ch.group moulin_majority.wire.Route.Echo s
      s1 s2 s3
  let p1 ← moulin_majority.channel.single f points
  ok (p1, self1)

/-- [moulin_helped::tags::opened]: loop body 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.opened_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : moulin_majority.channel.Channel)
  (v : alloc.vec.Vec moulin_majority.wire.Field) (c : moulin_majority.wire.Cut)
  (c1 : moulin_majority.wire.Cut) (first : Std.Usize)
  (places : alloc.vec.Vec Std.Usize) (degree : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec F)
  (failed : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    Bool) ((alloc.vec.Vec F) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, failed))
  | some v1 =>
    let i ← 2#usize * v1
    let i1 ← i + first
    let s := alloc.vec.Vec.deref places
    let r ←
      moulin_majority.open.at_zero moulin_corefieldScalarInst ch.group
        { fields := v, common := c, «private» := c1 } 0#usize i1 s degree
    match r with
    | core.result.Result.Ok values =>
      let s1 := alloc.vec.Vec.deref values
      let all1 ←
        alloc.vec.Vec.extend_from_slice
          moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst all s1
      ok (cont (iter1, all1, failed))
    | core.result.Result.Err _ => ok (cont (iter1, all, true))

/-- [moulin_helped::tags::opened]: loop 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.opened_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (ch : moulin_majority.channel.Channel)
  (v : alloc.vec.Vec moulin_majority.wire.Field) (c : moulin_majority.wire.Cut)
  (c1 : moulin_majority.wire.Cut) (first : Std.Usize)
  (places : alloc.vec.Vec Std.Usize) (degree : Std.Usize)
  (all : alloc.vec.Vec F) (failed : Bool) :
  Result ((alloc.vec.Vec F) × Bool)
  := do
  loop
    (fun (iter1, all1, failed1) => tags.opened_loop.body
      moulin_corefieldScalarInst ch v c c1 first places degree iter1 all1
      failed1)
    (iter, all, failed)

/-- [moulin_helped::tags::opened]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.opened
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : moulin_majority.channel.Channel) (landed : moulin_majority.wire.Landed)
  (first : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec F) moulin_majority.Abort)
  := do
  let (places, degree) ← tags.testers ch
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_majority.wire.Field) landed.fields 0#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.pack.Vector)) f.entry 0#usize
  let i := alloc.vec.Vec.len v
  let i1 ← i / 2#usize
  let (all, failed) ←
    tags.opened_loop moulin_corefieldScalarInst
      { start := 0#usize, «end» := i1 } ch landed.fields landed.common
      landed.private first places degree (alloc.vec.Vec.new F) false
  if failed
  then ok (core.result.Result.Err moulin_majority.Abort.Inconsistent)
  else ok (core.result.Result.Ok all)

/-- [moulin_helped::tags::zeros]: loop body 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.zeros_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : Slice F) (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    if all
    then
      let t ← Slice.index_usize values k
      let t1 ← moulin_corefieldScalarInst.ZERO
      let all1 ← moulin_corefieldScalarInst.corecmpPartialEqInst.eq t t1
      ok (cont (iter1, all1))
    else ok (cont (iter1, false))

/-- [moulin_helped::tags::zeros]: loop 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.zeros_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => tags.zeros_loop.body moulin_corefieldScalarInst
      values iter1 all1)
    (iter, all)

/-- [moulin_helped::tags::zeros]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.zeros
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : Slice F) (n : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len values
  let i1 := Slice.len values
  tags.zeros_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i1 }
    values (i = n)

/-- [moulin_helped::tags::{moulin_helped::tags::TagTest}::step]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.TagTest.impl.step
  (self : tags.TagTest) (ch : moulin_majority.channel.Channel)
  (landed : moulin_majority.wire.Landed) :
  Result ((core.result.Result (Option ((alloc.vec.Vec
    moulin_majority.wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U8))))) moulin_majority.Abort) × tags.TagTest)
  := do
  let r ←
    tags.opened moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch landed
      0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      tags.opened moulin_core.field.Fq.Insts.Moulin_coreFieldScalar ch landed
        1#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if self.step < 4#usize
      then
        let s := alloc.vec.Vec.deref val
        let s1 := alloc.vec.Vec.deref val1
        let (p, self1) ← tags.TagTest.list self ch s s1
        ok (core.result.Result.Ok (some p), self1)
      else
        let s := alloc.vec.Vec.deref val
        let b ←
          tags.zeros moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
            moulin_majority.suite.D
        let b1 : Bool ←
          if b
          then
            let s1 := alloc.vec.Vec.deref val1
            tags.zeros moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s1
              moulin_majority.suite.DQ
          else ok false
        let r2 ← moulin_majority.require b1 moulin_majority.Abort.FalseRelation
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok none, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option ((alloc.vec.Vec moulin_majority.wire.Field) ×
              (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
              Std.U8))))) (core.convert.FromSame moulin_majority.Abort)
              residual
          ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option ((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
        (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::testing]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.testing
  (self : reshare.Reshare) (landed : moulin_majority.wire.Landed) :
  Result ((core.result.Result (moulin_majority.Step (Option
    moulin_majority.committee.Share)) moulin_majority.Abort) × reshare.Reshare)
  := do
  let (o, o1) := core.option.Option.take self.test
  match o with
  | none =>
    ok (core.result.Result.Err moulin_majority.Abort.OutOfTurn,
      { self with test := o1 })
  | some test =>
    let (r, test1) ← tags.TagTest.impl.step test self.ch landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none =>
        let old := alloc.vec.Vec.len self.ch.group.old
        let p ← tags.TagTest.held test1
        let pair_keys ← moulin_majority.channel.empty
        let (mod_p, mod_q) := p
        let b ← moulin_majority.channel.Channel.is_party self.ch
        let (pair_keys1, index) ←
          if b
          then
            do
            let v ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) self.ch.pair_keys
            let i ← moulin_majority.committee.KEY * old
            let s ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) v
                { start := i }
            let pair_keys2 ←
              moulin_core.secret.SecretVec.extend_from_slice
                U8.Insts.ZeroizeDefaultIsZeroes pair_keys s
            let index1 ←
              moulin_majority.group.Group.point self.ch.group self.ch.me
            ok (pair_keys2, index1)
          else ok (pair_keys, 0#u8)
        let s ←
          moulin_majority.committee.Shared.Insts.CoreCloneClone.clone
            { self.next with «name» := self.ch.view }
        let last ← tags.stored self.ch
        let (v, c) ← moulin_majority.channel.Channel.send self.ch last
        ok (core.result.Result.Ok (moulin_majority.Step.Done (some
          { «public» := s, index, mod_p, mod_q, pair_keys := pair_keys1 }) v),
          {
            self
              with
              ch := c,
              next := { self.next with «name» := self.ch.view },
              test := o1
          })
      | some message =>
        let (v, c) ← moulin_majority.channel.Channel.send self.ch message
        ok (core.result.Result.Ok (moulin_majority.Step.Send v),
          { self with ch := c, test := (some test1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.Step (Option moulin_majority.committee.Share))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r1, { self with test := o1 })

/-- [moulin_helped::tags::{moulin_helped::tags::TagTest}::start]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.TagTest.start
  (self : tags.TagTest) (ch : moulin_majority.channel.Channel) :
  Result (((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × tags.TagTest)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fp))
  let s1 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fq))
  tags.TagTest.list self ch s s1

/-- [moulin_helped::tags::{moulin_helped::tags::TagTest}::new]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.TagTest.new
  (held : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (test : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (sums : ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
  moulin_core.field.Fq)))
  (dealt : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))) :
  Result tags.TagTest
  := do
  let (s, s1) := held
  let (s2, s3) := test
  let (v, v1) := sums
  let (s4, s5) := dealt
  let e ←
    moulin_majority.extension.Ext.ZERO
      8#usize
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
  let e1 ←
    moulin_majority.extension.Ext.ZERO
      16#usize
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
  ok
    {
      p := { held := s, test := s2, sums := v, dealt := s4, coin := e },
      q := { held := s1, test := s3, sums := v1, dealt := s5, coin := e1 },
      step := 0#usize
    }

/-- [moulin_helped::reshare::parts]: loop body 0:
    Source: 'moulin/helped/src/reshare.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.reshare.parts_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (dealt : Slice F) (sums : Slice F) (iter : core.ops.range.Range Std.Usize)
  (held : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some k =>
    let t ← Slice.index_usize dealt k
    let t1 ← Slice.index_usize sums k
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let held1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst held t2
    ok (cont (iter1, held1))

/-- [moulin_helped::reshare::parts]: loop 0:
    Source: 'moulin/helped/src/reshare.rs' -/
@[rust_loop]
def _root_.moulin_helped.reshare.parts_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (dealt : Slice F) (sums : Slice F)
  (held : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, held1) => reshare.parts_loop.body moulin_corefieldScalarInst
      dealt sums iter1 held1)
    (iter, held)

/-- [moulin_helped::reshare::parts]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.parts
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (dealt : Slice F) (sums : Slice F) (d : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec F)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F)) × (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let i := Slice.len sums
  let v := alloc.vec.Vec.with_capacity F i
  let held ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i1 := Slice.len sums
  let held1 ←
    reshare.parts_loop moulin_corefieldScalarInst
      { start := 0#usize, «end» := i1 } dealt sums held
  let i2 := Slice.len sums
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice F) dealt { start := i2 }
  let v1 ←
    alloc.slice.Slice.to_vec
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v1
  let i3 := Slice.len dealt
  let i4 ← i3 - d
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      F) dealt { «end» := i4 }
  let v2 ←
    alloc.slice.Slice.to_vec
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s2
  let s3 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v2
  ok (held1, s1, s3)

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::start_test]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.start_test
  (self : reshare.Reshare) (landed : moulin_majority.wire.Landed) :
  Result (((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × reshare.Reshare)
  := do
  let v ←
    moulin_majority.wire.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 1#usize 0#usize
  let v1 ←
    moulin_majority.wire.Landed.values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar landed 1#usize 1#usize
  let party ← moulin_majority.channel.Channel.is_party self.ch
  let test ←
    if party
    then
      do
      let (s, s1) := self.held
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
      let s2 := alloc.vec.Vec.deref v2
      let v3 ←
        moulin_majority.wire.Landed.values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
          0#usize
      let s3 := alloc.vec.Vec.deref v3
      let (p, test1, dealt) ←
        reshare.parts moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2 s3
          moulin_majority.suite.D
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
      let s4 := alloc.vec.Vec.deref v4
      let v5 ←
        moulin_majority.wire.Landed.values
          moulin_core.field.Fq.Insts.Moulin_coreFieldScalar landed 0#usize
          1#usize
      let s5 := alloc.vec.Vec.deref v5
      let (q, test_q, dealt_q) ←
        reshare.parts moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s4 s5
          moulin_majority.suite.DQ
      tags.TagTest.new (p, q) (test1, test_q) (v, v1) (dealt, dealt_q)
    else
      do
      let p ← moulin_majority.deal.none
      let p1 ← moulin_majority.deal.none
      let p2 ← moulin_majority.deal.none
      tags.TagTest.new p p1 (v, v1) p2
  let (first, test1) ← tags.TagTest.start test self.ch
  let p ← moulin_majority.deal.none
  ok (first, { self with held := p, test := (some test1) })

/-- [moulin_helped::tags::triples]: loop body 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.triples_loop.body
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (test : Slice F)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← 3#usize * k
    let a ←
      moulin_majority.extension.Ext.at N moulin_corefieldScalarInst test i
    let i1 ← 3#usize * k
    let i2 ← i1 + 1#usize
    let b ←
      moulin_majority.extension.Ext.at N moulin_corefieldScalarInst test i2
    let e ←
      moulin_majority.extension.Ext.Insts.CoreOpsArithMulExtExt.mul
        moulin_corefieldScalarInst a b
    let i3 ← 3#usize * k
    let i4 ← i3 + 2#usize
    let e1 ←
      moulin_majority.extension.Ext.at N moulin_corefieldScalarInst test i4
    let e2 ←
      moulin_majority.extension.Ext.Insts.CoreOpsArithSubExtExt.sub
        moulin_corefieldScalarInst e e1
    let s ← lift (Array.to_slice e2)
    let out1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out s
    ok (cont (iter1, out1))

/-- [moulin_helped::tags::triples]: loop 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.triples_loop
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.Usize)
  (test : Slice F) (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => tags.triples_loop.body N moulin_corefieldScalarInst
      test iter1 out1)
    (iter, out)

/-- [moulin_helped::tags::triples]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.triples
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (test : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new
      F)
  tags.triples_loop N moulin_corefieldScalarInst
    { start := 0#usize, «end» := 2#usize } test out

/-- [moulin_helped::reshare::new_term]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.new_term
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (ch : moulin_majority.channel.Channel)
  (test : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let news ← moulin_majority.group.Group.news ch.group
  let out ← tags.triples N moulin_corefieldScalarInst test
  let i ← 2#usize * ch.group.new_f
  let i1 ← i + 1#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) news { «end» := i1 }
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s2 ← deposit.weigh moulin_corefieldScalarInst ch.group s ch.me s1
  let s3 := alloc.vec.Vec.deref news
  let v1 := deref_mut_back1 s2
  let out1 := deref_mut_back v1
  let (v2, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out1
  let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v2)
  let s5 ←
    moulin_majority.channel.Channel.pad moulin_corefieldScalarInst ch (Rust.toStr
      "") 0#usize s3 s4
  let v3 := deref_mut_back3 s5
  let out2 := deref_mut_back2 v3
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out2
  let s6 := alloc.vec.Vec.deref v4
  moulin_majority.channel.entry moulin_corefieldScalarInst s6

/-- [moulin_helped::reshare::DEAL]
    Source: 'moulin/helped/src/reshare.rs' -/
@[global_simps, irreducible]
def _root_.moulin_helped.reshare.DEAL : Result moulin_majority.deal.Deal := do
  let a ← tags.HELD
  let i ← Array.index_usize a 0#usize
  let i1 ← 8#usize * moulin_majority.suite.D
  let i2 ← i + i1
  let a1 ← tags.HELD
  let i3 ← Array.index_usize a1 1#usize
  let i4 ← 8#usize * moulin_majority.suite.DQ
  let i5 ← i3 + i4
  ok { kept := true, counts := (Array.make 2#usize [ i2, i5 ]) }

/-- [moulin_helped::reshare::old_term]: loop body 0:
    Source: 'moulin/helped/src/reshare.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.reshare.old_term_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (held : Slice F) (part : moulin_core.secret.Secret (alloc.vec.Vec F))
  (weight : F) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let t ← Slice.index_usize held k
    let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul weight t
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) part
    let t2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v k
    let t3 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub t1 t2
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out t3
    ok (cont (iter1, out1))

/-- [moulin_helped::reshare::old_term]: loop 0:
    Source: 'moulin/helped/src/reshare.rs' -/
@[rust_loop]
def _root_.moulin_helped.reshare.old_term_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (held : Slice F)
  (part : moulin_core.secret.Secret (alloc.vec.Vec F))
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) (weight : F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => reshare.old_term_loop.body moulin_corefieldScalarInst
      held part weight iter1 out1)
    (iter, out)

/-- [moulin_helped::reshare::old_term]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.old_term
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : moulin_majority.channel.Channel) (held : Slice F) (own : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let olds ← moulin_majority.group.Group.olds ch.group
  let d ← reshare.DEAL
  let part ← moulin_majority.deal.Deal.part moulin_corefieldScalarInst d ch own
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new
      F)
  let s := alloc.vec.Vec.deref olds
  let weight ←
    moulin_majority.group.Group.weight moulin_corefieldScalarInst ch.group s
      ch.me
  let i := Slice.len held
  let out1 ←
    reshare.old_term_loop moulin_corefieldScalarInst
      { start := 0#usize, «end» := i } held part out weight
  let s1 := alloc.vec.Vec.deref olds
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s3 ←
    moulin_majority.channel.Channel.pad moulin_corefieldScalarInst ch (Rust.toStr
      "") 0#usize s1 s2
  let v1 := deref_mut_back1 s3
  let out2 := deref_mut_back v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out2
  let s4 := alloc.vec.Vec.deref v2
  moulin_majority.channel.entry moulin_corefieldScalarInst s4

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::sums]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.sums
  (self : reshare.Reshare) :
  Result ((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let olds ← moulin_majority.group.Group.olds self.ch.group
  let news ← moulin_majority.group.Group.news self.ch.group
  let old ← moulin_majority.channel.empty
  let new ← moulin_majority.channel.empty
  let s := alloc.vec.Vec.deref olds
  let b ← moulin_majority.channel.Channel.among self.ch s
  let (old1, new1) ←
    if b
    then
      do
      let (s1, s2) := self.held
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
      let s3 := alloc.vec.Vec.deref v
      let (s4, s5) := self.own
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
      let s6 := alloc.vec.Vec.deref v1
      let old2 ←
        reshare.old_term moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
          self.ch s3 s6
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
      let s7 := alloc.vec.Vec.deref v2
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s5
      let s8 := alloc.vec.Vec.deref v3
      let s9 ←
        reshare.old_term moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
          self.ch s7 s8
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) s9
      let s10 := alloc.vec.Vec.deref v4
      let old3 ←
        moulin_core.secret.SecretVec.extend_from_slice
          U8.Insts.ZeroizeDefaultIsZeroes old2 s10
      ok (old3, new)
    else
      do
      let b1 ← moulin_majority.channel.Channel.is_party self.ch
      let s1 ←
        if b1
        then
          do
          let (s2, s3) := self.held
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
          let a ← tags.HELD
          let i ← Array.index_usize a 0#usize
          let s4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              moulin_core.field.Fp) v { start := i }
          let new2 ←
            reshare.new_term 8#usize
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self.ch s4
          let v1 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s3
          let a1 ← tags.HELD
          let i1 ← Array.index_usize a1 1#usize
          let s5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              moulin_core.field.Fq) v1 { start := i1 }
          let s6 ←
            reshare.new_term 16#usize
              moulin_core.field.Fq.Insts.Moulin_coreFieldScalar self.ch s5
          let v2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              U8.Insts.ZeroizeDefaultIsZeroes) s6
          let s7 := alloc.vec.Vec.deref v2
          moulin_core.secret.SecretVec.extend_from_slice
            U8.Insts.ZeroizeDefaultIsZeroes new2 s7
        else ok new
      ok (old, s1)
  let a ← tags.HELD
  let i ← Array.index_usize a 0#usize
  let v ← moulin_core.pack.Vector.values i
  let a1 ← tags.HELD
  let i1 ← Array.index_usize a1 1#usize
  let v1 ← moulin_core.pack.Vector.values_q i1
  let s1 := alloc.vec.Vec.deref olds
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  let f ←
    moulin_majority.wire.Field.plain self.ch.group
      moulin_majority.wire.Route.Sum s1 s2
  let (fields, entries) ← moulin_majority.channel.single f old1
  let s3 := alloc.vec.Vec.deref news
  let i2 ← 2#usize * moulin_majority.suite.D
  let v2 ← moulin_core.pack.Vector.values i2
  let i3 ← 2#usize * moulin_majority.suite.DQ
  let v3 ← moulin_core.pack.Vector.values_q i3
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ v2, v3 ]))
  let f1 ←
    moulin_majority.wire.Field.plain self.ch.group
      moulin_majority.wire.Route.Sum s3 s4
  let fields1 ← alloc.vec.Vec.push fields f1
  let entries1 ← alloc.vec.Vec.push entries new1
  ok (fields1, entries1)

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::forget]: loop body 0:
    Source: 'moulin/helped/src/reshare.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.reshare.Reshare.forget_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some k =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        k
    let v1 := index_mut_back 0#u8
    let s1 := deref_mut_back v1
    ok (cont (iter1, s1))

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::forget]: loop 0:
    Source: 'moulin/helped/src/reshare.rs' -/
@[rust_loop]
def _root_.moulin_helped.reshare.Reshare.forget_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, s1) => reshare.Reshare.forget_loop.body iter1 s1)
    (iter, s)

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::forget]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.forget
  (self : reshare.Reshare) : Result reshare.Reshare := do
  let old := alloc.vec.Vec.len self.ch.group.old
  let places ←
    if self.ch.me < old
    then moulin_majority.group.Group.size self.ch.group
    else ok old
  let b ← moulin_majority.channel.Channel.is_party self.ch
  let i ← if b
          then moulin_majority.committee.KEY * places
          else ok 0#usize
  let s ←
    reshare.Reshare.forget_loop { start := 0#usize, «end» := i }
      self.ch.pair_keys
  ok { self with ch := { self.ch with pair_keys := s } }

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::round]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.round
  (self : reshare.Reshare) (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.Step (Option
    moulin_majority.committee.Share)) moulin_majority.Abort) × reshare.Reshare)
  := do
  if self.ch.round = 1#usize
  then
    let (r, c) ←
      moulin_majority.channel.Channel.open self.ch self.task incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← moulin_majority.group.Group.olds c.group
      let s := alloc.vec.Vec.deref v
      let old ← moulin_majority.channel.Channel.among c s
      match c.round.val with
      | 2 =>
        let (g, g1) ←
          core.mem.take moulin_majority.pairs.Greeting.Insts.CoreDefaultDefault
            self.greeting
        let (r1, c1) ← moulin_majority.pairs.Greeting.finish g c self.task val
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let d ← reshare.DEAL
          let (own, sent) ← moulin_majority.deal.Deal.send d c1
          let d1 ← reshare.DEAL
          let f ← moulin_majority.deal.Deal.field d1 c1.group
          let message ← moulin_majority.channel.single f sent
          let (bytes, c2) ← moulin_majority.channel.Channel.send c1 message
          let (c3, leaves) ←
            if old
            then ok (c2, decide (c2.round = 4#usize))
            else ok (c2, false)
          let self1 ←
            if c3.round = 4#usize
            then
              if self.task.sealed
              then ok { self with ch := c3, greeting := g1, own }
              else
                reshare.Reshare.forget
                  { self with ch := c3, greeting := g1, own }
            else ok { self with ch := c3, greeting := g1, own }
          if leaves
          then
            let c4 ← moulin_majority.channel.Channel.close self1.ch
            let p ← moulin_majority.deal.none
            let p1 ← moulin_majority.deal.none
            ok (core.result.Result.Ok (moulin_majority.Step.Done none bytes),
              { self1 with ch := c4, own := p1, held := p })
          else
            ok (core.result.Result.Ok (moulin_majority.Step.Send bytes), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (moulin_majority.Step (Option moulin_majority.committee.Share))
              (core.convert.FromSame moulin_majority.Abort) residual
          ok (r2, { self with ch := c1, greeting := g1 })
      | 3 =>
        let p ←
          if old
          then ok self.held
          else
            do
            let d ← reshare.DEAL
            moulin_majority.deal.Deal.take d c self.own val 0#usize
        let c1 ← moulin_majority.channel.Channel.erase_session_keys c
        let i ← moulin_majority.group.Group.size c1.group
        let all ← moulin_majority.group.span 0#usize i
        let s1 ←
          lift (Array.to_slice
            (Array.make 5#usize [ 100#u8, 101#u8, 97#u8, 108#u8, 116#u8 ]))
        let s2 := alloc.vec.Vec.deref all
        let s3 := alloc.vec.Vec.deref all
        let s4 ←
          lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
        let f ←
          moulin_majority.wire.Field.new c1.group
            moulin_majority.wire.Route.Echo s1 s2 s3 s4
        let s5 ← moulin_majority.channel.empty
        let message ← moulin_majority.channel.single f s5
        let (bytes, c2) ← moulin_majority.channel.Channel.send c1 message
        let (c3, leaves) ←
          if old
          then ok (c2, decide (c2.round = 4#usize))
          else ok (c2, false)
        let self1 ←
          if c3.round = 4#usize
          then
            if self.task.sealed
            then ok { self with ch := c3, held := p }
            else reshare.Reshare.forget { self with ch := c3, held := p }
          else ok { self with ch := c3, held := p }
        if leaves
        then
          let c4 ← moulin_majority.channel.Channel.close self1.ch
          let p1 ← moulin_majority.deal.none
          let p2 ← moulin_majority.deal.none
          ok (core.result.Result.Ok (moulin_majority.Step.Done none bytes),
            { self1 with ch := c4, own := p2, held := p1 })
        else
          ok (core.result.Result.Ok (moulin_majority.Step.Send bytes), self1)
      | 4 =>
        let message ← reshare.Reshare.sums { self with ch := c }
        let (bytes, c1) ← moulin_majority.channel.Channel.send c message
        let (c2, leaves) ←
          if old
          then ok (c1, decide (c1.round = 4#usize))
          else ok (c1, false)
        let self1 ←
          if c2.round = 4#usize
          then
            if self.task.sealed
            then ok { self with ch := c2 }
            else reshare.Reshare.forget { self with ch := c2 }
          else ok { self with ch := c2 }
        if leaves
        then
          let c3 ← moulin_majority.channel.Channel.close self1.ch
          let p ← moulin_majority.deal.none
          let p1 ← moulin_majority.deal.none
          ok (core.result.Result.Ok (moulin_majority.Step.Done none bytes),
            { self1 with ch := c3, own := p1, held := p })
        else
          ok (core.result.Result.Ok (moulin_majority.Step.Send bytes), self1)
      | 5 =>
        let (message, self1) ←
          reshare.Reshare.start_test { self with ch := c } val
        let (bytes, c1) ← moulin_majority.channel.Channel.send self1.ch message
        let (c2, leaves) ←
          if old
          then ok (c1, decide (c1.round = 4#usize))
          else ok (c1, false)
        let self2 ←
          if c2.round = 4#usize
          then
            if self1.task.sealed
            then ok { self1 with ch := c2 }
            else reshare.Reshare.forget { self1 with ch := c2 }
          else ok { self1 with ch := c2 }
        if leaves
        then
          let c3 ← moulin_majority.channel.Channel.close self2.ch
          let p ← moulin_majority.deal.none
          let p1 ← moulin_majority.deal.none
          ok (core.result.Result.Ok (moulin_majority.Step.Done none bytes),
            { self2 with ch := c3, own := p1, held := p })
        else
          ok (core.result.Result.Ok (moulin_majority.Step.Send bytes), self2)
      | _ => reshare.Reshare.testing { self with ch := c } val
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.Step (Option moulin_majority.committee.Share))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r1, { self with ch := c })
  else
    let (r, c) ← moulin_majority.channel.Channel.take self.ch incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← moulin_majority.group.Group.olds c.group
      let s := alloc.vec.Vec.deref v
      let old ← moulin_majority.channel.Channel.among c s
      match c.round.val with
      | 2 =>
        let (g, g1) ←
          core.mem.take moulin_majority.pairs.Greeting.Insts.CoreDefaultDefault
            self.greeting
        let (r1, c1) ← moulin_majority.pairs.Greeting.finish g c self.task val
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let d ← reshare.DEAL
          let (own, sent) ← moulin_majority.deal.Deal.send d c1
          let d1 ← reshare.DEAL
          let f ← moulin_majority.deal.Deal.field d1 c1.group
          let message ← moulin_majority.channel.single f sent
          let (bytes, c2) ← moulin_majority.channel.Channel.send c1 message
          let (c3, leaves) ←
            if old
            then ok (c2, decide (c2.round = 4#usize))
            else ok (c2, false)
          let self1 ←
            if c3.round = 4#usize
            then
              if self.task.sealed
              then ok { self with ch := c3, greeting := g1, own }
              else
                reshare.Reshare.forget
                  { self with ch := c3, greeting := g1, own }
            else ok { self with ch := c3, greeting := g1, own }
          if leaves
          then
            let c4 ← moulin_majority.channel.Channel.close self1.ch
            let p ← moulin_majority.deal.none
            let p1 ← moulin_majority.deal.none
            ok (core.result.Result.Ok (moulin_majority.Step.Done none bytes),
              { self1 with ch := c4, own := p1, held := p })
          else
            ok (core.result.Result.Ok (moulin_majority.Step.Send bytes), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (moulin_majority.Step (Option moulin_majority.committee.Share))
              (core.convert.FromSame moulin_majority.Abort) residual
          ok (r2, { self with ch := c1, greeting := g1 })
      | 3 =>
        let p ←
          if old
          then ok self.held
          else
            do
            let d ← reshare.DEAL
            moulin_majority.deal.Deal.take d c self.own val 0#usize
        let c1 ← moulin_majority.channel.Channel.erase_session_keys c
        let i ← moulin_majority.group.Group.size c1.group
        let all ← moulin_majority.group.span 0#usize i
        let s1 ←
          lift (Array.to_slice
            (Array.make 5#usize [ 100#u8, 101#u8, 97#u8, 108#u8, 116#u8 ]))
        let s2 := alloc.vec.Vec.deref all
        let s3 := alloc.vec.Vec.deref all
        let s4 ←
          lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
        let f ←
          moulin_majority.wire.Field.new c1.group
            moulin_majority.wire.Route.Echo s1 s2 s3 s4
        let s5 ← moulin_majority.channel.empty
        let message ← moulin_majority.channel.single f s5
        let (bytes, c2) ← moulin_majority.channel.Channel.send c1 message
        let (c3, leaves) ←
          if old
          then ok (c2, decide (c2.round = 4#usize))
          else ok (c2, false)
        let self1 ←
          if c3.round = 4#usize
          then
            if self.task.sealed
            then ok { self with ch := c3, held := p }
            else reshare.Reshare.forget { self with ch := c3, held := p }
          else ok { self with ch := c3, held := p }
        if leaves
        then
          let c4 ← moulin_majority.channel.Channel.close self1.ch
          let p1 ← moulin_majority.deal.none
          let p2 ← moulin_majority.deal.none
          ok (core.result.Result.Ok (moulin_majority.Step.Done none bytes),
            { self1 with ch := c4, own := p2, held := p1 })
        else
          ok (core.result.Result.Ok (moulin_majority.Step.Send bytes), self1)
      | 4 =>
        let message ← reshare.Reshare.sums { self with ch := c }
        let (bytes, c1) ← moulin_majority.channel.Channel.send c message
        let (c2, leaves) ←
          if old
          then ok (c1, decide (c1.round = 4#usize))
          else ok (c1, false)
        let self1 ←
          if c2.round = 4#usize
          then
            if self.task.sealed
            then ok { self with ch := c2 }
            else reshare.Reshare.forget { self with ch := c2 }
          else ok { self with ch := c2 }
        if leaves
        then
          let c3 ← moulin_majority.channel.Channel.close self1.ch
          let p ← moulin_majority.deal.none
          let p1 ← moulin_majority.deal.none
          ok (core.result.Result.Ok (moulin_majority.Step.Done none bytes),
            { self1 with ch := c3, own := p1, held := p })
        else
          ok (core.result.Result.Ok (moulin_majority.Step.Send bytes), self1)
      | 5 =>
        let (message, self1) ←
          reshare.Reshare.start_test { self with ch := c } val
        let (bytes, c1) ← moulin_majority.channel.Channel.send self1.ch message
        let (c2, leaves) ←
          if old
          then ok (c1, decide (c1.round = 4#usize))
          else ok (c1, false)
        let self2 ←
          if c2.round = 4#usize
          then
            if self1.task.sealed
            then ok { self1 with ch := c2 }
            else reshare.Reshare.forget { self1 with ch := c2 }
          else ok { self1 with ch := c2 }
        if leaves
        then
          let c3 ← moulin_majority.channel.Channel.close self2.ch
          let p ← moulin_majority.deal.none
          let p1 ← moulin_majority.deal.none
          ok (core.result.Result.Ok (moulin_majority.Step.Done none bytes),
            { self2 with ch := c3, own := p1, held := p })
        else
          ok (core.result.Result.Ok (moulin_majority.Step.Send bytes), self2)
      | _ => reshare.Reshare.testing { self with ch := c } val
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.Step (Option moulin_majority.committee.Share))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r1, { self with ch := c })

/-- [moulin_helped::tags::tag_products]: loop body 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.tag_products_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (held : Slice F) (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v k
    let i ← first + k
    let t1 ← Slice.index_usize held i
    let t2 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub t t1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) v1 k
    let v2 := index_mut_back t2
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [moulin_helped::tags::tag_products]: loop 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.tag_products_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (held : Slice F)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) (first : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => tags.tag_products_loop.body
      moulin_corefieldScalarInst held first iter1 out1)
    (iter, out)

/-- [moulin_helped::tags::tag_products]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.tag_products
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (held : Slice F) (test : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let s ← tags.elements moulin_corefieldScalarInst held N
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) s
  let s1 := alloc.vec.Vec.deref v
  let e ← tags.tag_key N moulin_corefieldScalarInst held
  let out ←
    tags.times_each moulin_corefieldScalarInst
      (moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement N
      moulin_corefieldScalarInst) s1 e
  let i ← tags.key_part held N
  let i1 ← 2#usize * N
  let first ← i + i1
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) out
  let i2 := alloc.vec.Vec.len v1
  let out1 ←
    tags.tag_products_loop moulin_corefieldScalarInst
      { start := 0#usize, «end» := i2 } held out first
  let s2 ← tags.triples N moulin_corefieldScalarInst test
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) s2
  let s3 := alloc.vec.Vec.deref v2
  moulin_core.secret.SecretVec.extend_from_slice
    moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out1 s3

/-- [moulin_helped::tags::shift]: loop body 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.shift_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  («by» : Slice F) (iter : core.ops.range.Range Std.Usize) (held : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some k =>
    let t ← Slice.index_usize held k
    let t1 ← Slice.index_usize «by» k
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let s ← Slice.update held k t2
    ok (cont (iter1, s))

/-- [moulin_helped::tags::shift]: loop 0:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.shift_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (held : Slice F) («by» : Slice F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, held1) => tags.shift_loop0.body moulin_corefieldScalarInst
      «by» iter1 held1)
    (iter, held)

/-- [moulin_helped::tags::shift]: loop body 1:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.tags.shift_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (gain : moulin_core.secret.Secret (alloc.vec.Vec F)) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (held : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some k =>
    let i ← first + k
    let t ← Slice.index_usize held i
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) gain
    let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v k
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let i1 ← first + k
    let s ← Slice.update held i1 t2
    ok (cont (iter1, s))

/-- [moulin_helped::tags::shift]: loop 1:
    Source: 'moulin/helped/src/tags.rs' -/
@[rust_loop]
def _root_.moulin_helped.tags.shift_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (held : Slice F)
  (gain : moulin_core.secret.Secret (alloc.vec.Vec F)) (first : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, held1) => tags.shift_loop1.body moulin_corefieldScalarInst
      gain first iter1 held1)
    (iter, held)

/-- [moulin_helped::tags::shift]:
    Source: 'moulin/helped/src/tags.rs' -/
def _root_.moulin_helped.tags.shift
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (held : Slice F) («by» : Slice F) :
  Result (Slice F)
  := do
  let t ← moulin_corefieldScalarInst.ZERO
  let row ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t N
  let row1 ←
    alloc.vec.Vec.extend_from_slice
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst row «by»
  let s := alloc.vec.Vec.deref row1
  let e ← tags.tag_key N moulin_corefieldScalarInst held
  let gain ←
    tags.times_each moulin_corefieldScalarInst
      (moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement N
      moulin_corefieldScalarInst) s e
  let i := Slice.len «by»
  let i1 ← 2#usize * N
  let first ← i + i1
  let i2 := Slice.len «by»
  let held1 ←
    tags.shift_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := i2 } held «by»
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) gain
  let i3 := alloc.vec.Vec.len v
  tags.shift_loop1 moulin_corefieldScalarInst { start := 0#usize, «end» := i3 }
    held1 gain first

/-- [moulin_helped::keygen::joined]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.joined
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (key : Slice F) (extra : Slice F) (held : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec F)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F)))
  := do
  let v ←
    alloc.slice.Slice.to_vec
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst key
  let all ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i := Slice.len key
  let i1 ← held - i
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      F) extra { «end» := i1 }
  let all1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst all s
  let i2 := Slice.len key
  let i3 ← held - i2
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice F) extra { start := i3 }
  let v1 ←
    alloc.slice.Slice.to_vec
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s1
  let s2 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v1
  ok (all1, s2)

/-- [moulin_helped::keygen::{moulin_helped::keygen::KeyGen}::untagged]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.KeyGen.untagged
  (self : keygen.KeyGen) :
  Result (((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))) ×
    ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  := do
  let (s, s1) ← moulin_majority.keygen.KeyGen.held self.inner
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s2 := alloc.vec.Vec.deref v
  let (s3, s4) := self.inner.extra
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
  let s5 := alloc.vec.Vec.deref v1
  let a ← tags.HELD
  let i ← Array.index_usize a 0#usize
  let (p, test) ←
    keygen.joined moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2 s5 i
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
  let s6 := alloc.vec.Vec.deref v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s4
  let s7 := alloc.vec.Vec.deref v3
  let a1 ← tags.HELD
  let i1 ← Array.index_usize a1 1#usize
  let (q, test_q) ←
    keygen.joined moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s6 s7 i1
  ok ((p, q), (test, test_q))

/-- [moulin_helped::keygen::public_of]: loop body 0:
    Source: 'moulin/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.keygen.public_of_loop.body
  (p : Slice moulin_core.field.Fp) (q : Slice moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  («public» : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «public»)
  | some k =>
    let f ← Slice.index_usize p k
    let f1 ← moulin_majority.keygen.narrow f
    let f2 ← Slice.index_usize q k
    let f3 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f1 f2
    let public1 ← alloc.vec.Vec.push «public» f3
    ok (cont (iter1, public1))

/-- [moulin_helped::keygen::public_of]: loop 0:
    Source: 'moulin/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_helped.keygen.public_of_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice moulin_core.field.Fp)
  (q : Slice moulin_core.field.Fq)
  («public» : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, public1) => keygen.public_of_loop.body p q iter1 public1)
    (iter, «public»)

/-- [moulin_helped::keygen::public_of]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.public_of
  (p : Slice moulin_core.field.Fp) (q : Slice moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  let i ← moulin_core.fips.LEN_L
  keygen.public_of_loop { start := 0#usize, «end» := i } p q (alloc.vec.Vec.new
    moulin_core.field.Fq)

/-- [moulin_helped::keygen::unmask]: loop body 0:
    Source: 'moulin/helped/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.keygen.unmask_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (opened : Slice F) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (held : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some k =>
    let i ← first + k
    let t ← Slice.index_usize held i
    let t1 ← Slice.index_usize opened k
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let i1 ← first + k
    let s ← Slice.update held i1 t2
    ok (cont (iter1, s))

/-- [moulin_helped::keygen::unmask]: loop 0:
    Source: 'moulin/helped/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_helped.keygen.unmask_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (held : Slice F) (opened : Slice F)
  (first : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, held1) => keygen.unmask_loop.body moulin_corefieldScalarInst
      opened first iter1 held1)
    (iter, held)

/-- [moulin_helped::keygen::unmask]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.unmask
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (held : Slice F) (opened : Slice F) :
  Result (Slice F)
  := do
  let i := Slice.len held
  let i1 := Slice.len opened
  let first ← i - i1
  let i2 := Slice.len opened
  keygen.unmask_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i2 } held opened first

/-- [moulin_helped::keygen::{moulin_helped::keygen::KeyGen}::test]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.KeyGen.test
  (self : keygen.KeyGen) : Result (tags.TagTest × keygen.KeyGen) := do
  let (p, q) := self.inner.sums
  let i ← moulin_majority.key.WIDE
  let i1 ← i + moulin_majority.committee.SHARE
  let tags1 ← i1 + moulin_majority.suite.D
  let i2 ← moulin_majority.key.WIDE
  let i3 ← moulin_core.fips.LEN_L
  let i4 ← i2 + i3
  let tags_q ← i4 + moulin_majority.suite.DQ
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) p { start := tags1 }
  let v ← alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fq) q { start := tags_q }
  let v1 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s1
  let b ← moulin_majority.channel.Channel.is_party self.inner.ch
  if b
  then
    let (held, test) ← keygen.KeyGen.untagged self
    let s2 := alloc.vec.Vec.deref p
    let s3 := alloc.vec.Vec.deref q
    let «public» ← keygen.public_of s2 s3
    let (s4, s5) := held
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
    let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let i5 ← moulin_majority.key.WIDE
    let s7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) p { start := i5, «end» := tags1 }
    let s8 ←
      keygen.unmask moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s6 s7
    let (v3, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s5
    let (s9, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
    let i6 ← moulin_majority.key.WIDE
    let s10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fq) q { start := i6, «end» := tags_q }
    let s11 ←
      keygen.unmask moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s9 s10
    let v4 := deref_mut_back3 s11
    let s12 := deref_mut_back2 v4
    let (v5, deref_mut_back4) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s12
    let (s13, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v5)
    let s14 := alloc.vec.Vec.deref «public»
    let s15 ←
      tags.shift 16#usize moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s13
        s14
    let p1 ← moulin_majority.deal.none
    let kg ←
      moulin_majority.keygen.KeyGen.forget { self.inner with extra := p1 }
    let v6 := deref_mut_back1 s8
    let s16 := deref_mut_back v6
    let v7 := deref_mut_back5 s15
    let s17 := deref_mut_back4 v7
    let p2 ← moulin_majority.deal.none
    let tt ← tags.TagTest.new (s16, s17) test (v, v1) p2
    ok (tt, { self with inner := kg })
  else
    let p1 ← moulin_majority.deal.none
    let p2 ← moulin_majority.deal.none
    let p3 ← moulin_majority.deal.none
    let tt ← tags.TagTest.new p1 p2 (v, v1) p3
    ok (tt, self)

/-- [moulin_helped::keygen::COMMIT]
    Source: 'moulin/helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.moulin_helped.keygen.COMMIT : Std.Usize := 23#usize

/-- [moulin_helped::keygen::{moulin_helped::keygen::KeyGen}::early]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.KeyGen.early
  (self : keygen.KeyGen) (incoming : Slice Std.U8)
  (seed : Array Std.U8 64#usize) :
  Result ((core.result.Result (moulin_majority.Step
    moulin_majority.committee.Share) moulin_majority.Abort) × keygen.KeyGen)
  := do
  let p ←
    if self.inner.ch.round = keygen.COMMIT
    then
      do
      let b ← moulin_majority.channel.Channel.is_party self.inner.ch
      if b
      then
        let ((s, s1), test) ← keygen.KeyGen.untagged self
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
        let s2 := alloc.vec.Vec.deref v
        let (s3, s4) := test
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
        let s5 := alloc.vec.Vec.deref v1
        let s6 ←
          tags.tag_products 8#usize
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2 s5
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
        let s7 := alloc.vec.Vec.deref v2
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s4
        let s8 := alloc.vec.Vec.deref v3
        let s9 ←
          tags.tag_products 16#usize
            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s7 s8
        ok (s6, s9)
      else ok self.inner.more
    else ok self.inner.more
  let (step, kg) ←
    moulin_majority.keygen.KeyGen.round { self.inner with more := p } incoming
      seed
  let p1 ← moulin_majority.deal.none
  let cf ← core.result.Result.Insts.CoreOpsTry.branch step
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | moulin_majority.Step.Send _ =>
      ok (core.result.Result.Ok val,
        { self with inner := { kg with more := p1 } })
    | moulin_majority.Step.Done share unsent =>
      let s ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) unsent
      core.mem.drop s
      let (test, self1) ←
        keygen.KeyGen.test { self with inner := { kg with more := p1 } }
      let (first, test1) ← tags.TagTest.start test self1.inner.ch
      let (v, c) ← moulin_majority.channel.Channel.send self1.inner.ch first
      ok (core.result.Result.Ok (moulin_majority.Step.Send v),
        {
          inner := { self1.inner with ch := c },
          testing := (some (share, test1))
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.Step moulin_majority.committee.Share)
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r, { self with inner := { kg with more := p1 } })

/-- [moulin_helped::keygen::STORE]
    Source: 'moulin/helped/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.moulin_helped.keygen.STORE : Std.Usize := 28#usize

/-- [moulin_helped::keygen::{moulin_helped::keygen::KeyGen}::round]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.KeyGen.round
  (self : keygen.KeyGen) (incoming : Slice Std.U8)
  (seed : Array Std.U8 64#usize) :
  Result ((core.result.Result (moulin_majority.Step
    moulin_majority.committee.Share) moulin_majority.Abort) × keygen.KeyGen)
  := do
  let (o, o1) := core.option.Option.take self.testing
  match o with
  | none =>
    if self.inner.ch.round < keygen.STORE
    then keygen.KeyGen.early { self with testing := o1 } incoming seed
    else
      let (r, c) ← moulin_majority.channel.Channel.take self.inner.ch incoming
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Err moulin_majority.Abort.OutOfTurn,
          { inner := { self.inner with ch := c }, testing := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (moulin_majority.Step moulin_majority.committee.Share)
            (core.convert.FromSame moulin_majority.Abort) residual
        ok (r1, { inner := { self.inner with ch := c }, testing := o1 })
  | some p =>
    let (share, test) := p
    let (r, ch) ← moulin_majority.channel.Channel.take self.inner.ch incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, test1) ← tags.TagTest.impl.step test ch val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | none =>
          let (s, s1) ← tags.TagTest.held test1
          let last ← tags.stored ch
          let (v, c) ← moulin_majority.channel.Channel.send ch last
          ok (core.result.Result.Ok (moulin_majority.Step.Done
            {
              share
                with
                «public» := { share.public with «name» := ch.view },
                mod_p := s,
                mod_q := s1
            } v), { inner := { self.inner with ch := c }, testing := o1 })
        | some message =>
          let (v, ch1) ← moulin_majority.channel.Channel.send ch message
          ok (core.result.Result.Ok (moulin_majority.Step.Send v),
            {
              inner := { self.inner with ch := ch1 },
              testing := (some (share, test1))
            })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (moulin_majority.Step moulin_majority.committee.Share)
            (core.convert.FromSame moulin_majority.Abort) residual
        ok (r2, { inner := { self.inner with ch }, testing := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.Step moulin_majority.committee.Share)
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r1, { inner := { self.inner with ch }, testing := o1 })

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Keying}::follow]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Keying.follow
  (self : coordinator.Keying) (common : Slice Std.U8) :
  Result ((core.result.Result (Option moulin_majority.committee.Share)
    moulin_majority.Abort) × coordinator.Keying)
  := do
  match self.follower with
  | coordinator.Follower.KeyGen follower =>
    let a := Array.repeat 64#usize 0#u8
    let (r, follower1) ← keygen.KeyGen.round follower common a
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | moulin_majority.Step.Send _ =>
        ok (core.result.Result.Ok none,
          { self with follower := (coordinator.Follower.KeyGen follower1) })
      | moulin_majority.Step.Done share _ =>
        ok (core.result.Result.Ok (some share),
          { self with follower := (coordinator.Follower.KeyGen follower1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option moulin_majority.committee.Share) (core.convert.FromSame
          moulin_majority.Abort) residual
      ok (r1,
        { self with follower := (coordinator.Follower.KeyGen follower1) })
  | coordinator.Follower.Reshare follower =>
    let (r, follower1) ← reshare.Reshare.round follower common
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | moulin_majority.Step.Send _ =>
        ok (core.result.Result.Ok none,
          { self with follower := (coordinator.Follower.Reshare follower1) })
      | moulin_majority.Step.Done share _ =>
        ok (core.result.Result.Ok share,
          { self with follower := (coordinator.Follower.Reshare follower1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option moulin_majority.committee.Share) (core.convert.FromSame
          moulin_majority.Abort) residual
      ok (r1,
        { self with follower := (coordinator.Follower.Reshare follower1) })

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::Keying}::round]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.Keying.round
  (self : coordinator.Keying)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (moulin_majority.coordinator.Turn
    moulin_majority.committee.Shared) moulin_majority.Abort) ×
    coordinator.Keying)
  := do
  let r ←
    moulin_majority.require (¬ self.ended) moulin_majority.Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let c ← coordinator.Keying.channel { self with ended := true }
    let r1 ← moulin_majority.coordinator.Keying.relay c messages
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (o, o1) := core.option.Option.take self.made
      match o with
      | none =>
        let v ← moulin_majority.wire.Reply.shared val
        let s := alloc.vec.Vec.deref v
        let (r2, self1) ←
          coordinator.Keying.follow { self with made := o1, ended := true } s
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          match val1 with
          | none =>
            ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Reply
              val), { self1 with ended := false })
          | some share =>
            ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Reply
              val), { self1 with made := (some share.public), ended := false })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (moulin_majority.coordinator.Turn
              moulin_majority.committee.Shared) (core.convert.FromSame
              moulin_majority.Abort) residual
          ok (r3, self1)
      | some shared =>
        ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Done shared
          val), { self with made := o1, ended := true })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.coordinator.Turn moulin_majority.committee.Shared)
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r2, { self with ended := true })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.coordinator.Turn moulin_majority.committee.Shared)
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::deposit::row]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.row_loop.body
  (batch : moulin_majority.sign.Batch)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (row : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some n =>
    let b ← n / moulin_core.ntt.N
    let k ← n % moulin_core.ntt.N
    let i ← moulin_core.params.Params.scale batch.params b
    let f ← moulin_core.field.Fp.from_i64 i
    let i1 ← moulin_core.ntt.N * b
    let i2 ← i1 + moulin_core.ntt.N
    let i3 ← i2 - 1#usize
    let i4 ← i3 - k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) batch.difference i4
    let factor ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) row
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v k
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 n
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul factor f3
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f4
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) row
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 k
    let v3 := index_mut_back f5
    let row1 := deref_mut_back v3
    ok (cont (iter1, row1))

/-- [moulin_helped::deposit::row]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.row_loop
  (iter : core.ops.range.Range Std.Usize) (batch : moulin_majority.sign.Batch)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (row : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, row1) => deposit.row_loop.body batch s iter1 row1)
    (iter, row)

/-- [moulin_helped::deposit::row]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.row
  (batch : moulin_majority.sign.Batch) (attempt : moulin_majority.sign.Attempt)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) attempt.statistic
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) v { start := moulin_core.dist.COORDINATES }
  let v1 ← alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
  let row ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let i ← moulin_core.params.POLYNOMIALS * moulin_core.ntt.N
  let row1 ←
    deposit.row_loop { start := 0#usize, «end» := i } batch attempt.statistic
      row
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) attempt.coin
  let s1 := alloc.vec.Vec.deref v2
  moulin_core.secret.SecretVec.extend_from_slice
    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes row1 s1

/-- [moulin_helped::deposit::authenticated]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.authenticated_loop.body
  (key : Slice moulin_core.field.Fp) (values : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i := Slice.len values
    let i1 ← n / i
    let f ← Slice.index_usize key i1
    let i2 := Slice.len values
    let i3 ← n % i2
    let f1 ← Slice.index_usize values i3
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f2
    ok (cont (iter1, out1))

/-- [moulin_helped::deposit::authenticated]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.authenticated_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (key : Slice moulin_core.field.Fp) (values : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => deposit.authenticated_loop.body key values iter1
      out1)
    (iter, out)

/-- [moulin_helped::deposit::authenticated]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.authenticated
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (key : Slice moulin_core.field.Fp) (values : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len values
  let i1 ← 4#usize * i
  deposit.authenticated_loop { start := 0#usize, «end» := i1 } out key values

/-- [moulin_helped::deposit::products]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.products_loop.body
  (c : moulin_majority.channel.Channel) (pk : moulin_core.fips.PublicKey)
  (ot : moulin_core.pick.OffsetTable) (p : moulin_core.params.Params)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (v1 : alloc.vec.Vec (Option moulin_majority.sign.Attempt))
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (width : Std.Usize)
  (x1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (y1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (iter : core.ops.range.Range Std.Usize)
  (p1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p1, q))
  | some i =>
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x1
    let i1 ← deposit.GUARD
    let i2 ← i1 * i
    let i3 ← 4#usize + i2
    let i4 ← i + 1#usize
    let i5 ← deposit.GUARD
    let i6 ← i5 * i4
    let i7 ← 4#usize + i6
    let x_i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v2 { start := i3, «end» := i7 }
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) y1
    let i8 ← width * i
    let i9 ← moulin_core.fips.LEN_K
    let i10 ← i9 + i8
    let i11 ← i + 1#usize
    let i12 ← width * i11
    let i13 ← moulin_core.fips.LEN_K
    let i14 ← i13 + i12
    let y_i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fq) v3 { start := i10, «end» := i14 }
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        moulin_majority.sign.Attempt)) v1 i
    let (p2, q1) ←
      match o1 with
      | none =>
        do
        let a := Array.repeat 1508#usize moulin_core.field.Fp.ZERO
        let s2 ← lift (Array.to_slice a)
        let p3 ←
          moulin_core.secret.SecretVec.extend_from_slice
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes p1 s2
        let a1 := Array.repeat 8#usize moulin_core.field.Fq.ZERO
        let s3 ← lift (Array.to_slice a1)
        let q2 ←
          moulin_core.secret.SecretVec.extend_from_slice
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes q s3
        ok (p3, q2)
      | some attempt =>
        do
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x1
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            moulin_core.field.Fp) v4 { «end» := 4#usize }
        let s3 ←
          deposit.row
            {
              ch := c,
              key := pk,
              table := ot,
              params := p,
              difference := v,
              gram := s,
              s1,
              attempts := v1,
              extra := (x, y)
            } attempt
        let v5 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
        let s4 := alloc.vec.Vec.deref v5
        let p3 ← deposit.authenticated p1 s2 s4
        let v6 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) y1
        let s5 := alloc.vec.Vec.deref v6
        let v7 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) attempt.mask
        let s6 := alloc.vec.Vec.deref v7
        let s7 ← moulin_majority.sign.image pk s6
        let v8 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s7
        let s8 := alloc.vec.Vec.deref v8
        let f ← deposit.inner s5 s8
        let s9 ← lift (Array.to_slice f)
        let q2 ←
          moulin_core.secret.SecretVec.extend_from_slice
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes q s9
        ok (p3, q2)
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fp)
        x_i { start := 4#usize }
    let f ←
      moulin_core.field.F4.Insts.Moulin_coreFieldElementFp.read x_i 0#usize
    let s3 ←
      tags.times_each moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        moulin_core.field.F4.Insts.Moulin_coreFieldElementFp s2 f
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
    let s4 := alloc.vec.Vec.deref v4
    let p3 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes p2 s4
    let s5 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fq)
        y_i { start := 8#usize }
    let f1 ←
      moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.read y_i 0#usize
    let s6 ←
      tags.times_each moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
        moulin_core.field.F8.Insts.Moulin_coreFieldElementFq s5 f1
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s6
    let s7 := alloc.vec.Vec.deref v5
    let q2 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes q1 s7
    ok (cont (iter1, p3, q2))

/-- [moulin_helped::deposit::products]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.products_loop
  (iter : core.ops.range.Range Std.Usize) (c : moulin_majority.channel.Channel)
  (pk : moulin_core.fips.PublicKey) (ot : moulin_core.pick.OffsetTable)
  (p : moulin_core.params.Params) (v : alloc.vec.Vec moulin_core.field.Fp)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (v1 : alloc.vec.Vec (Option moulin_majority.sign.Attempt))
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (width : Std.Usize)
  (x1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (y1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (p1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  loop
    (fun (iter1, p2, q1) => deposit.products_loop.body c pk ot p v s s1 v1 x y
      width x1 y1 iter1 p2 q1)
    (iter, p1, q)

/-- [moulin_helped::deposit::products]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.products
  (batch : moulin_majority.sign.Batch) (width : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let p ← moulin_majority.deal.none
  let (x, y) := batch.extra
  let (p1, q) := p
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) v { «end» := 4#usize }
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) batch.gram
  let s1 := alloc.vec.Vec.deref v1
  let p2 ← deposit.authenticated p1 s s1
  let i := alloc.vec.Vec.len batch.attempts
  deposit.products_loop { start := 0#usize, «end» := i } batch.ch batch.key
    batch.table batch.params batch.difference batch.gram batch.s1
    batch.attempts x y width x y p2 q

/-- [moulin_helped::deposit::deposit_context]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.deposit_context
  (batch : moulin_majority.sign.Batch) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice batch.ch.session)
  let s1 := alloc.vec.Vec.deref batch.difference
  let v ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s, s2 ]))
  moulin_core.hash.hash deposit.MASK s3

/-- [moulin_helped::deposit::{moulin_helped::deposit::Prepare}::start]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Prepare.start
  (share : moulin_majority.committee.Share) (task : Slice Std.U8)
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result (deposit.Prepare × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort)
  := do
  let b ← committee.whole share
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← committee.read_batch task share.public
    match o with
    | none => ok (core.result.Result.Err moulin_majority.Abort.Task)
    | some task1 =>
      let r1 ←
        moulin_majority.prepare.Prepare.start_on
          moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
          share task1 seed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (inner, message) := val
        ok (core.result.Result.Ok (inner, message))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (deposit.Prepare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (deposit.Prepare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::deposit]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.deposit
  (batch : moulin_majority.sign.Batch) (signers : Slice Std.U8) :
  Result (deposit.Ready × (alloc.vec.Vec Std.U8))
  := do
  let context ← deposit.deposit_context batch
  let field ← deposit.field batch signers
  let signers1 ← deposit.places batch.ch.group signers
  let i := alloc.vec.Vec.len signers1
  let i1 ← 8#usize * i
  let i2 ← 8#usize + i1
  let term ← deposit.products batch i2
  let (random, p) ←
    core.mem.take (Pair.Insts.CoreDefaultDefault
      (moulin_core.secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes))
      (moulin_core.secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fq)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes))) batch.extra
  let dealers ← moulin_majority.group.Group.dealers batch.ch.group
  let holders ← moulin_majority.group.Group.olds batch.ch.group
  let s := alloc.vec.Vec.deref dealers
  let (s1, s2) := term
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s4 ←
    deposit.weigh moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      batch.ch.group s batch.ch.me s3
  let s5 := alloc.vec.Vec.deref dealers
  let (v1, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
  let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v1)
  let s7 ←
    deposit.weigh moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
      batch.ch.group s5 batch.ch.me s6
  let s8 := alloc.vec.Vec.deref holders
  let v2 := deref_mut_back1 s4
  let s9 := deref_mut_back v2
  let (v3, deref_mut_back4) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s9
  let (s10, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v3)
  let s11 ←
    moulin_majority.channel.Channel.mask
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar batch.ch
      moulin_majority.suite.PAD context s8 s10
  let s12 := alloc.vec.Vec.deref holders
  let v4 := deref_mut_back3 s7
  let s13 := deref_mut_back2 v4
  let (v5, deref_mut_back6) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s13
  let (s14, deref_mut_back7) ← lift (alloc.vec.Vec.deref_mut v5)
  let s15 ←
    moulin_majority.channel.Channel.mask
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar batch.ch
      moulin_majority.suite.PAD context s12 s14
  let s16 := alloc.vec.Vec.deref signers1
  let b ← moulin_majority.channel.Channel.among batch.ch s16
  if b
  then
    let s17 := alloc.vec.Vec.deref signers1
    let (s18, s19) := random
    let (v6, deref_mut_back8) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s18
    let (s20, deref_mut_back9) ← lift (alloc.vec.Vec.deref_mut v6)
    let s21 ←
      deposit.weigh moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        batch.ch.group s17 batch.ch.me s20
    let s22 := alloc.vec.Vec.deref signers1
    let (v7, deref_mut_back10) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s19
    let (s23, deref_mut_back11) ← lift (alloc.vec.Vec.deref_mut v7)
    let s24 ←
      deposit.weigh moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
        batch.ch.group s22 batch.ch.me s23
    let v8 := deref_mut_back9 s21
    let s25 := deref_mut_back8 v8
    let v9 := deref_mut_back11 s24
    let s26 := deref_mut_back10 v9
    let v10 := deref_mut_back5 s11
    let s27 := deref_mut_back4 v10
    let v11 := deref_mut_back7 s15
    let s28 := deref_mut_back6 v11
    let r ←
      deposit.Ready.of { batch with extra := p } signers1 (s25, s26) (s27, s28)
    ok (r, alloc.vec.Vec.new Std.U8)
  else
    let v6 := deref_mut_back5 s11
    let s17 := deref_mut_back4 v6
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s17
    let s18 := alloc.vec.Vec.deref v7
    let told ←
      moulin_majority.channel.entry
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s18
    let v8 := deref_mut_back7 s15
    let s19 := deref_mut_back6 v8
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s19
    let s20 := alloc.vec.Vec.deref v9
    let s21 ←
      moulin_majority.channel.entry
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s20
    let v10 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s21
    let s22 := alloc.vec.Vec.deref v10
    let told1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes told s22
    let p1 ← moulin_majority.channel.single field told1
    let (message, ch) ← moulin_majority.channel.Channel.send batch.ch p1
    let ch1 ← moulin_majority.channel.Channel.close ch
    let keys ← moulin_majority.deal.none
    let gram ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        moulin_core.field.Fp)
    ok
      ({
         batch := { batch with ch := ch1, extra := p },
         signers := signers1,
         keys,
         gram,
         guards := (alloc.vec.Vec.new (Option deposit.Guard)),
         dropped := false,
         set := (alloc.vec.Vec.new Std.U8),
         named := (alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8)
       }, message)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Prepare}::round]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Prepare.round
  (self : deposit.Prepare) (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.Step (Option deposit.Ready))
    moulin_majority.Abort) × deposit.Prepare)
  := do
  let (r, p) ←
    moulin_majority.prepare.Prepare.round
      moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram self
      incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | moulin_majority.Step.Send message =>
      ok (core.result.Result.Ok (moulin_majority.Step.Send message), p)
    | moulin_majority.Step.Done o message =>
      match o with
      | none =>
        ok (core.result.Result.Ok (moulin_majority.Step.Done none message), p)
      | some batch =>
        let e ←
          moulin_majority.prepare.Prepare.impl.early
            moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
            p
        let v ← committee.signers e.task
        let s := alloc.vec.Vec.deref v
        let (ready, term) ← deposit.Ready.deposit batch s
        let e1 ←
          moulin_majority.prepare.Prepare.impl.early
            moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
            p
        let p1 ← committee.named e1.task
        ok (core.result.Result.Ok (moulin_majority.Step.Done (some
          { ready with named := p1 }) term), p)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.Step (Option deposit.Ready)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, p)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Prepare}::disclose]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Prepare.disclose
  (self : deposit.Prepare) : Result (Option (alloc.vec.Vec Std.U8)) := do
  moulin_majority.prepare.Prepare.disclose
    moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram self

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::sign_long]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.sign_long
  (self : deposit.Ready) (request : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result (deposit.Long × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let s := alloc.vec.Vec.deref self.signers
  let b ← moulin_majority.channel.Channel.among self.batch.ch s
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self1) ← deposit.Ready.signing self request message
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (signing, first) := val
      ok (core.result.Result.Ok (signing, first), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (deposit.Long × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (deposit.Long × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::help_long]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.help_long
  (self : deposit.Ready) (request : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result (deposit.Long × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let b ← moulin_majority.channel.Channel.is_party self.batch.ch
  let b1 : Bool ←
    if b
    then
      do
      let s := alloc.vec.Vec.deref self.signers
      let b2 ← moulin_majority.channel.Channel.among self.batch.ch s
      ok (¬ b2)
    else ok false
  let r ← moulin_majority.require b1 moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self1) ← deposit.Ready.signing self request message
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (signing, first) := val
      ok (core.result.Result.Ok (signing, first), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (deposit.Long × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (deposit.Long × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::sign_short]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.sign_short
  (self : deposit.Ready) (request : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result (short.Short × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let b ← moulin_majority.channel.Channel.is_party self.batch.ch
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    deposit.Ready.opening self request message
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (short.Short × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::batch]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.impl.batch
  (self : deposit.Ready) : Result moulin_majority.sign.Batch := do
  ok self.batch

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::signers]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.impl.signers
  (self : deposit.Ready) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.signers)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::after]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.Ready.after_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option moulin_majority.sign.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option moulin_majority.sign.Attempt))) (alloc.vec.Vec (Option
    moulin_majority.sign.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        moulin_majority.sign.Attempt)) v i
    let v1 := index_mut_back none
    ok (cont (iter1, v1))

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::after]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.Ready.after_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option moulin_majority.sign.Attempt)) :
  Result (alloc.vec.Vec (Option moulin_majority.sign.Attempt))
  := do
  loop
    (fun (iter1, v1) => deposit.Ready.after_loop.body iter1 v1)
    (iter, v)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::after]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.after
  {T : Type} (self : deposit.Ready)
  (step : core.result.Result T moulin_majority.Abort) :
  Result ((core.result.Result T moulin_majority.Abort) × deposit.Ready)
  := do
  let (step1, b) ←
    match step with
    | core.result.Result.Ok _ => ok (step, true)
    | core.result.Result.Err a =>
      do
      let b1 : Bool ←
        match a with
        | moulin_majority.Abort.Task => ok true
        | moulin_majority.Abort.OutOfTurn => ok true
        | moulin_majority.Abort.Malformed => ok false
        | moulin_majority.Abort.OwnEntryChanged => ok false
        | moulin_majority.Abort.Complaint _ => ok false
        | moulin_majority.Abort.FalseTag => ok false
        | moulin_majority.Abort.Missing => ok false
        | moulin_majority.Abort.NoSquare => ok false
        | moulin_majority.Abort.NoBit => ok false
        | moulin_majority.Abort.BadCoin => ok false
        | moulin_majority.Abort.Inconsistent => ok false
        | moulin_majority.Abort.FalseRelation => ok false
        | moulin_majority.Abort.Spent => ok false
        | moulin_majority.Abort.Retry => ok false
      ok (step, b1)
  if b
  then ok (step1, self)
  else
    let i := alloc.vec.Vec.len self.batch.attempts
    let v ←
      deposit.Ready.after_loop { start := 0#usize, «end» := i }
        self.batch.attempts
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        moulin_core.field.Fp)
    let s1 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        moulin_core.field.Fq)
    let s2 ← moulin_majority.channel.empty
    let p ← moulin_majority.deal.none
    let s3 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        moulin_core.field.Fp)
    ok (step1,
      {
        self
          with
          batch :=
            {
              self.batch
                with
                ch := { self.batch.ch with pair_keys := s2 },
                gram := s,
                s1,
                attempts := v
            },
          keys := p,
          gram := s3,
          guards := (alloc.vec.Vec.new (Option deposit.Guard)),
          dropped := true
      })

/-- [moulin_helped::deposit::{moulin_helped::deposit::Long}::round]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Long.round
  (self : deposit.Long) (ready : deposit.Ready) (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.Step Unit)
    moulin_majority.Abort) × deposit.Long × deposit.Ready)
  := do
  if ready.dropped
  then
    let b ← moulin_majority.sign.Signing.belongs self ready.batch
    if b
    then
      let s ← moulin_majority.sign.Signing.erase self
      ok (core.result.Result.Err moulin_majority.Abort.Task, s, ready)
    else ok (core.result.Result.Err moulin_majority.Abort.Task, self, ready)
  else
    let (step, s) ←
      moulin_majority.sign.Signing.round self ready.batch incoming
    let (step1, ready1) ← deposit.Ready.after ready step
    if ready1.dropped
    then let s1 ← moulin_majority.sign.Signing.erase s
         ok (step1, s1, ready1)
    else
      let (s1, step2, b) ←
        match step1 with
        | core.result.Result.Ok s2 =>
          do
          let (s3, b1) ←
            match s2 with
            | moulin_majority.Step.Send _ => ok (s2, false)
            | moulin_majority.Step.Done _ v =>
              ok (moulin_majority.Step.Done () v, true)
          ok (s, core.result.Result.Ok s3, b1)
        | core.result.Result.Err _ => ok (s, step1, false)
      if b
      then
        let s2 ← moulin_majority.sign.Signing.erase s1
        ok (step2, s2, ready1)
      else ok (step2, s1, ready1)

/-- [moulin_helped::keygen::{moulin_helped::keygen::KeyGen}::start]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.KeyGen.start
  (committee1 : moulin_majority.committee.Committee)
  (kem_seed : Array Std.U8 64#usize) (task : Slice Std.U8)
  (seeds : Array (Array Std.U8 64#usize) 2#usize) :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort)
  := do
  let b ← committee.ours committee1
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← moulin_majority.keygen.KeyGen.start committee1 kem_seed task seeds
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (inner, message) := val
      ok (core.result.Result.Ok ({ inner, testing := none }, message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_helped::keygen::{moulin_helped::keygen::KeyGen}::on]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.KeyGen.on
  (inner : moulin_majority.keygen.KeyGen) : Result keygen.KeyGen := do
  ok { inner, testing := none }

/-- [moulin_helped::keygen::{moulin_helped::keygen::KeyGen}::confirm]:
    Source: 'moulin/helped/src/keygen.rs' -/
def _root_.moulin_helped.keygen.KeyGen.confirm
  (self : keygen.KeyGen) (incoming : Slice Std.U8) :
  Result (core.result.Result Unit moulin_majority.Abort)
  := do
  let i ← keygen.STORE + 4#usize
  let r ←
    moulin_majority.require (self.inner.ch.round = i)
      moulin_majority.Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, _) ← moulin_majority.channel.Channel.take self.inner.ch incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok ())
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame moulin_majority.Abort) residual

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::give]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.give
  (share : moulin_majority.committee.Share)
  («to» : moulin_majority.committee.Committee)
  (kem_seed : Array Std.U8 64#usize) (task : Slice Std.U8)
  (seeds : Array (Array Std.U8 64#usize) 2#usize) :
  Result (core.result.Result (reshare.Reshare × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort)
  := do
  let b ← committee.whole share
  let b1 ← if b
           then committee.ours «to»
           else ok false
  let r ← moulin_majority.require b1 moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← moulin_majority.committee.Task.read_reshare task share.public «to»
    match o with
    | none => ok (core.result.Result.Err moulin_majority.Abort.Task)
    | some task1 =>
      let keys ← moulin_majority.prepare.placed share task1.group
      let a ← Array.index_usize seeds 0#usize
      let a1 ← Array.index_usize seeds 1#usize
      let r1 ←
        moulin_majority.pairs.Greeting.start task1 share.public.committee «to»
          false kem_seed keys (Array.make 2#usize [ a, a1 ])
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (c, _, _) := val
        let i ← moulin_majority.group.Group.point task1.group c.me
        let r2 ←
          moulin_majority.require (i = share.index) moulin_majority.Abort.Task
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (party, message) ←
            reshare.Reshare.new task1 share.public «to» val
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share.mod_p
          let s := alloc.vec.Vec.deref v
          let v1 ←
            alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone
              s
          let s1 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
          let v2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) share.mod_q
          let s2 := alloc.vec.Vec.deref v2
          let v3 ←
            alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone
              s2
          let s3 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v3
          ok (core.result.Result.Ok ({ party with held := (s1, s3) }, message))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (reshare.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            moulin_majority.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (reshare.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (reshare.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::take]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.take
  («from» : moulin_majority.committee.Shared)
  («to» : moulin_majority.committee.Committee)
  (kem_seed : Array Std.U8 64#usize) (task : Slice Std.U8)
  (seeds : Array (Array Std.U8 64#usize) 2#usize) :
  Result (core.result.Result (reshare.Reshare × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort)
  := do
  let b ← committee.ours «from».committee
  let b1 ← if b
           then committee.ours «to»
           else ok false
  let r ← moulin_majority.require b1 moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← moulin_majority.committee.Task.read_reshare task «from» «to»
    match o with
    | none => ok (core.result.Result.Err moulin_majority.Abort.Task)
    | some task1 =>
      let s ← moulin_majority.channel.empty
      let a ← Array.index_usize seeds 0#usize
      let a1 ← Array.index_usize seeds 1#usize
      let r1 ←
        moulin_majority.pairs.Greeting.start task1 «from».committee «to» true
          kem_seed s (Array.make 2#usize [ a, a1 ])
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let p ← reshare.Reshare.new task1 «from» «to» val
        ok (core.result.Result.Ok p)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (reshare.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (reshare.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_helped::reshare::{moulin_helped::reshare::Reshare}::confirm]:
    Source: 'moulin/helped/src/reshare.rs' -/
def _root_.moulin_helped.reshare.Reshare.confirm
  (self : reshare.Reshare) (incoming : Slice Std.U8) :
  Result (core.result.Result Unit moulin_majority.Abort)
  := do
  let r ←
    moulin_majority.require (self.ch.round = 9#usize)
      moulin_majority.Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, _) ← moulin_majority.channel.Channel.take self.ch incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok ())
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame moulin_majority.Abort) residual

/-- [moulin_helped::short::{moulin_helped::short::Short}::erase]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.erase (self : short.Short) : Result short.Short := do
  let p ← moulin_majority.deal.none
  let c ← moulin_majority.channel.Channel.close self.ch
  let s ← moulin_majority.channel.empty
  ok
    {
      self
        with
        ch := { c with pair_keys := s },
        numbers := (alloc.vec.Vec.new Std.U8),
        waiting :=
          (alloc.vec.Vec.new
            (Option
            (moulin_majority.sign.Attempt
            ×
            deposit.Guard))),
        live := (alloc.vec.Vec.new short.Live),
        last := p
    }

/-- [moulin_helped::short::{moulin_helped::short::Short}::round]:
    Source: 'moulin/helped/src/short.rs' -/
def _root_.moulin_helped.short.Short.round
  (self : short.Short) (ready : deposit.Ready) (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.Step Bool)
    moulin_majority.Abort) × short.Short × deposit.Ready)
  := do
  let own ← short.Short.spends self ready
  let (step, self1) ← short.Short.step self ready incoming
  let (step1, ready1) ← deposit.Ready.after ready step
  let (self2, ready2, step2, b) ←
    match step1 with
    | core.result.Result.Ok s =>
      do
      let b1 : Bool ←
        match s with
        | moulin_majority.Step.Send _ => ok false
        | moulin_majority.Step.Done _ _ => ok true
      ok (self1, ready1, step1, b1)
    | core.result.Result.Err _ => ok (self1, ready1, step1, false)
  if b
  then let self3 ← short.Short.erase self2
       ok (step2, self3, ready2)
  else
    if own
    then
      if ready2.dropped
      then let self3 ← short.Short.erase self2
           ok (step2, self3, ready2)
      else ok (step2, self2, ready2)
    else ok (step2, self2, ready2)

end moulin_helped
