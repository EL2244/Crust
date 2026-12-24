-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.CoreSrcSliceCmp
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Fips
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::key_share::MARK]
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key_share.MARK : Std.U8 := 65#u8

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::params]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.params
  (self : key_share.Committee) : Result Std.Usize := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self
      2#usize
  let i1 ← i - key_share.MARK
  ok (UScalar.cast .Usize i1)

/-- [moulin_majority_full::key_share::SHARE_Q]
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.key_share.SHARE_Q : Result Std.Usize := fips.LEN_L

/-- [moulin_majority_full::key_share::SHARE]
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key_share.SHARE : Std.Usize := 2944#usize

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::hash]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.hash
  (self : key_share.Committee) : Result (Array Std.U8 64#usize) := do
  let s := alloc.vec.Vec.deref self
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  hash.hash (Rust.toStr "cohort") s1

/-- [moulin_majority_full::key_share::PARAM_SETS]
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.key_share.PARAM_SETS : Array Std.Usize 1#usize :=
  Array.make 1#usize [ 32#usize ]

/-- [moulin_majority_full::key_share::marks]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.marks (byte : Std.U8) : Result Bool := do
  let i ← Array.index_usize key_share.PARAM_SETS 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← key_share.MARK + i1
  ok (byte = i2)

/-- [moulin_majority_full::key_share::HOST_KEY]
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key_share.HOST_KEY : Std.Usize := 1568#usize

/-- [moulin_majority_full::key_share::key_at]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.key_at
  (bytes : Slice Std.U8) (party : Std.U8) : Result (Slice Std.U8) := do
  let i ← lift (UScalar.cast .Usize party)
  let i1 ← i - 1#usize
  let i2 ← key_share.HOST_KEY * i1
  let i3 ← 3#usize + i2
  let i4 ← lift (UScalar.cast .Usize party)
  let i5 ← key_share.HOST_KEY * i4
  let i6 ← 3#usize + i5
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) bytes { start := i3, «end» := i6 }

/-- [moulin_majority_full::key_share::party_of]: loop body 0:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key_share.party_of_loop.body
  (bytes : Slice Std.U8) (key1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.U8) :
  Result (ControlFlow (core.ops.range.Range Std.U8) (Option Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done none)
  | some below =>
    let i ← below + 1#u8
    let s ← key_share.key_at bytes i
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s key1
    if b
    then let i1 ← below + 1#u8
         ok (done (some i1))
    else ok (cont iter1)

/-- [moulin_majority_full::key_share::party_of]: loop 0:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key_share.party_of_loop
  (iter : core.ops.range.Range Std.U8) (bytes : Slice Std.U8)
  (key1 : Slice Std.U8) :
  Result (Option Std.U8)
  := do
  loop
    (fun iter1 => key_share.party_of_loop.body bytes key1 iter1)
    iter

/-- [moulin_majority_full::key_share::party_of]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[reducible]
def _root_.moulin_majority_full.key_share.party_of
  (bytes : Slice Std.U8) (n : Std.U8) (key1 : Slice Std.U8) :
  Result (Option Std.U8)
  := do
  key_share.party_of_loop { start := 0#u8, «end» := n } bytes key1

/-- [moulin_majority_full::key_share::distinct]: loop body 0:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key_share.distinct_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.U8) :
  Result (ControlFlow (core.ops.range.Range Std.U8) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done true)
  | some below =>
    let i ← below + 1#u8
    let s ← key_share.key_at bytes i
    let o1 ← key_share.party_of bytes below s
    let b := core.option.Option.is_some o1
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority_full::key_share::distinct]: loop 0:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key_share.distinct_loop
  (iter : core.ops.range.Range Std.U8) (bytes : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => key_share.distinct_loop.body bytes iter1)
    iter

/-- [moulin_majority_full::key_share::distinct]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[reducible]
def _root_.moulin_majority_full.key_share.distinct (bytes : Slice Std.U8) (n : Std.U8) : Result Bool := do
  key_share.distinct_loop { start := 0#u8, «end» := n } bytes

/-- [moulin_majority_full::key_share::TITLE]
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key_share.TITLE : Std.Usize := 64#usize

/-- [moulin_majority_full::key_share::AFTER]
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.key_share.AFTER : Result Std.Usize := 32#usize + key_share.TITLE

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::read]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.read
  (bytes : Slice Std.U8) : Result (Option key_share.Committee) := do
  let i := Slice.len bytes
  if i < 3#usize
  then ok none
  else
    let t ← Slice.index_usize bytes 0#usize
    let n ← Slice.index_usize bytes 1#usize
    let params1 ← Slice.index_usize bytes 2#usize
    let i1 := Slice.len bytes
    let i2 ← lift (UScalar.cast .Usize n)
    let i3 ← key_share.HOST_KEY * i2
    let i4 ← 3#usize + i3
    let i5 ← key_share.AFTER
    let i6 ← i4 + i5
    if 3#u8 <= t
    then
      if t <= n
      then
        if n <= 128#u8
        then
          let b ← key_share.marks params1
          if b
          then
            if i1 = i6
            then
              let b1 ← key_share.distinct bytes n
              if b1
              then
                let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
                ok (some v)
              else ok none
            else ok none
          else ok none
        else ok none
      else ok none
    else ok none

/-- [moulin_majority_full::key_share::old_name]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.old_name
  (part : Slice Std.U8) :
  Result (Option (Option (Array Std.U8 64#usize)))
  := do
  let b ← core.slice.Slice.is_empty part
  if b
  then ok (some none)
  else
    let o ← hash.digest part
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val => ok (some (some val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Option (Array Std.U8 64#usize)) residual

/-- [moulin_majority_full::key_share::read_key]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.read_key
  (rho : Slice Std.U8) (t : Slice Std.U8) :
  Result (Option fips.PublicKey)
  := do
  let r ←
    core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 rho
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← fips.LEN_K
    let v ← wire.Vector.of field.Fq.Insts.Moulin_majority_fullFieldScalar i
    let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let b ← wire.fits s t
    if b
    then
      let m ← fips.Matrix.expand val
      let v1 ←
        wire.read_values field.Fq.Insts.Moulin_majority_fullFieldScalar t
      let pk ← fips.PublicKey.new m v1
      ok (some pk)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      fips.PublicKey residual

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Report}::read]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Report.read
  (bytes : Slice Std.U8) : Result (Option key_share.Report) := do
  let o ← hash.spans bytes 6#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span) val
        4#usize
    let s1 ← hash.Span.of s bytes
    let b ←
      core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s1 task.VERSION
    if b
    then ok none
    else
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span)
          val 5#usize
      let s3 ← hash.Span.of s2 bytes
      let o1 ← key_share.old_name s3
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span)
            val 0#usize
        let s5 ← hash.Span.of s4 bytes
        let o2 ← hash.digest s5
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s6 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              hash.Span) val 1#usize
          let s7 ← hash.Span.of s6 bytes
          let o3 ← hash.digest s7
          let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let s8 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                hash.Span) val 2#usize
            let s9 ← hash.Span.of s8 bytes
            let s10 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                hash.Span) val 3#usize
            let s11 ← hash.Span.of s10 bytes
            let o4 ← key_share.read_key s9 s11
            let cf4 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              ok (some
                { committee := val2, «name» := val3, key := val4, old := val1 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                key_share.Report residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              key_share.Report residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            key_share.Report residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          key_share.Report residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      key_share.Report residual

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Report}::on]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Report.on
  (committee : key_share.Committee) (bytes : Slice Std.U8) :
  Result (Option key_share.Report)
  := do
  let o ← key_share.Report.read bytes
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← key_share.Committee.hash committee
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 val.committee
        a
    if b
    then ok (some val)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      key_share.Report residual

/-- [moulin_majority_full::key_share::image]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.image
  (key1 : fips.PublicKey) : Result (Array Std.U8 64#usize) := do
  let m ← fips.PublicKey.impl.matrix key1
  let s ← fips.PublicKey.impl.t key1
  let i ← fips.LEN_L
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fq) s { «end» := i }
  let s2 ← fips.Matrix.times m s1
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v
  let v1 ← wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s3
  let s4 := alloc.vec.Vec.deref v1
  let s5 ← lift (Array.to_slice (Array.make 1#usize [ s4 ]))
  hash.hash (Rust.toStr "image") s5

/-- [moulin_majority_full::key_share::write_t]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.write_t
  (key1 : fips.PublicKey) : Result (alloc.vec.Vec Std.U8) := do
  let s ← fips.PublicKey.impl.t key1
  wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s

/-- [moulin_majority_full::key_share::key_hash]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.key_hash
  (key1 : fips.PublicKey) : Result (Array Std.U8 64#usize) := do
  let m ← fips.PublicKey.impl.matrix key1
  let a ← fips.Matrix.impl.rho m
  let s ← lift (Array.to_slice a)
  let v ← key_share.write_t key1
  let s1 := alloc.vec.Vec.deref v
  let a1 ← key_share.image key1
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  hash.hash (Rust.toStr "key") s3

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::key]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.key
  (self : key_share.Committee) (party : Std.U8) : Result (Slice Std.U8) := do
  let s := alloc.vec.Vec.deref self
  key_share.key_at s party

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::KeyShare}::reported]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.KeyShare.reported
  (self : key_share.KeyShare) : Result (alloc.vec.Vec Std.U8) := do
  let committee ← key_share.Committee.hash self.committee
  let t ← key_share.write_t self.key
  let s ← lift (Array.to_slice committee)
  let s1 ← lift (Array.to_slice self.name)
  let m ← fips.PublicKey.impl.matrix self.key
  let a ← fips.Matrix.impl.rho m
  let s2 ← lift (Array.to_slice a)
  let s3 := alloc.vec.Vec.deref t
  let s4 := alloc.vec.Vec.deref self.origin
  let s5 ←
    lift (Array.to_slice
      (Array.make 6#usize [ s, s1, s2, s3, task.VERSION, s4 ]))
  let s6 ← hash.encode s5
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s6
  let s7 := alloc.vec.Vec.deref v
  alloc.slice.Slice.to_vec core.clone.CloneU8 s7

/-- [moulin_majority_full::key_share::closing]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.closing
  («name» : Array Std.U8 64#usize) (body : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice «name»)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, body ]))
  hash.hash (Rust.toStr "record") s1

/-- [moulin_majority_full::key_share::own]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.own (party : Std.U8) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize party)
  let i1 ← i - 1#usize
  link.PAIR_KEY * i1

/-- [moulin_majority_full::key_share::others]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.others
  (keys : Slice Std.U8) (party : Std.U8) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len keys
  let i1 ← i - link.PAIR_KEY
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i2 ← key_share.own party
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) keys { «end» := i2 }
  let out1 ←
    secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes out s
  let i3 ← key_share.own party
  let i4 ← i3 + link.PAIR_KEY
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) keys
      { start := i4 }
  secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes out1 s1

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::bytes]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.bytes
  (self : key_share.Committee) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::KeyShare}::write]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.KeyShare.write
  (self : key_share.KeyShare) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let t ← key_share.write_t self.key
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.share
  let s := alloc.vec.Vec.deref v
  let v1 ← wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
  let share ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) self.share_q
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s1
  let share_q ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v3
  let s2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.keys
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v4
  let others ← key_share.others s3 self.party
  let s4 ← lift (Array.to_slice self.name)
  let s5 ← key_share.Committee.bytes self.committee
  let s6 ← lift (Array.to_slice (Array.make 1#usize [ self.party ]))
  let m ← fips.PublicKey.impl.matrix self.key
  let a ← fips.Matrix.impl.rho m
  let s7 ← lift (Array.to_slice a)
  let s8 := alloc.vec.Vec.deref t
  let a1 ← key_share.image self.key
  let s9 ← lift (Array.to_slice a1)
  let s10 := alloc.vec.Vec.deref self.origin
  let v5 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) share
  let s11 := alloc.vec.Vec.deref v5
  let v6 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) share_q
  let s12 := alloc.vec.Vec.deref v6
  let v7 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) others
  let s13 := alloc.vec.Vec.deref v7
  let s14 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        task.VERSION, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13
        ]))
  let bytes ← hash.encode s14
  let v8 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) bytes
  let s15 := alloc.vec.Vec.deref v8
  let closing ← key_share.closing self.name s15
  let s16 ← lift (Array.to_slice closing)
  let s17 ← lift (Array.to_slice (Array.make 1#usize [ s16 ]))
  let s18 ← hash.encode s17
  let v9 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s18
  let s19 := alloc.vec.Vec.deref v9
  secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes bytes s19

/-- [moulin_majority_full::key_share::{impl core::clone::Clone for moulin_majority_full::key_share::Committee}::clone]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.Insts.CoreCloneClone.clone
  (self : key_share.Committee) : Result key_share.Committee := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self
  ok v

/-- Trait implementation: [moulin_majority_full::key_share::{impl core::clone::Clone for moulin_majority_full::key_share::Committee}]
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[reducible]
def _root_.moulin_majority_full.key_share.Committee.Insts.CoreCloneClone : core.clone.Clone
  key_share.Committee := {
  clone := key_share.Committee.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::key_share::order]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.order (label : Array Std.U8 32#usize) : Result Std.U64 := do
  let i ← Array.index_usize label 0#usize
  let i1 ← Array.index_usize label 1#usize
  let i2 ← Array.index_usize label 2#usize
  let i3 ← Array.index_usize label 3#usize
  let i4 ← Array.index_usize label 4#usize
  let i5 ← Array.index_usize label 5#usize
  let i6 ← Array.index_usize label 6#usize
  let i7 ← Array.index_usize label 7#usize
  ok (core.num.U64.from_le_bytes
    (Array.make 8#usize [ i, i1, i2, i3, i4, i5, i6, i7 ]))

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::more]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.more
  (self : key_share.Committee) : Result (Slice Std.U8) := do
  let i ← key_share.Committee.n self
  let i1 ← key_share.HOST_KEY * i
  let i2 ← 3#usize + i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
    self { start := i2 }

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::label]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.label
  (self : key_share.Committee) : Result (Array Std.U8 32#usize) := do
  let s ← key_share.Committee.more self
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s { «end» := 32#usize }
  let r ← core.array.TryFromSharedArraySlice.try_from 32#usize s1
  core.result.Result.expect core.fmt.DebugTryFromSliceError r (Rust.toStr
    "the label follows the host keys")

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::title]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.title
  (self : key_share.Committee) : Result (Array Std.U8 64#usize) := do
  let s ← key_share.Committee.more self
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
      { start := 32#usize }
  let r ← core.array.TryFromSharedArraySlice.try_from 64#usize s1
  core.result.Result.expect core.fmt.DebugTryFromSliceError r (Rust.toStr
    "the title follows the label")

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::precedes]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.precedes
  (self : key_share.Committee) (new : key_share.Committee) : Result Bool := do
  let a ← key_share.Committee.label self
  let i ← key_share.order a
  let a1 ← key_share.Committee.label new
  let i1 ← key_share.order a1
  if i < i1
  then
    let a2 ← key_share.Committee.title self
    let a3 ← key_share.Committee.title new
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a2 a3
  else ok false

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::apart]: loop body 0:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key_share.Committee.apart_loop.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.U8)
  (self : key_share.Committee) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × key_share.Committee)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done true)
  | some below =>
    let s := alloc.vec.Vec.deref self
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self
        1#usize
    let s1 := alloc.vec.Vec.deref v
    let i1 ← below + 1#u8
    let s2 ← key_share.key_at s1 i1
    let o1 ← key_share.party_of s i s2
    let b := core.option.Option.is_some o1
    if b
    then ok (done false)
    else ok (cont (iter1, self))

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::apart]: loop 0:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key_share.Committee.apart_loop
  (iter : core.ops.range.Range Std.U8) (self : key_share.Committee)
  (v : alloc.vec.Vec Std.U8) :
  Result Bool
  := do
  loop
    (fun (iter1, self1) => key_share.Committee.apart_loop.body v iter1 self1)
    (iter, self)

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::apart]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.apart
  (self : key_share.Committee) (new : key_share.Committee) : Result Bool := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) new
      1#usize
  key_share.Committee.apart_loop { start := 0#u8, «end» := i } self new

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::holds]: loop body 0:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key_share.Committee.holds_loop.body
  (parties : Slice Std.U8) (n : Std.U8) (iter : core.ops.range.Range Std.Usize)
  :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let i1 ← Slice.index_usize parties i
    if i1 < 1#u8
    then ok (done false)
    else
      let i2 ← Slice.index_usize parties i
      if i2 > n
      then ok (done false)
      else ok (cont iter1)

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::holds]: loop 0:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key_share.Committee.holds_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8) (n : Std.U8)
  :
  Result Bool
  := do
  loop
    (fun iter1 => key_share.Committee.holds_loop.body parties n iter1)
    iter

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::holds]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.holds
  (self : key_share.Committee) (parties : Slice Std.U8) : Result Bool := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self
      1#usize
  let i := Slice.len parties
  key_share.Committee.holds_loop { start := 0#usize, «end» := i } parties n

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::party]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.party
  (self : key_share.Committee) (key1 : Slice Std.U8) :
  Result (Option Std.U8)
  := do
  let s := alloc.vec.Vec.deref self
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self
      1#usize
  key_share.party_of s i key1

/-- [moulin_majority_full::key_share::HOLDS]
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.key_share.HOLDS : Std.U8 := 255#u8

/-- [moulin_majority_full::key_share::holding]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.holding
  (report : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let out := alloc.vec.Vec.with_capacity Std.U8 65#usize
  let out1 ← alloc.vec.Vec.push out key_share.HOLDS
  let s ← lift (Array.to_slice (Array.make 1#usize [ report ]))
  let a ← hash.hash (Rust.toStr "holds") s
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [moulin_majority_full::key_share::lengths]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.lengths
  (n : Std.Usize) (origin : Std.Usize) :
  Result (Array Std.Usize 12#usize)
  := do
  let i ← key_share.HOST_KEY * n
  let i1 ← 3#usize + i
  let i2 ← key_share.AFTER
  let committee ← i1 + i2
  let i3 ← fips.LEN_K
  let v ← wire.Vector.of field.Fq.Insts.Moulin_majority_fullFieldScalar i3
  let t ← wire.Vector.len v
  let v1 ←
    wire.Vector.of field.Fp.Insts.Moulin_majority_fullFieldScalar
      key_share.SHARE
  let share ← wire.Vector.len v1
  let i4 ← key_share.SHARE_Q
  let v2 ← wire.Vector.of field.Fq.Insts.Moulin_majority_fullFieldScalar i4
  let share_q ← wire.Vector.len v2
  let i5 := Slice.len task.VERSION
  let i6 ← n - 1#usize
  let i7 ← link.PAIR_KEY * i6
  ok
    (Array.make 12#usize [
      i5, 64#usize, committee, 1#usize, 32#usize, t, 64#usize, origin, share,
      share_q, i7, 64#usize
      ])

/-- [moulin_majority_full::key_share::parts_of]: loop body 0:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key_share.parts_of_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option (alloc.vec.Vec
    hash.Span)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some n =>
    let a ← key_share.lengths n 0#usize
    let s ← lift (Array.to_slice a)
    let first ← hash.spans_as bytes s
    let b := core.option.Option.is_some first
    if b
    then ok (done first)
    else
      let a1 ← key_share.lengths n 64#usize
      let s1 ← lift (Array.to_slice a1)
      let reshared ← hash.spans_as bytes s1
      let b1 := core.option.Option.is_some reshared
      if b1
      then ok (done reshared)
      else ok (cont iter1)

/-- [moulin_majority_full::key_share::parts_of]: loop 0:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key_share.parts_of_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (Option (alloc.vec.Vec hash.Span))
  := do
  loop
    (fun iter1 => key_share.parts_of_loop.body bytes iter1)
    iter

/-- [moulin_majority_full::key_share::parts_of]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[reducible]
def _root_.moulin_majority_full.key_share.parts_of
  (bytes : Slice Std.U8) : Result (Option (alloc.vec.Vec hash.Span)) := do
  key_share.parts_of_loop { start := 2#usize, «end» := 129#usize } bytes

/-- [moulin_majority_full::key_share::with_own]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.with_own
  (others : Slice Std.U8) (party : Std.U8) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len others
  let i1 ← i + link.PAIR_KEY
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i2 ← key_share.own party
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) others { «end» := i2 }
  let out1 ←
    secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes out s
  let a := Array.repeat 64#usize 0#u8
  let s1 ← lift (Array.to_slice a)
  let out2 ←
    secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes out1 s1
  let i3 ← key_share.own party
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) others
      { start := i3 }
  secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes out2 s2

/-- [moulin_majority_full::key_share::read_back]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.read_back
  {F : Type} (fieldScalarInst : field.Scalar F) (stored : Slice Std.U8) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new F)
  let (v, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) values
  let v1 ← wire.read_into fieldScalarInst stored v
  ok (deref_mut_back v1)

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::KeyShare}::read]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.KeyShare.read
  (held : Array Std.U8 64#usize) (bytes : Slice Std.U8) :
  Result (Option key_share.KeyShare)
  := do
  let i := Slice.len bytes
  if i < 67#usize
  then ok none
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - 64#usize
    let last ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := i2 }
    let i3 := Slice.len bytes
    let i4 ← i3 - 67#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := i4 }
    let a ← key_share.closing held s
    let s1 ← lift (Array.to_slice a)
    let b ← link.same last s1
    if b
    then
      let o ← key_share.parts_of bytes
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span)
            val 0#usize
        let s3 ← hash.Span.of s2 bytes
        let b1 ←
          core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
            core.cmp.PartialEqU8) s3 task.VERSION
        if b1
        then ok none
        else
          let s4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              hash.Span) val 2#usize
          let s5 ← hash.Span.of s4 bytes
          let o1 ← key_share.Committee.read s5
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let s6 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                hash.Span) val 3#usize
            let s7 ← hash.Span.of s6 bytes
            let party ← Slice.index_usize s7 0#usize
            let s8 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                hash.Span) val 8#usize
            let share ← hash.Span.of s8 bytes
            let s9 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                hash.Span) val 9#usize
            let share_q ← hash.Span.of s9 bytes
            let s10 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                hash.Span) val 10#usize
            let others ← hash.Span.of s10 bytes
            let s11 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                hash.Span) val 1#usize
            let s12 ← hash.Span.of s11 bytes
            let s13 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) held ()
            let named ←
              core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s12 s13
            if named
            then
              let i5 := Slice.len others
              let i6 ← key_share.Committee.n val1
              let i7 ← i6 - 1#usize
              let i8 ← link.PAIR_KEY * i7
              if i5 = i8
              then
                let s14 ← lift (Array.to_slice (Array.make 1#usize [ party ]))
                let b2 ← key_share.Committee.holds val1 s14
                if b2
                then
                  let v ←
                    wire.Vector.of
                      field.Fp.Insts.Moulin_majority_fullFieldScalar
                      key_share.SHARE
                  let s15 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
                  let b3 ← wire.fits s15 share
                  if b3
                  then
                    let i9 ← key_share.SHARE_Q
                    let v1 ←
                      wire.Vector.of
                        field.Fq.Insts.Moulin_majority_fullFieldScalar i9
                    let s16 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
                    let b4 ← wire.fits s16 share_q
                    if b4
                    then
                      let s17 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice hash.Span) val
                          4#usize
                      let s18 ← hash.Span.of s17 bytes
                      let s19 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice hash.Span) val
                          5#usize
                      let s20 ← hash.Span.of s19 bytes
                      let o2 ← key_share.read_key s18 s20
                      let cf2 ←
                        core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
                      match cf2 with
                      | core.ops.control_flow.ControlFlow.Continue val2 =>
                        let a1 ← key_share.image val2
                        let s21 ←
                          core.array.Array.index (core.ops.index.IndexSlice
                            (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                            a1 ()
                        let s22 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice hash.Span)
                            val 6#usize
                        let s23 ← hash.Span.of s22 bytes
                        let b5 ←
                          core.cmp.impls.PartialEqShared.ne
                            (Slice.Insts.CoreCmpPartialEqSlice
                            core.cmp.PartialEqU8) s21 s23
                        if b5
                        then ok none
                        else
                          let keys ← key_share.with_own others party
                          let share1 ←
                            key_share.read_back
                              field.Fp.Insts.Moulin_majority_fullFieldScalar
                              share
                          let share_q1 ←
                            key_share.read_back
                              field.Fq.Insts.Moulin_majority_fullFieldScalar
                              share_q
                          let s24 ←
                            alloc.vec.Vec.index
                              (core.slice.index.SliceIndexUsizeSlice hash.Span)
                              val 7#usize
                          let s25 ← hash.Span.of s24 bytes
                          let origin ←
                            alloc.slice.Slice.to_vec core.clone.CloneU8 s25
                          let keys1 ← alloc.sync.Arc.new keys
                          let again ←
                            key_share.KeyShare.write
                              {
                                «name» := held,
                                committee := val1,
                                party,
                                key := val2,
                                origin,
                                share := share1,
                                share_q := share_q1,
                                keys := keys1
                              }
                          let v2 ←
                            secret.Secret.Insts.CoreOpsDerefDeref.deref
                              (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                              U8.Insts.ZeroizeDefaultIsZeroes) again
                          let v3 ←
                            secret.Secret.Insts.CoreOpsDerefDeref.deref
                              (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                              U8.Insts.ZeroizeDefaultIsZeroes) again
                          let i10 := alloc.vec.Vec.len v3
                          let i11 := Slice.len last
                          let i12 ← i10 - i11
                          let s26 ←
                            alloc.vec.Vec.index
                              (core.slice.index.SliceIndexRangeFromUsizeSlice
                              Std.U8) v2 { start := i12 }
                          let b6 ← link.same s26 last
                          if b6
                          then
                            ok (some
                              {
                                «name» := held,
                                committee := val1,
                                party,
                                key := val2,
                                origin,
                                share := share1,
                                share_q := share_q1,
                                keys := keys1
                              })
                          else ok none
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                          key_share.KeyShare residual
                    else ok none
                  else ok none
                else ok none
              else ok none
            else ok none
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              key_share.KeyShare residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          key_share.KeyShare residual
    else ok none

/-- [moulin_majority_full::key_share::public_key]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.public_key
  (report : Slice Std.U8) (committee : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← key_share.Committee.read committee
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← key_share.Report.on val report
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b := core.option.Option.is_none val1.old
      if b
      then
        let a ← fips.PublicKey.impl.bytes val1.key
        let s ← lift (Array.to_slice a)
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        ok (some v)
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U8) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [moulin_majority_full::key_share::reshared_key]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.reshared_key
  (report : Slice Std.U8) (committee : Slice Std.U8) (trusted : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← key_share.Report.read trusted
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← key_share.Committee.read committee
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o2 ← key_share.Report.on val1 report
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch val2.old
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let b ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 val3
              val.name
          if b
          then
            let a ← key_share.key_hash val2.key
            let a1 ← key_share.key_hash val.key
            let b1 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
            if b1
            then
              let a2 ← fips.PublicKey.impl.bytes val2.key
              let s ← lift (Array.to_slice a2)
              let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
              ok (some v)
            else ok none
          else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec Std.U8) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec Std.U8) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U8) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [moulin_majority_full::key_share::key_share_name]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.key_share_name
  (report : Slice Std.U8) : Result (Option (Array Std.U8 64#usize)) := do
  let o ← key_share.Report.read report
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => ok (some val.name)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array Std.U8 64#usize) residual

end moulin_majority_full
