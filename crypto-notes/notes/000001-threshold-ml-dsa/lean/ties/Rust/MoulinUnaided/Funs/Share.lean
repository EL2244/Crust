-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinCore.Models.Hash
import Rust.MoulinUnaided.Funs.Committee
import Rust.MoulinUnaided.Funs.Labels
import Rust.MoulinUnaided.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::share::{moulin_unaided::share::GroupKey}::key_file]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.GroupKey.key_file
  (self : share.GroupKey) (order : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let m ← moulin_core.fips.PublicKey.impl.matrix self.key
  let rho ← moulin_core.fips.Matrix.impl.rho m
  let s ← moulin_core.fips.PublicKey.impl.t self.key
  let t ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 255#u8 ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s1 ← lift (Array.to_slice self.committee)
  let a ← lift (core.num.U64.to_le_bytes order)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice self.name)
  let s4 ← lift (Array.to_slice rho)
  let s5 := alloc.vec.Vec.deref t
  let s6 ← lift (Array.to_slice (Array.make 5#usize [ s1, s2, s3, s4, s5 ]))
  let a1 ← moulin_core.hash.hash labels.HOLDS s6
  let s7 ← lift (Array.to_slice a1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s7

/-- [moulin_unaided::share::{impl core::clone::Clone for moulin_unaided::share::GroupKey}::clone]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.GroupKey.Insts.CoreCloneClone.clone
  (self : share.GroupKey) : Result share.GroupKey := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.committee
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.name
  let pk ← moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone self.key
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.crs_seed
  ok { committee := a, «name» := a1, key := pk, crs_seed := a2 }

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::keys_for]: loop body 0:
    Source: 'moulin/unaided/src/share.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.share.Share.keys_for_loop.body
  (self : share.Share) (signers : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some place =>
    let i ← Slice.index_usize signers place
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let «from» ← moulin_mpc.channel.PAIR_KEY * i2
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) keys
    let i3 ← moulin_mpc.channel.PAIR_KEY * place
    let i4 ← place + 1#usize
    let i5 ← moulin_mpc.channel.PAIR_KEY * i4
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v { start := i3, «end» := i5 }
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.keys
    let i6 ← «from» + moulin_mpc.channel.PAIR_KEY
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := «from», «end» := i6 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v2 := index_mut_back s2
    let keys1 := deref_mut_back v2
    ok (cont (iter1, keys1))

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::keys_for]: loop 0:
    Source: 'moulin/unaided/src/share.rs' -/
@[rust_loop]
def _root_.moulin_unaided.share.Share.keys_for_loop
  (iter : core.ops.range.Range Std.Usize) (self : share.Share)
  (signers : Slice Std.U8)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => share.Share.keys_for_loop.body self signers iter1
      keys1)
    (iter, keys)

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::keys_for]:
    Source: 'moulin/unaided/src/lib.rs' -/
def _root_.moulin_unaided.share.Share.keys_for
  (self : share.Share) (signers : Slice Std.U8) (places : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i ← moulin_mpc.channel.PAIR_KEY * places
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len signers
  share.Share.keys_for_loop { start := 0#usize, «end» := i1 } self signers keys

/-- [moulin_unaided::share::SHARE_Q]
    Source: 'moulin/unaided/src/share.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.share.SHARE_Q : Result Std.Usize := moulin_core.fips.LEN_L

/-- [moulin_unaided::share::SHARE_P]
    Source: 'moulin/unaided/src/share.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.share.SHARE_P : Std.Usize := 5895#usize

/-- [moulin_unaided::share::image]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.image
  (key : moulin_core.fips.PublicKey) : Result (Array Std.U8 64#usize) := do
  let m ← moulin_core.fips.PublicKey.impl.matrix key
  let s ← moulin_core.fips.PublicKey.impl.t key
  let i ← moulin_core.fips.LEN_L
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fq) s { «end» := i }
  let s2 ← moulin_core.fips.Matrix.times m s1
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v
  let v1 ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s3
  let s4 := alloc.vec.Vec.deref v1
  let s5 ← lift (Array.to_slice (Array.make 1#usize [ s4 ]))
  moulin_core.hash.hash labels.IMAGE s5

/-- [moulin_unaided::share::{moulin_unaided::share::GroupKey}::write]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.GroupKey.write
  (self : share.GroupKey) : Result (alloc.vec.Vec Std.U8) := do
  let m ← moulin_core.fips.PublicKey.impl.matrix self.key
  let rho ← moulin_core.fips.Matrix.impl.rho m
  let s ← moulin_core.fips.PublicKey.impl.t self.key
  let t ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s
  let s1 ← lift (Array.to_slice labels.NAME)
  let s2 ← lift (Array.to_slice self.committee)
  let s3 ← lift (Array.to_slice self.name)
  let s4 ← lift (Array.to_slice rho)
  let s5 := alloc.vec.Vec.deref t
  let a ← share.image self.key
  let s6 ← lift (Array.to_slice a)
  let s7 ← lift (Array.to_slice self.crs_seed)
  let s8 ←
    lift (Array.to_slice (Array.make 7#usize [ s1, s2, s3, s4, s5, s6, s7 ]))
  let s9 ← moulin_core.hash.encode s8
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s9
  let s10 := alloc.vec.Vec.deref v
  alloc.slice.Slice.to_vec core.clone.CloneU8 s10

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::write]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Share.write
  (self : share.Share) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.mod_p
  let s := alloc.vec.Vec.deref v
  let v1 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let mod_p ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.mod_q
  let s1 := alloc.vec.Vec.deref v2
  let v3 ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s1
  let mod_q ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v3
  let «public» ← share.GroupKey.write self.public
  let s2 := alloc.vec.Vec.deref «public»
  let s3 ← committee.Committee.bytes self.committee
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ self.index ]))
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) mod_p
  let s5 := alloc.vec.Vec.deref v4
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) mod_q
  let s6 := alloc.vec.Vec.deref v5
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.keys
  let s7 := alloc.vec.Vec.deref v6
  let s8 ←
    lift (Array.to_slice (Array.make 6#usize [ s2, s3, s4, s5, s6, s7 ]))
  let body ← moulin_core.hash.encode s8
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) body
  let i := alloc.vec.Vec.len v7
  let i1 ← i + 64#usize
  let v8 := alloc.vec.Vec.with_capacity Std.U8 i1
  let bytes ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v8
  let v9 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) body
  let s9 := alloc.vec.Vec.deref v9
  let bytes1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      U8.Insts.ZeroizeDefaultIsZeroes bytes s9
  let v10 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) body
  let s10 := alloc.vec.Vec.deref v10
  let s11 ← lift (Array.to_slice (Array.make 1#usize [ s10 ]))
  let a ← moulin_core.hash.hash labels.STORED s11
  let s12 ← lift (Array.to_slice a)
  moulin_core.secret.SecretVec.extend_from_slice
    U8.Insts.ZeroizeDefaultIsZeroes bytes1 s12

/-- [moulin_unaided::share::mark_bytes]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.mark_bytes
  (key_file : Slice Std.U8) (index : Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 254#u8 ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret key_file
  alloc.vec.Vec.push ret1 index

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::key_file]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Share.key_file
  (self : share.Share) : Result (alloc.vec.Vec Std.U8) := do
  let i ← committee.Committee.order self.committee
  share.GroupKey.key_file self.public i

/-- [moulin_unaided::share::{moulin_unaided::share::Mark}::of]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Mark.of (share1 : share.Share) : Result share.Mark := do
  let v ← share.Share.key_file share1
  let s := alloc.vec.Vec.deref v
  let v1 ← share.mark_bytes s share1.index
  ok { bytes := v1 }

/-- [moulin_unaided::share::marked]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.marked
  (step : moulin_mpc.session.Step share.Share) :
  Result (moulin_mpc.session.Step (share.Share × share.Mark))
  := do
  match step with
  | moulin_mpc.session.Step.Send message =>
    ok (moulin_mpc.session.Step.Send message)
  | moulin_mpc.session.Step.Listen => ok moulin_mpc.session.Step.Listen
  | moulin_mpc.session.Step.Store bytes message =>
    ok (moulin_mpc.session.Step.Store bytes message)
  | moulin_mpc.session.Step.Last message =>
    ok (moulin_mpc.session.Step.Last message)
  | moulin_mpc.session.Step.Done share1 =>
    let mark ← share.Mark.of share1
    ok (moulin_mpc.session.Step.Done (share1, mark))

/-- [moulin_unaided::share::key_hash]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.key_hash
  (key : moulin_core.fips.PublicKey) : Result (Array Std.U8 64#usize) := do
  let m ← moulin_core.fips.PublicKey.impl.matrix key
  let a ← moulin_core.fips.Matrix.impl.rho m
  let s ← lift (Array.to_slice a)
  let s1 ← moulin_core.fips.PublicKey.impl.t key
  let v ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s1
  let s2 := alloc.vec.Vec.deref v
  let a1 ← share.image key
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s, s2, s3 ]))
  moulin_core.hash.hash labels.KEY s4

/-- [moulin_unaided::share::{moulin_unaided::share::Consent}::names]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Consent.names
  (self : share.Consent) (sharing : Slice Std.U8) (index : Std.U8)
  (target : Array Std.U8 64#usize) :
  Result (core.result.Result Unit moulin_mpc.error.Abort)
  := do
  let s := alloc.vec.Vec.deref self.sharing
  let b ← moulin_mpc.channel.same s sharing
  let share1 ← if b
               then ok (self.index = index)
               else ok false
  let b1 : Bool ←
    if share1
    then
      do
      let s1 ← lift (Array.to_slice self.target)
      let s2 ← lift (Array.to_slice target)
      moulin_mpc.channel.same s1 s2
    else ok false
  moulin_mpc.error.check moulin_mpc.error.Abort.Task b1

/-- Trait implementation: [moulin_unaided::share::{impl core::clone::Clone for moulin_unaided::share::GroupKey}]
    Source: 'moulin/unaided/src/share.rs' -/
@[reducible]
def _root_.moulin_unaided.share.GroupKey.Insts.CoreCloneClone : core.clone.Clone share.GroupKey := {
  clone := share.GroupKey.Insts.CoreCloneClone.clone
}

/-- [moulin_unaided::share::{moulin_unaided::share::GroupKey}::public_key]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.GroupKey.public_key
  (self : share.GroupKey) : Result (Array Std.U8 1952#usize) := do
  moulin_core.fips.PublicKey.impl.bytes self.key

/-- [moulin_unaided::share::{moulin_unaided::share::GroupKey}::name]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.GroupKey.impl.name
  (self : share.GroupKey) : Result (Array Std.U8 64#usize) := do
  ok self.name

/-- [moulin_unaided::share::{moulin_unaided::share::GroupKey}::crs_seed]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.GroupKey.impl.crs_seed
  (self : share.GroupKey) : Result (Array Std.U8 64#usize) := do
  ok self.crs_seed

/-- [moulin_unaided::share::{moulin_unaided::share::GroupKey}::accepts_key_file]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.GroupKey.accepts_key_file
  (self : share.GroupKey) (committee1 : Array Std.U8 64#usize)
  (order : Std.U64) («name» : Array Std.U8 64#usize) (signature : Slice Std.U8)
  :
  Result Bool
  := do
  let pk ← moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone self.key
  let v ←
    share.GroupKey.key_file
      { self with committee := committee1, «name», key := pk } order
  let s := alloc.vec.Vec.deref v
  moulin_core.fips.PublicKey.verifies self.key s signature

/-- [moulin_unaided::share::{moulin_unaided::share::GroupKey}::read]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.GroupKey.read
  (bytes : Slice Std.U8) : Result (Option share.GroupKey) := do
  let o ← moulin_core.hash.spans bytes 7#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.hash.Span) val 3#usize
    let rho ← moulin_core.hash.Span.of s bytes
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.hash.Span) val 4#usize
    let t ← moulin_core.hash.Span.of s1 bytes
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.hash.Span) val 0#usize
    let s3 ← moulin_core.hash.Span.of s2 bytes
    let s4 ← lift (Array.to_slice labels.NAME)
    let b ← moulin_mpc.channel.same s3 s4
    if b
    then
      let i := Slice.len rho
      if i != 32#usize
      then ok none
      else
        let i1 ← moulin_core.fips.LEN_K
        let v ← moulin_core.pack.Vector.values_q i1
        let s5 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        let b1 ← moulin_core.pack.fits s5 t
        if b1
        then
          let seed := Array.repeat 32#usize 0#u8
          let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
          let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 rho
          let values ←
            moulin_core.pack.read_into
              moulin_core.field.Fq.Insts.Moulin_coreFieldScalar t
              (alloc.vec.Vec.new moulin_core.field.Fq)
          let seed1 := to_slice_mut_back s7
          let m ← moulin_core.fips.Matrix.expand seed1
          let key ← moulin_core.fips.PublicKey.new m values
          let a ← share.image key
          let s8 ← lift (Array.to_slice a)
          let s9 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              moulin_core.hash.Span) val 5#usize
          let s10 ← moulin_core.hash.Span.of s9 bytes
          let b2 ← moulin_mpc.channel.same s8 s10
          if b2
          then
            let s11 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_core.hash.Span) val 1#usize
            let s12 ← moulin_core.hash.Span.of s11 bytes
            let o1 ← moulin_core.hash.digest s12
            let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let s13 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  moulin_core.hash.Span) val 2#usize
              let s14 ← moulin_core.hash.Span.of s13 bytes
              let o2 ← moulin_core.hash.digest s14
              let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let s15 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    moulin_core.hash.Span) val 6#usize
                let s16 ← moulin_core.hash.Span.of s15 bytes
                let o3 ← moulin_core.hash.digest s16
                let cf3 ←
                  core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  ok (some
                    { committee := val1, «name» := val2, key, crs_seed := val3
                    })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                    share.GroupKey residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  share.GroupKey residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                share.GroupKey residual
          else ok none
        else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      share.GroupKey residual

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::group_key]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Share.group_key (self : share.Share) : Result share.GroupKey := do
  ok self.public

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::committee]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Share.impl.committee
  (self : share.Share) : Result committee.Committee := do
  ok self.committee

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::index]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Share.impl.index (self : share.Share) : Result Std.U8 := do
  ok self.index

/-- [moulin_unaided::share::PUBLIC_BYTES]
    Source: 'moulin/unaided/src/share.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.share.PUBLIC_BYTES : Result Std.Usize := do
  let i ← moulin_core.fips.LEN_K
  let v ← moulin_core.pack.Vector.values_q i
  let i1 ← moulin_core.pack.Vector.len v
  316#usize + i1

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::read]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Share.read
  (committee1 : committee.Committee) (bytes : Slice Std.U8) :
  Result (Option share.Share)
  := do
  let i := Slice.len bytes
  if i < 64#usize
  then ok none
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - 64#usize
    let body ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := i2 }
    let s ← lift (Array.to_slice (Array.make 1#usize [ body ]))
    let a ← moulin_core.hash.hash labels.STORED s
    let s1 ← lift (Array.to_slice a)
    let i3 := Slice.len body
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := i3 }
    let b ← moulin_mpc.channel.same s1 s2
    if b
    then
      let v ← moulin_core.pack.Vector.values share.SHARE_P
      let i4 ← share.SHARE_Q
      let v1 ← moulin_core.pack.Vector.values_q i4
      let i5 ← committee.Committee.size committee1
      let keys ← moulin_mpc.channel.PAIR_KEY * i5
      let «public» ← share.PUBLIC_BYTES
      let s3 ← committee.Committee.bytes committee1
      let i6 := Slice.len s3
      let v2 ← Array.index_usize (Array.make 2#usize [ v, v1 ]) 0#usize
      let i7 ← moulin_core.pack.Vector.len v2
      let v3 ← Array.index_usize (Array.make 2#usize [ v, v1 ]) 1#usize
      let i8 ← moulin_core.pack.Vector.len v3
      let s4 ←
        lift (Array.to_slice
          (Array.make 6#usize [ «public», i6, 1#usize, i7, i8, keys ]))
      let o ← moulin_core.hash.spans_as body s4
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) val 0#usize
        let s6 ← moulin_core.hash.Span.of s5 body
        let o1 ← share.GroupKey.read s6
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s7 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              moulin_core.hash.Span) val 2#usize
          let s8 ← moulin_core.hash.Span.of s7 body
          let index ← Slice.index_usize s8 0#usize
          let s9 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              moulin_core.hash.Span) val 1#usize
          let s10 ← moulin_core.hash.Span.of s9 body
          let s11 ← committee.Committee.bytes committee1
          let b1 ← moulin_mpc.channel.same s10 s11
          let (public1, placed) ←
            if b1
            then
              do
              let a1 ← committee.Committee.hash committee1
              let placed1 ←
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                  val1.committee a1
              ok (val1, placed1)
            else ok (val1, false)
          let s12 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice
              moulin_core.pack.Vector)) (Array.make 2#usize [ v, v1 ])
              { «end» := 1#usize }
          let s13 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              moulin_core.hash.Span) val 3#usize
          let s14 ← moulin_core.hash.Span.of s13 body
          let b2 ← moulin_core.pack.fits s12 s14
          let formed : Bool ←
            if b2
            then
              do
              let s15 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFromUsizeSlice
                  moulin_core.pack.Vector)) (Array.make 2#usize [ v, v1 ])
                  { start := 1#usize }
              let s16 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  moulin_core.hash.Span) val 4#usize
              let s17 ← moulin_core.hash.Span.of s16 body
              moulin_core.pack.fits s15 s17
            else ok false
          if placed
          then
            if formed
            then
              if index = 0#u8
              then ok none
              else
                let i9 ← lift (UScalar.cast .Usize index)
                let i10 ← committee.Committee.size committee1
                if i9 > i10
                then ok none
                else
                  let v4 :=
                    alloc.vec.Vec.with_capacity moulin_core.field.Fp
                      share.SHARE_P
                  let mod_p ←
                    moulin_core.secret.Secret.new
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
                  let i11 ← share.SHARE_Q
                  let v5 :=
                    alloc.vec.Vec.with_capacity moulin_core.field.Fq i11
                  let mod_q ←
                    moulin_core.secret.Secret.new
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v5
                  let s15 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      moulin_core.hash.Span) val 3#usize
                  let s16 ← moulin_core.hash.Span.of s15 body
                  let (v6, deref_mut_back) ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mod_p
                  let v7 ←
                    moulin_core.pack.read_into
                      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s16 v6
                  let s17 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      moulin_core.hash.Span) val 4#usize
                  let s18 ← moulin_core.hash.Span.of s17 body
                  let (v8, deref_mut_back1) ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) mod_q
                  let v9 ←
                    moulin_core.pack.read_into
                      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s18 v8
                  let s19 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      moulin_core.hash.Span) val 5#usize
                  let s20 ← moulin_core.hash.Span.of s19 body
                  let v10 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s20
                  let keys1 ←
                    moulin_core.secret.Secret.new
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      U8.Insts.ZeroizeDefaultIsZeroes) v10
                  let c ←
                    committee.Committee.Insts.CoreCloneClone.clone committee1
                  let mod_p1 := deref_mut_back v7
                  let mod_q1 := deref_mut_back1 v9
                  ok (some
                    {
                      «public» := public1,
                      committee := c,
                      index,
                      mod_p := mod_p1,
                      mod_q := mod_q1,
                      keys := keys1
                    })
            else ok none
          else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            share.Share residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          share.Share residual
    else ok none

/-- [moulin_unaided::share::{impl core::clone::Clone for moulin_unaided::share::Mark}::clone]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Mark.Insts.CoreCloneClone.clone
  (self : share.Mark) : Result share.Mark := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.bytes
  ok { bytes := v }

/-- Trait implementation: [moulin_unaided::share::{impl core::clone::Clone for moulin_unaided::share::Mark}]
    Source: 'moulin/unaided/src/share.rs' -/
@[reducible]
def _root_.moulin_unaided.share.Mark.Insts.CoreCloneClone : core.clone.Clone share.Mark := {
  clone := share.Mark.Insts.CoreCloneClone.clone
}

/-- [moulin_unaided::share::MARK]
    Source: 'moulin/unaided/src/share.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.share.MARK : Std.Usize := 67#usize

/-- [moulin_unaided::share::MARK_TAG]
    Source: 'moulin/unaided/src/share.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.share.MARK_TAG : Std.Usize := 32#usize

/-- [moulin_unaided::share::mark_tag]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.mark_tag
  (identity : committee.Identity) (bytes : Slice Std.U8) :
  Result (moulin_core.secret.Secret (Array Std.U8 32#usize))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) identity.coins
  let s := alloc.vec.Vec.deref v
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ bytes ]))
  let s2 ← moulin_core.hash.prf s labels.MARK s1
  let (a, _) ← moulin_core.hash.Stream.bytes 32#usize s2
  moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [moulin_unaided::share::{moulin_unaided::share::Mark}::write]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Mark.write
  (self : share.Mark) (identity : committee.Identity) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref self.bytes
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 := alloc.vec.Vec.deref self.bytes
  let s2 ← share.mark_tag identity s1
  let a ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) s2
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
  let s4 := alloc.vec.Vec.deref out1
  ct.open_slice core.marker.CopyU8 s4
  ok out1

/-- [moulin_unaided::share::{moulin_unaided::share::Mark}::read]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Mark.read
  (identity : committee.Identity) (stored : Slice Std.U8) :
  Result (Option share.Mark)
  := do
  let i := Slice.len stored
  let i1 ← share.MARK + share.MARK_TAG
  if i = i1
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) stored
        { «end» := share.MARK }
    let s1 ← share.mark_tag identity s
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) s1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) stored
        { start := share.MARK }
    let b ← moulin_mpc.channel.same s2 s3
    if b
    then
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) stored
          { «end» := share.MARK }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
      ok (some { bytes := v })
    else ok none
  else ok none

/-- [moulin_unaided::share::{moulin_unaided::share::Mark}::fits]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Mark.fits
  (self : share.Mark) (key_file : Slice Std.U8) (index : Std.U8) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.bytes
  let v ← share.mark_bytes key_file index
  let s1 := alloc.vec.Vec.deref v
  moulin_mpc.channel.same s s1

/-- [moulin_unaided::share::{impl core::clone::Clone for moulin_unaided::share::Consent}::clone]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Consent.Insts.CoreCloneClone.clone
  (self : share.Consent) : Result share.Consent := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.sharing
  let i ← lift (core.clone.impls.CloneU8.clone self.index)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.target
  ok { sharing := v, index := i, target := a }

/-- Trait implementation: [moulin_unaided::share::{impl core::clone::Clone for moulin_unaided::share::Consent}]
    Source: 'moulin/unaided/src/share.rs' -/
@[reducible]
def _root_.moulin_unaided.share.Consent.Insts.CoreCloneClone : core.clone.Clone share.Consent := {
  clone := share.Consent.Insts.CoreCloneClone.clone
}

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::from_parts]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Share.from_parts
  («public» : share.GroupKey) (committee1 : committee.Committee)
  (index : Std.U8)
  (mod_p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (mod_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result share.Share
  := do
  ok { «public», committee := committee1, index, mod_p, mod_q, keys }

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::mod_p]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Share.impl.mod_p
  (self : share.Share) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  ok self.mod_p

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::mod_q]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Share.impl.mod_q
  (self : share.Share) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  ok self.mod_q

/-- [moulin_unaided::share::{moulin_unaided::share::Share}::pair_keys]:
    Source: 'moulin/unaided/src/share.rs' -/
def _root_.moulin_unaided.share.Share.pair_keys
  (self : share.Share) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  ok self.keys

end moulin_unaided
