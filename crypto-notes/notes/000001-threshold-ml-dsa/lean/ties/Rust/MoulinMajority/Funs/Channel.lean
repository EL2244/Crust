-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinCore.Models.Hash
import Rust.MoulinMajority.Funs.AllocSrcVecMod
import Rust.MoulinMajority.Funs.ChannelSame
import Rust.MoulinMajority.Funs.Committee
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Lib
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.Wire
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
import Rust.Std.Extra.Str
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::channel::COMMITMENT]
    Source: 'moulin/majority/src/channel.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.channel.COMMITMENT : Std.Usize := 192#usize

/-- [moulin_majority::channel::entry]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.entry
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let v ← moulin_core.pack.write_values moulin_corefieldScalarInst values
  moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
    U8.Insts.ZeroizeDefaultIsZeroes) v

/-- [moulin_majority::channel::empty]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.empty
  : Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) := do
  moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
    U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority::channel::single]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.single
  (field : wire.Field)
  (entry : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let fields ← alloc.vec.Vec.push (alloc.vec.Vec.new wire.Field) field
  let entries ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (moulin_core.secret.Secret
      (alloc.vec.Vec Std.U8))) entry
  ok (fields, entries)

/-- [moulin_majority::channel::source]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.source
  (seed : Array Std.U8 64#usize) (purpose : Std.U64) :
  Result moulin_core.hash.Stream
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let a ← lift (core.num.U64.to_le_bytes purpose)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  moulin_core.hash.g suite.SOURCE s3

/-- [moulin_majority::channel::lower_first]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.lower_first
  (a : Std.Usize) (b : Std.Usize) : Result (Array Std.Usize 2#usize) := do
  if a < b
  then ok (Array.make 2#usize [ a, b ])
  else ok (Array.make 2#usize [ b, a ])

/-- [moulin_majority::channel::key_commitment]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.key_commitment
  (group1 : group.Group) (session : Array Std.U8 64#usize) (a : Std.Usize)
  (b : Std.Usize) (key1 : Slice Std.U8) :
  Result (Array Std.U8 192#usize)
  := do
  let a1 ← channel.lower_first a b
  let low ← Array.index_usize a1 0#usize
  let high ← Array.index_usize a1 1#usize
  let s ← lift (Array.to_slice session)
  let a2 ← group.Group.number group1 low
  let s1 ← lift (Array.to_slice a2)
  let a3 ← group.Group.number group1 high
  let s2 ← lift (Array.to_slice a3)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← moulin_core.hash.g_under key1 suite.KEY_HASH s3
  let (a4, _) ← moulin_core.hash.Stream.bytes 192#usize s4
  ok a4

/-- [moulin_majority::channel::key_commitments]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.key_commitments_loop.body
  (group1 : group.Group) (session : Array Std.U8 64#usize) (place : Std.Usize)
  (keys : Slice Std.U8) (partners : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← committee.KEY * k
    let i1 ← k + 1#usize
    let i2 ← committee.KEY * i1
    let key1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) keys { start := i, «end» := i2 }
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let a ← channel.key_commitment group1 session place i3 key1
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [moulin_majority::channel::key_commitments]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.key_commitments_loop
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (session : Array Std.U8 64#usize) (place : Std.Usize) (keys : Slice Std.U8)
  (partners : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => channel.key_commitments_loop.body group1 session
      place keys partners iter1 out1)
    (iter, out)

/-- [moulin_majority::channel::key_commitments]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.key_commitments
  (group1 : group.Group) (session : Array Std.U8 64#usize) (place : Std.Usize)
  (keys : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let partners ← group.Group.partners group1 place
  let i := alloc.vec.Vec.len partners
  channel.key_commitments_loop { start := 0#usize, «end» := i } group1 session
    place keys partners (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority::channel::chained]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.chained
  (view : Array Std.U8 64#usize) (common : Slice Std.U8) (tail : Slice Std.U8)
  :
  Result (Array Std.U8 64#usize)
  := do
  let b ← core.slice.Slice.is_empty tail
  if b
  then
    let s ← lift (Array.to_slice view)
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, common ]))
    moulin_core.hash.hash suite.VIEW s1
  else
    let s ← lift (Array.to_slice view)
    let s1 ← lift (Array.to_slice (Array.make 3#usize [ s, common, tail ]))
    moulin_core.hash.hash suite.VIEW s1

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::new]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.new
  (group1 : group.Group) (me : Std.Usize)
  (pair_keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result channel.Channel
  := do
  let session_keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  ok
    {
      group := group1,
      me,
      session := a,
      view := a1,
      round := 1#usize,
      pair_keys,
      tail := (alloc.vec.Vec.new Std.U8),
      session_keys,
      fields := (alloc.vec.Vec.new wire.Field),
      listed :=
        (alloc.vec.Vec.new (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    }

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::follower]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.follower
  (group1 : group.Group) : Result channel.Channel := do
  let me ← group.Group.size group1
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  channel.Channel.new group1 me s

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::replay]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.replay_loop.body
  (disclosed : Slice Std.U8) (partners : alloc.vec.Vec Std.Usize)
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
  | some k =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) keys
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let i1 ← committee.KEY * i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let i3 ← i2 + 1#usize
    let i4 ← committee.KEY * i3
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v { start := i1, «end» := i4 }
    let i5 ← committee.KEY * k
    let i6 ← k + 1#usize
    let i7 ← committee.KEY * i6
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) disclosed { start := i5, «end» := i7 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v1 := index_mut_back s2
    let keys1 := deref_mut_back v1
    ok (cont (iter1, keys1))

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::replay]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.replay_loop
  (iter : core.ops.range.Range Std.Usize) (disclosed : Slice Std.U8)
  (partners : alloc.vec.Vec Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => channel.Channel.replay_loop.body disclosed partners
      iter1 keys1)
    (iter, keys)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::replay]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.replay
  (group1 : group.Group) (me : Std.Usize) (disclosed : Slice Std.U8) :
  Result channel.Channel
  := do
  let partners ← group.Group.partners group1 me
  let i ← group.Group.size group1
  let i1 ← committee.KEY * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i2 := alloc.vec.Vec.len partners
  let keys1 ←
    channel.Channel.replay_loop { start := 0#usize, «end» := i2 } disclosed
      partners keys
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let channel1 ← channel.Channel.new group1 me s
  ok { channel1 with session_keys := keys1 }

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::rest]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.rest
  (self : channel.Channel) : Result channel.Channel := do
  let g ← group.Group.Insts.CoreCloneClone.clone self.group
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.pair_keys
  let s := alloc.vec.Vec.deref v
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let rest ← channel.Channel.new g self.me s1
  ok { rest with session := self.session, view := self.view }

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::branch]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.branch
  (self : channel.Channel) (attempts : Slice Std.U8) (message : Slice Std.U8)
  (kind : Slice Std.U8) :
  Result channel.Channel
  := do
  let branch ← channel.Channel.rest self
  let b ← core.slice.Slice.is_empty kind
  if b
  then
    let s ← lift (Array.to_slice self.view)
    let s1 ←
      lift (Array.to_slice (Array.make 3#usize [ s, attempts, message ]))
    let a ← moulin_core.hash.hash suite.SIGN s1
    ok { branch with view := a }
  else
    let s ← lift (Array.to_slice self.view)
    let s1 ←
      lift (Array.to_slice (Array.make 4#usize [ s, attempts, message, kind ]))
    let a ← moulin_core.hash.hash suite.SIGN s1
    ok { branch with view := a }

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::is_party]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.is_party (self : channel.Channel) : Result Bool := do
  let i ← group.Group.size self.group
  ok (self.me < i)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::among]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.among
  (self : channel.Channel) (places : Slice Std.Usize) : Result Bool := do
  group.has places self.me

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::fields]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.impl.fields
  (self : channel.Channel) : Result (Slice wire.Field) := do
  ok (alloc.vec.Vec.deref self.fields)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::pair_key]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.pair_key
  (self : channel.Channel) (other : Std.Usize) : Result (Slice Std.U8) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.pair_keys
  let i ← committee.KEY * other
  let i1 ← other + 1#usize
  let i2 ← committee.KEY * i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := i, «end» := i2 }

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::tag]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.tag
  (self : channel.Channel) («name» : Slice Std.U8) (i : Std.Usize)
  (j : Std.Usize) (x : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.pair_keys
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then ok (Array.repeat 32#usize 0#u8)
  else
    let other ← if i = self.me
                then ok j
                else ok i
    let «from» ← group.Group.part self.group i
    let «to» ← group.Group.part self.group j
    let s ← channel.Channel.pair_key self other
    let s1 := alloc.vec.Vec.deref «from»
    let s2 := alloc.vec.Vec.deref «to»
    let s3 ← lift (Array.to_slice self.view)
    let s4 ←
      lift (Array.to_slice (Array.make 5#usize [ «name», s1, s2, s3, x ]))
    let s5 ← moulin_core.hash.prf s suite.ECHO s4
    let (a, _) ← moulin_core.hash.Stream.bytes 32#usize s5
    ok a

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::tags]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.tags_loop.body
  (k : group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.U8) (i4 : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i5 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec wire.Field)
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (v6 : alloc.vec.Vec Std.U8) (entry : Slice Std.U8)
  («to» : alloc.vec.Vec Std.Usize) (spread : Bool)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (row : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (message : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some r =>
    let x ←
      if spread
      then
        do
        let v7 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) rows
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            «to» r
        let i7 ← row * i6
        let i8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            «to» r
        let i9 ← i8 + 1#usize
        let i10 ← row * i9
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v7 { start := i7, «end» := i10 }
      else ok entry
    let s2 := alloc.vec.Vec.deref v6
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «to» r
    let a2 ←
      channel.Channel.tag
        {
          group :=
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders := v1,
              joining := v2
            },
          me := i4,
          session := a,
          view := a1,
          round := i5,
          pair_keys := s,
          tail := v3,
          session_keys := s1,
          fields := v4,
          listed := v5
        } s2 i4 i6 x
    let s3 ← lift (Array.to_slice a2)
    let message1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes message s3
    ok (cont (iter1, message1))

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::tags]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.tags_loop
  (iter : core.ops.range.Range Std.Usize) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (i5 : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec wire.Field)
  (v5 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (v6 : alloc.vec.Vec Std.U8) (entry : Slice Std.U8)
  (message : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  («to» : alloc.vec.Vec Std.Usize) (spread : Bool)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (row : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, message1) => channel.Channel.tags_loop.body k v i i1 i2 i3 v1
      v2 i4 a a1 i5 s v3 s1 v4 v5 v6 entry «to» spread rows row iter1 message1)
    (iter, message)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::tags]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.tags
  (self : channel.Channel) (field : wire.Field) (entry : Slice Std.U8)
  (message : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let «to» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) field.to self.me
  let spread ←
    wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Spread
  let rows ←
    if spread
    then wire.Field.spread field self.group entry
    else
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) rows
  let i := alloc.vec.Vec.len v
  let i1 := alloc.vec.Vec.len self.group.old
  let row ← i / i1
  let i2 := alloc.vec.Vec.len «to»
  channel.Channel.tags_loop { start := 0#usize, «end» := i2 } self.group.kind
    self.group.old self.group.new self.group.f self.group.new_f self.group.k
    self.group.holders self.group.joining self.me self.session self.view
    self.round self.pair_keys self.tail self.session_keys self.fields
    self.listed field.name entry message «to» spread rows row

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::send]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.send_loop.body
  (self : channel.Channel) (fields : alloc.vec.Vec wire.Field)
  (entries : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize)
  (message : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) (channel.Channel ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, message))
  | some n =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields n
    let s := alloc.vec.Vec.deref f.from
    let b ← channel.Channel.among self s
    if b
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) entries n
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) s1
      let i := alloc.vec.Vec.len v
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          fields n
      let v1 ← wire.Field.sent f1 self.me
      let s2 := alloc.vec.Vec.deref v1
      let i1 ← moulin_core.pack.len s2
      massert (i = i1)
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) entries n
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) s3
      let s4 := alloc.vec.Vec.deref v2
      let message1 ←
        moulin_core.secret.SecretVec.extend_from_slice
          U8.Insts.ZeroizeDefaultIsZeroes message s4
      let f2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          fields n
      let i2 ← wire.Field.tags f2 self.me
      if i2 > 0#usize
      then
        let f3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            wire.Field) fields n
        let s5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) entries n
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) s5
        let s6 := alloc.vec.Vec.deref v3
        let message2 ← channel.Channel.tags self f3 s6 message1
        ok (cont (iter1, message2))
      else ok (cont (iter1, message1))
    else ok (cont (iter1, message))

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::send]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.send_loop
  (iter : core.ops.range.Range Std.Usize) (self : channel.Channel)
  (fields : alloc.vec.Vec wire.Field)
  (entries : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (message : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (channel.Channel × (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, message1) => channel.Channel.send_loop.body self fields
      entries iter1 message1)
    (iter, message)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::send]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.send
  (self : channel.Channel)
  (p : ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
  (alloc.vec.Vec Std.U8))))) :
  Result ((alloc.vec.Vec Std.U8) × channel.Channel)
  := do
  let (fields, entries) := p
  let message ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let i := alloc.vec.Vec.len fields
  let (self1, message1) ←
    channel.Channel.send_loop { start := 0#usize, «end» := i } self fields
      entries message
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) message1
  let s := alloc.vec.Vec.deref v
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  ok (v1, { self1 with fields, listed := entries })

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::tag_fails]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.tag_fails
  (self : channel.Channel) (landed : wire.Landed) (n : Std.Usize)
  (i : Std.Usize) (piece : Slice Std.U8) :
  Result Bool
  := do
  let field ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      landed.fields n
  let i1 := Slice.len piece
  let i2 ← i1 - wire.TAG
  let (row, tag) ← core.slice.Slice.split_at piece i2
  let b ← wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Echo
  if b
  then
    let s := alloc.vec.Vec.deref field.name
    let s1 ← wire.Landed.entry landed n i
    let a ← channel.Channel.tag self s i self.me s1
    let s2 ← lift (Array.to_slice a)
    let b1 ← channel.same s2 tag
    ok (¬ b1)
  else
    let s := alloc.vec.Vec.deref field.name
    let a ← channel.Channel.tag self s i self.me row
    let s1 ← lift (Array.to_slice a)
    let b1 ← channel.same s1 tag
    ok (¬ b1)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::false_tag]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.false_tag_loop.body
  (g : group.Group) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (v3 : alloc.vec.Vec wire.Field) (c : wire.Cut) (c1 : wire.Cut)
  (n : Std.Usize) (least : Std.Usize) (sources : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some s2 =>
    let s3 ← wire.Cut.at c1 n
    let i2 := Slice.len s3
    let i3 := alloc.vec.Vec.len sources
    let i4 ← i2 / i3
    let piece ←
      wire.Landed.piece { fields := v3, common := c, «private» := c1 } n s2 i4
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        sources s2
    if i5 >= least
    then
      let i6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          sources s2
      let b ←
        channel.Channel.tag_fails
          {
            group := g,
            me := i,
            session := a,
            view := a1,
            round := i1,
            pair_keys := s,
            tail := v,
            session_keys := s1,
            fields := v1,
            listed := v2
          } { fields := v3, common := c, «private» := c1 } n i6 piece
      if b
      then
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            sources s2
        let first1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize first i7
        ok (cont (iter1, first1))
      else ok (cont (iter1, first))
    else ok (cont (iter1, first))

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::false_tag]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.false_tag_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (v3 : alloc.vec.Vec wire.Field) (c : wire.Cut) (c1 : wire.Cut)
  (n : Std.Usize) (least : Std.Usize) (sources : alloc.vec.Vec Std.Usize)
  (first : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, first1) => channel.Channel.false_tag_loop.body g i a a1 i1 s v
      s1 v1 v2 v3 c c1 n least sources iter1 first1)
    (iter, first)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::false_tag]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.false_tag
  (self : channel.Channel) (landed : wire.Landed) (n : Std.Usize)
  (least : Std.Usize) :
  Result Std.Usize
  := do
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      landed.fields n
  let sources ← wire.Field.sources f self.me
  let first ← group.Group.size self.group
  let i := alloc.vec.Vec.len sources
  channel.Channel.false_tag_loop { start := 0#usize, «end» := i } self.group
    self.me self.session self.view self.round self.pair_keys self.tail
    self.session_keys self.fields self.listed landed.fields landed.common
    landed.private n least sources first

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::pair_keys_due]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.pair_keys_due (self : channel.Channel) : Result Bool := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.pair_keys
  let b ← alloc.vec.Vec.is_empty Global v
  ok (¬ b)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::test]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.test_loop.body
  (g : group.Group) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (listed : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (landed : wire.Landed) (iter : core.ops.range.Range Std.Usize) (kept : Bool)
  (blamed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    (wire.Landed × Bool × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (landed, kept, blamed))
  | some n =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        landed.fields n
    let b ← wire.Route.Insts.CoreCmpPartialEqRoute.eq f.route wire.Route.List
    let (kept1, iter2) ←
      if b
      then
        do
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            wire.Field) landed.fields n
        let s2 := alloc.vec.Vec.deref f1.from
        let b1 ←
          channel.Channel.among
            {
              group := g,
              me := i,
              session := a,
              view := a1,
              round := i1,
              pair_keys := s,
              tail := v,
              session_keys := s1,
              fields := v1,
              listed := v2
            } s2
        if b1
        then
          let b2 : Bool ←
            if kept
            then
              do
              let s3 ← wire.Landed.entry landed n i
              let s4 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) listed n
              let v3 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s4
              let s5 := alloc.vec.Vec.deref v3
              channel.same s3 s5
            else ok false
          ok (b2, iter1)
        else ok (kept, iter1)
      else
        do
        let b1 ←
          wire.Route.Insts.CoreCmpPartialEqRoute.eq f.route wire.Route.Echo
        if b1
        then
          let f1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              wire.Field) landed.fields n
          let s2 := alloc.vec.Vec.deref f1.from
          let b2 ←
            channel.Channel.among
              {
                group := g,
                me := i,
                session := a,
                view := a1,
                round := i1,
                pair_keys := s,
                tail := v,
                session_keys := s1,
                fields := v1,
                listed := v2
              } s2
          if b2
          then
            let b3 : Bool ←
              if kept
              then
                do
                let s3 ← wire.Landed.entry landed n i
                let s4 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) listed
                    n
                let v3 ←
                  moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                    U8.Insts.ZeroizeDefaultIsZeroes) s4
                let s5 := alloc.vec.Vec.deref v3
                channel.same s3 s5
              else ok false
            ok (b3, iter1)
          else ok (kept, iter1)
        else ok (kept, iter1)
    let b1 ← wire.Route.Insts.CoreCmpPartialEqRoute.eq f.route wire.Route.Echo
    if b1
    then
      let i2 ←
        channel.Channel.false_tag
          {
            group := g,
            me := i,
            session := a,
            view := a1,
            round := i1,
            pair_keys := s,
            tail := v,
            session_keys := s1,
            fields := v1,
            listed := v2
          } landed n 0#usize
      let blamed1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize blamed i2
      ok (cont (iter2, kept1, blamed1))
    else
      let b2 ←
        wire.Route.Insts.CoreCmpPartialEqRoute.eq f.route wire.Route.Spread
      if b2
      then
        let i2 ←
          channel.Channel.false_tag
            {
              group := g,
              me := i,
              session := a,
              view := a1,
              round := i1,
              pair_keys := s,
              tail := v,
              session_keys := s1,
              fields := v1,
              listed := v2
            } landed n 0#usize
        let blamed1 ←
          core.cmp.Ord.min.trait_default core.cmp.OrdUsize blamed i2
        ok (cont (iter2, kept1, blamed1))
      else ok (cont (iter2, kept1, blamed))

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::test]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.test_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (listed : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (landed : wire.Landed) (kept : Bool) (blamed : Std.Usize) :
  Result (wire.Landed × Bool × Std.Usize)
  := do
  loop
    (fun (iter1, kept1, blamed1) => channel.Channel.test_loop.body g i a a1 i1
      s v s1 v1 v2 listed landed iter1 kept1 blamed1)
    (iter, kept, blamed)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::test]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.test
  (self : channel.Channel) (incoming : Slice Std.U8) :
  Result ((core.result.Result wire.Landed Abort) × channel.Channel)
  := do
  let (fields, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault wire.Field)
      self.fields
  let (listed, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
      (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))) self.listed
  let b ← alloc.vec.Vec.is_empty Global fields
  let r ← require (¬ b) Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← wire.Landed.cut fields self.group self.me incoming
    match o with
    | none =>
      ok (core.result.Result.Err Abort.Malformed,
        { self with fields := v, listed := v1 })
    | some landed =>
      let blamed ← group.Group.size self.group
      let b1 ←
        channel.Channel.pair_keys_due { self with fields := v, listed := v1 }
      let (landed1, i) ←
        if b1
        then let i1 := alloc.vec.Vec.len landed.fields
             ok (landed, i1)
        else ok (landed, 0#usize)
      let (landed2, kept, blamed1) ←
        channel.Channel.test_loop { start := 0#usize, «end» := i } self.group
          self.me self.session self.view self.round self.pair_keys self.tail
          self.session_keys v v1 listed landed1 true blamed
      let r1 ← require kept Abort.OwnEntryChanged
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i1 ← group.Group.size self.group
        if blamed1 = i1
        then
          ok (core.result.Result.Ok landed2,
            { self with fields := v, listed := v1 })
        else
          let b2 ←
            group.Kind.Insts.CoreCmpPartialEqKind.eq self.group.kind
              group.Kind.Plain
          if b2
          then
            let a ← group.Group.number self.group blamed1
            let i2 ← Array.index_usize a 0#usize
            ok (core.result.Result.Err (Abort.Complaint i2),
              { self with fields := v, listed := v1 })
          else
            let b3 ←
              group.Kind.Insts.CoreCmpPartialEqKind.eq self.group.kind
                group.Kind.Packed
            if b3
            then
              let a ← group.Group.number self.group blamed1
              let i2 ← Array.index_usize a 0#usize
              ok (core.result.Result.Err (Abort.Complaint i2),
                { self with fields := v, listed := v1 })
            else
              ok (core.result.Result.Err Abort.FalseTag,
                { self with fields := v, listed := v1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            wire.Landed (core.convert.FromSame Abort) residual
        ok (r2, { self with fields := v, listed := v1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        wire.Landed (core.convert.FromSame Abort) residual
    ok (r1, { self with fields := v, listed := v1 })

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::open]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.open
  (self : channel.Channel) (task : committee.Task) (incoming : Slice Std.U8) :
  Result ((core.result.Result wire.Landed Abort) × channel.Channel)
  := do
  let (r, self1) ← channel.Channel.test self incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← wire.Cut.at val.common 0#usize
    let a ← committee.Task.session task s
    let s1 ← wire.Cut.all val.common
    let s2 := alloc.vec.Vec.deref self1.tail
    let a1 ← channel.chained a s1 s2
    ok (core.result.Result.Ok val,
      { self1 with session := a, view := a1, round := 2#usize })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        wire.Landed (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::take]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.take
  (self : channel.Channel) (incoming : Slice Std.U8) :
  Result ((core.result.Result wire.Landed Abort) × channel.Channel)
  := do
  let (r, self1) ← channel.Channel.test self incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← wire.Cut.all val.common
    let s1 := alloc.vec.Vec.deref self1.tail
    let a ← channel.chained self1.view s s1
    let i ← self1.round + 1#usize
    ok (core.result.Result.Ok val, { self1 with view := a, round := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        wire.Landed (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::session_key]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.session_key
  (self : channel.Channel) (other : Std.Usize) :
  Result (moulin_core.secret.Secret (Array Std.U8 64#usize))
  := do
  let a ← channel.lower_first self.me other
  let low ← Array.index_usize a 0#usize
  let high ← Array.index_usize a 1#usize
  let low1 ← group.Group.part self.group low
  let high1 ← group.Group.part self.group high
  let s ← channel.Channel.pair_key self other
  let s1 ← lift (Array.to_slice self.session)
  let s2 := alloc.vec.Vec.deref low1
  let s3 := alloc.vec.Vec.deref high1
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let s5 ← moulin_core.hash.prf s suite.SESSION_KEY s4
  let (a1, _) ← moulin_core.hash.Stream.bytes 64#usize s5
  moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::derive_session_keys]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.derive_session_keys_loop.body
  (g : group.Group) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (partners : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let key1 ←
      channel.Channel.session_key
        {
          group := g,
          me := i,
          session := a,
          view := a1,
          round := i1,
          pair_keys := s,
          tail := v,
          session_keys := s1,
          fields := v1,
          listed := v2
        } i2
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) keys
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let i4 ← committee.KEY * i3
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let i6 ← i5 + 1#usize
    let i7 ← committee.KEY * i6
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v3 { start := i4, «end» := i7 }
    let a2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key1
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
    let v4 := index_mut_back s4
    let keys1 := deref_mut_back v4
    ok (cont (iter1, keys1))

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::derive_session_keys]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.derive_session_keys_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (partners : alloc.vec.Vec Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => channel.Channel.derive_session_keys_loop.body g i a
      a1 i1 s v s1 v1 v2 partners iter1 keys1)
    (iter, keys)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::derive_session_keys]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.derive_session_keys
  (self : channel.Channel) : Result channel.Channel := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.pair_keys
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then ok self
  else
    let partners ← group.Group.partners self.group self.me
    let i ← group.Group.size self.group
    let i1 ← committee.KEY * i
    let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
    let keys ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v1
    let i2 := alloc.vec.Vec.len partners
    let keys1 ←
      channel.Channel.derive_session_keys_loop
        { start := 0#usize, «end» := i2 } self.group self.me self.session
        self.view self.round self.pair_keys self.tail self.session_keys
        self.fields self.listed partners keys
    ok { self with session_keys := keys1 }

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::session_keys]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.impl.session_keys_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (partners : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let i1 ← committee.KEY * i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let i3 ← i2 + 1#usize
    let i4 ← committee.KEY * i3
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i1, «end» := i4 }
    let keys1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes keys s1
    ok (cont (iter1, keys1))

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::session_keys]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.impl.session_keys_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (partners : alloc.vec.Vec Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => channel.Channel.impl.session_keys_loop.body s
      partners iter1 keys1)
    (iter, keys)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::session_keys]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.impl.session_keys
  (self : channel.Channel) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let partners ← group.Group.partners self.group self.me
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.session_keys
  let b ← alloc.vec.Vec.is_empty Global v
  let i ← if b
          then ok 0#usize
          else ok (alloc.vec.Vec.len partners)
  channel.Channel.impl.session_keys_loop { start := 0#usize, «end» := i }
    self.session_keys partners keys

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::narrow]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.narrow_loop.body
  (k : group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (holders : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) (i4 : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i5 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec wire.Field)
  (v4 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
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
  | some h =>
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        holders h
    let s2 ←
      channel.Channel.pair_key
        {
          group :=
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders,
              joining := v1
            },
          me := i4,
          session := a,
          view := a1,
          round := i5,
          pair_keys := s,
          tail := v2,
          session_keys := s1,
          fields := v3,
          listed := v4
        } i6
    let keys1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes keys s2
    ok (cont (iter1, keys1))

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::narrow]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.narrow_loop
  (iter : core.ops.range.Range Std.Usize) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (holders : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) (i4 : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i5 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec wire.Field)
  (v4 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => channel.Channel.narrow_loop.body k v i i1 i2 i3
      holders v1 i4 a a1 i5 s v2 s1 v3 v4 iter1 keys1)
    (iter, keys)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::narrow]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.narrow
  (self : channel.Channel) : Result channel.Channel := do
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.pair_keys
  let b ← alloc.vec.Vec.is_empty Global v
  let i ← if b
          then ok 0#usize
          else ok (alloc.vec.Vec.len self.group.holders)
  let keys1 ←
    channel.Channel.narrow_loop { start := 0#usize, «end» := i }
      self.group.kind self.group.old self.group.new self.group.f
      self.group.new_f self.group.k self.group.holders self.group.joining
      self.me self.session self.view self.round self.pair_keys self.tail
      self.session_keys self.fields self.listed keys
  let s := alloc.vec.Vec.deref self.group.holders
  let i1 ← group.position s self.me
  let g ← group.Group.committed self.group
  ok { self with group := g, me := i1, pair_keys := keys1 }

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::expect]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.expect
  (self : channel.Channel) (fields : alloc.vec.Vec wire.Field) :
  Result channel.Channel
  := do
  ok
    {
      self
        with
        fields,
        listed :=
          (alloc.vec.Vec.new
            (moulin_core.secret.Secret
            (alloc.vec.Vec
            Std.U8)))
    }

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::close]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.close
  (self : channel.Channel) : Result channel.Channel := do
  ok
    {
      self
        with
        fields := (alloc.vec.Vec.new wire.Field),
        listed :=
          (alloc.vec.Vec.new
            (moulin_core.secret.Secret
            (alloc.vec.Vec
            Std.U8)))
    }

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::erase_session_keys]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.erase_session_keys
  (self : channel.Channel) : Result channel.Channel := do
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  ok { self with session_keys := s }

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::stream]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.stream
  (self : channel.Channel) (label : Str) (i : Std.Usize) (j : Std.Usize)
  (a : Slice Std.U8) (b : Slice Std.U8) :
  Result moulin_core.hash.Stream
  := do
  let other ← if i = self.me
              then ok j
              else ok i
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.session_keys
  let i1 ← committee.KEY * other
  let i2 ← other + 1#usize
  let i3 ← committee.KEY * i2
  let key1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := i1, «end» := i3 }
  let i4 ← group.Group.number self.group i
  let j1 ← group.Group.number self.group j
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then
    let s ← lift (Array.to_slice i4)
    let s1 ← lift (Array.to_slice j1)
    let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, a ]))
    moulin_core.hash.g_under key1 label s2
  else
    let s ← lift (Array.to_slice i4)
    let s1 ← lift (Array.to_slice j1)
    let s2 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, a, b ]))
    moulin_core.hash.g_under key1 label s2

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::draw]: loop body 1:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.draw_loop0_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Channel) (label : Str) («name» : Slice Std.U8)
  (pairs1 : Slice (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec moulin_core.hash.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.hash.Stream)) (alloc.vec.Vec moulin_core.hash.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done streams)
  | some k =>
    let a ← Slice.index_usize pairs1 k
    let i ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize pairs1 k
    let i1 ← Array.index_usize a1 1#usize
    let i2 ← moulin_corefieldScalarInst.MODULUS
    let a2 ← lift (core.num.U64.to_le_bytes i2)
    let s ← lift (Array.to_slice a2)
    let s1 ← channel.Channel.stream self label i i1 «name» s
    let streams1 ← alloc.vec.Vec.push streams s1
    ok (cont (iter1, streams1))

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::draw]: loop 1:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.draw_loop0_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (self : channel.Channel)
  (label : Str) («name» : Slice Std.U8)
  (pairs1 : Slice (Array Std.Usize 2#usize))
  (streams : alloc.vec.Vec moulin_core.hash.Stream) :
  Result (alloc.vec.Vec moulin_core.hash.Stream)
  := do
  loop
    (fun (iter1, streams1) => channel.Channel.draw_loop0_loop0.body
      moulin_corefieldScalarInst self label «name» pairs1 iter1 streams1)
    (iter, streams)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::draw]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.draw_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Channel) (label : Str) («name» : Slice Std.U8)
  (pairs1 : Slice (Array Std.Usize 2#usize)) (adds : Bool) (count : Std.Usize)
  (starts : Slice Std.Usize) (into : Slice F) (first : Std.Usize) :
  Result (ControlFlow ((Slice F) × Std.Usize) (Slice F))
  := do
  let i := Slice.len pairs1
  if first < i
  then
    let i1 := Slice.len pairs1
    let i2 ← first + 4#usize
    let last ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
    let streams ←
      channel.Channel.draw_loop0_loop0 moulin_corefieldScalarInst
        { start := first, «end» := last } self label «name» pairs1
        (alloc.vec.Vec.new moulin_core.hash.Stream)
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.Usize) starts { start := first, «end» := last }
    let a := Array.repeat 4#usize adds
    let i3 ← last - first
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Bool)) a { «end» := i3 }
    let into1 ←
      moulin_core.hash.draws_into moulin_corefieldScalarInst streams count into
        s s1
    ok (cont (into1, last))
  else ok (done into)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::draw]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.draw_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Channel) (label : Str) («name» : Slice Std.U8)
  (pairs1 : Slice (Array Std.Usize 2#usize)) (adds : Bool) (count : Std.Usize)
  (into : Slice F) (starts : Slice Std.Usize) (first : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (into1, first1) => channel.Channel.draw_loop0.body
      moulin_corefieldScalarInst self label «name» pairs1 adds count starts
      into1 first1)
    (into, first)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::draw]:
    Source: 'moulin/majority/src/channel.rs' -/
@[reducible]
def _root_.moulin_majority.channel.Channel.draw
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Channel) (label : Str) («name» : Slice Std.U8)
  (pairs1 : Slice (Array Std.Usize 2#usize)) (adds : Bool) (count : Std.Usize)
  (into : Slice F) (starts : Slice Std.Usize) :
  Result (Slice F)
  := do
  channel.Channel.draw_loop0 moulin_corefieldScalarInst self label «name»
    pairs1 adds count into starts 0#usize

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::pad_stream]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.pad_stream
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Channel) (label : Str) (number : Std.Usize)
  (context : Slice Std.U8) (other : Std.Usize) :
  Result moulin_core.hash.Stream
  := do
  let a ← channel.lower_first self.me other
  let low ← Array.index_usize a 0#usize
  let high ← Array.index_usize a 1#usize
  let b ← core.slice.Slice.is_empty context
  if b
  then
    let i ← lift (UScalar.cast .U16 number)
    let a1 ← lift (core.num.U16.to_le_bytes i)
    let s ← lift (Array.to_slice a1)
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    channel.Channel.stream self label low high s s1
  else
    let low1 ← group.Group.part self.group low
    let high1 ← group.Group.part self.group high
    let s ← channel.Channel.pair_key self other
    let s1 := alloc.vec.Vec.deref low1
    let s2 := alloc.vec.Vec.deref high1
    let i ← moulin_corefieldScalarInst.MODULUS
    let a1 ← lift (core.num.U64.to_le_bytes i)
    let s3 ← lift (Array.to_slice a1)
    let s4 ← lift (Array.to_slice (Array.make 4#usize [ context, s1, s2, s3 ]))
    moulin_core.hash.prf s label s4

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::padded]: loop body 1:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.padded_loop0_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (g : group.Group) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (label : Str) (number : Std.Usize) (context : Slice Std.U8)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec moulin_core.hash.Stream) (adds : alloc.vec.Vec Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.hash.Stream) × (alloc.vec.Vec Bool)) ((alloc.vec.Vec
    moulin_core.hash.Stream) × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (streams, adds))
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let s2 ←
      channel.Channel.pad_stream moulin_corefieldScalarInst
        {
          group := g,
          me := i,
          session := a,
          view := a1,
          round := i1,
          pair_keys := s,
          tail := v,
          session_keys := s1,
          fields := v1,
          listed := v2
        } label number context i2
    let streams1 ← alloc.vec.Vec.push streams s2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let adds1 ← alloc.vec.Vec.push adds (i < i3)
    ok (cont (iter1, streams1, adds1))

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::padded]: loop 1:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.padded_loop0_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (label : Str) (number : Std.Usize) (context : Slice Std.U8)
  (others : alloc.vec.Vec Std.Usize)
  (streams : alloc.vec.Vec moulin_core.hash.Stream) (adds : alloc.vec.Vec Bool)
  :
  Result ((alloc.vec.Vec moulin_core.hash.Stream) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, streams1, adds1) => channel.Channel.padded_loop0_loop0.body
      moulin_corefieldScalarInst g i a a1 i1 s v s1 v1 v2 label number context
      others iter1 streams1 adds1)
    (iter, streams, adds)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::padded]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.Channel.padded_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (g : group.Group) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (label : Str) (number : Std.Usize) (context : Slice Std.U8)
  (others : alloc.vec.Vec Std.Usize) (count : Std.Usize) (values : Slice F)
  (first : Std.Usize) :
  Result (ControlFlow ((Slice F) × Std.Usize) (Slice F))
  := do
  let i2 := alloc.vec.Vec.len others
  if first < i2
  then
    let i3 := alloc.vec.Vec.len others
    let i4 ← first + 4#usize
    let last ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i3 i4
    let (streams, adds) ←
      channel.Channel.padded_loop0_loop0 moulin_corefieldScalarInst
        { start := first, «end» := last } g i a a1 i1 s v s1 v1 v2 label number
        context others (alloc.vec.Vec.new moulin_core.hash.Stream)
        (alloc.vec.Vec.new Bool)
    let a2 := Array.repeat 4#usize 0#usize
    let i5 ← last - first
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize)) a2
        { «end» := i5 }
    let s3 := alloc.vec.Vec.deref adds
    let values1 ←
      moulin_core.hash.draws_into moulin_corefieldScalarInst streams count
        values s2 s3
    ok (cont (values1, last))
  else ok (done values)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::padded]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.Channel.padded_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (g : group.Group) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (label : Str) (number : Std.Usize) (context : Slice Std.U8)
  (values : Slice F) (others : alloc.vec.Vec Std.Usize) (first : Std.Usize)
  (count : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (values1, first1) => channel.Channel.padded_loop0.body
      moulin_corefieldScalarInst g i a a1 i1 s v s1 v1 v2 label number context
      others count values1 first1)
    (values, first)

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::padded]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.padded
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Channel) (label : Str) (number : Std.Usize)
  (context : Slice Std.U8) («over» : Slice Std.Usize) (values : Slice F) :
  Result (Slice F)
  := do
  let others ← group.without «over» self.me
  let count := Slice.len values
  channel.Channel.padded_loop0 moulin_corefieldScalarInst self.group 
    self.me self.session self.view self.round self.pair_keys self.tail
    self.session_keys self.fields self.listed label number context values
    others 0#usize count

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::pad]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.pad
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Channel) (label : Str) (number : Std.Usize)
  («over» : Slice Std.Usize) (values : Slice F) :
  Result (Slice F)
  := do
  let b ← core.str.Str.is_empty label
  if b
  then
    let s ← lift (Array.to_slice self.session)
    channel.Channel.padded moulin_corefieldScalarInst self suite.PAD 0#usize s
      «over» values
  else
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    channel.Channel.padded moulin_corefieldScalarInst self label number s «over»
      values

/-- [moulin_majority::channel::{moulin_majority::channel::Channel}::mask]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.Channel.mask
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : channel.Channel) (label : Str) (context : Array Std.U8 64#usize)
  («over» : Slice Std.Usize) (values : Slice F) :
  Result (Slice F)
  := do
  let s ← lift (Array.to_slice context)
  channel.Channel.padded moulin_corefieldScalarInst self label 0#usize s «over»
    values

end moulin_majority
