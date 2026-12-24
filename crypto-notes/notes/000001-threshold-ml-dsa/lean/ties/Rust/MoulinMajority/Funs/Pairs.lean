-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinCore.Models.Hash
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Committee
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Lib
import Rust.MoulinMajority.Funs.Prepare
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.Wire
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::fields]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.Greeting.fields
  (group1 : group.Group)
  (nonce : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (sent : Slice Std.U8) :
  Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let f ← prepare.nonces group1
  let p ← channel.single f nonce
  let v ← moulin_core.pack.Vector.bytes committee.KEM_KEY
  let (fields, entries) := p
  let first ←
    if group1.new > 0#usize
    then group.Group.news group1
    else group.Group.olds group1
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v1 ← group.Group.olds group1
  let s1 := alloc.vec.Vec.deref v1
  let s2 := alloc.vec.Vec.deref first
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let f1 ← wire.Field.new group1 wire.Route.Hand s s1 s2 s3
  let fields1 ← alloc.vec.Vec.push fields f1
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 sent
  let s4 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v2
  let entries1 ← alloc.vec.Vec.push entries s4
  if group1.new > 0#usize
  then
    let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let v3 ← group.Group.news group1
    let s6 := alloc.vec.Vec.deref v3
    let i ← group.Group.size group1
    let v4 ← group.span 0#usize i
    let s7 := alloc.vec.Vec.deref v4
    let s8 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let f2 ← wire.Field.new group1 wire.Route.Hand s5 s6 s7 s8
    let fields2 ← alloc.vec.Vec.push fields1 f2
    let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 sent
    let s9 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v5
    let entries2 ← alloc.vec.Vec.push entries1 s9
    ok (fields2, entries2)
  else ok (fields1, entries1)

/-- [moulin_majority::pairs::{impl core::default::Default for moulin_majority::pairs::Greeting}::default]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.Greeting.Insts.CoreDefaultDefault.default
  : Result pairs.Greeting := do
  let a := Array.repeat 64#usize 0#u8
  let s ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s1 ← channel.empty
  ok { kem_seed := s, sent := (alloc.vec.Vec.new Std.U8), secrets := s1 }

/-- [moulin_majority::pairs::decapsulate]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.decapsulate
  (seed : Array Std.U8 64#usize) (bytes : Slice Std.U8) :
  Result (moulin_core.secret.Secret (Array Std.U8 32#usize))
  := do
  let ciphertext := Array.repeat 1568#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut ciphertext)
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s bytes
  let ciphertext1 := to_slice_mut_back s1
  let a ← ext.decapsulate seed ciphertext1
  moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [moulin_majority::pairs::xor]: loop body 0:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.pairs.xor_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← Slice.index_usize a n
    let i1 ← Slice.index_usize b n
    let i2 ← lift (i ^^^ i1)
    let s ← Slice.update out n i2
    ok (cont (iter1, s))

/-- [moulin_majority::pairs::xor]: loop 0:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop]
def _root_.moulin_majority.pairs.xor_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8)
  (a : Slice Std.U8) (b : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => pairs.xor_loop.body a b iter1 out1)
    (iter, out)

/-- [moulin_majority::pairs::xor]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.xor
  (out : Slice Std.U8) (a : Slice Std.U8) (b : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len out
  pairs.xor_loop { start := 0#usize, «end» := i } out a b

/-- [moulin_majority::pairs::half]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.half
  (secret : Slice Std.U8) (i : Slice Std.U8) (j : Slice Std.U8)
  (context : Slice Std.U8) (low : Slice Std.U8) (high : Slice Std.U8) :
  Result (moulin_core.secret.Secret (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice (Array.make 5#usize [ i, j, context, low, high ]))
  let s1 ← moulin_core.hash.prf secret suite.PAIR s
  let (a, _) ← moulin_core.hash.Stream.bytes 64#usize s1
  moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::pair]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.Greeting.pair
  (self : pairs.Greeting) (ch : channel.Channel) (context : Slice Std.U8)
  (k : Std.Usize) («to» : Std.Usize) (got : Slice Std.U8) :
  Result channel.Channel
  := do
  let i ← committee.KEM_KEY * k
  let i1 ← k + 1#usize
  let i2 ← committee.KEM_KEY * i1
  let sent ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.sent { start := i, «end» := i2 }
  let own ← group.Group.part ch.group ch.me
  let other ← group.Group.part ch.group «to»
  let (low, high) ← if ch.me < «to»
                    then ok (sent, got)
                    else ok (got, sent)
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.secrets
  let i3 ← 32#usize * k
  let i4 ← k + 1#usize
  let i5 ← 32#usize * i4
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := i3, «end» := i5 }
  let s1 := alloc.vec.Vec.deref own
  let s2 := alloc.vec.Vec.deref other
  let a ← pairs.half s s1 s2 context low high
  let a1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.kem_seed
  let s3 ← pairs.decapsulate a1 got
  let a2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) s3
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
  let s5 := alloc.vec.Vec.deref other
  let s6 := alloc.vec.Vec.deref own
  let b ← pairs.half s4 s5 s6 context low high
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) ch.pair_keys
  let i6 ← committee.KEY * «to»
  let i7 ← «to» + 1#usize
  let i8 ← committee.KEY * i7
  let (s7, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      v1 { start := i6, «end» := i8 }
  let a3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s8 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
  let a4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let s9 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
  let s10 ← pairs.xor s7 s8 s9
  let v2 := index_mut_back s10
  let s11 := deref_mut_back v2
  ok { ch with pair_keys := s11 }

/-- [moulin_majority::pairs::targets]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.targets
  (group1 : group.Group) (me : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  if group1.new > 0#usize
  then
    let i := alloc.vec.Vec.len group1.old
    if me < i
    then group.Group.news group1
    else
      let i1 ← group.Group.size group1
      let v ← group.span 0#usize i1
      let s := alloc.vec.Vec.deref v
      group.without s me
  else
    let i ← group.Group.size group1
    let v ← group.span 0#usize i
    let s := alloc.vec.Vec.deref v
    group.without s me

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::finish]: loop body 0:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.pairs.Greeting.finish_loop.body
  (self : pairs.Greeting) (got : alloc.vec.Vec Std.U8)
  (context : alloc.vec.Vec Std.U8) («to» : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ch : channel.Channel) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × channel.Channel)
    channel.Channel)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ch)
  | some k =>
    let s := alloc.vec.Vec.deref context
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «to» k
    let i1 ← committee.KEM_KEY * k
    let i2 ← k + 1#usize
    let i3 ← committee.KEM_KEY * i2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        got { start := i1, «end» := i3 }
    let ch1 ← pairs.Greeting.pair self ch s k i s1
    ok (cont (iter1, ch1))

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::finish]: loop 0:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop]
def _root_.moulin_majority.pairs.Greeting.finish_loop
  (iter : core.ops.range.Range Std.Usize) (self : pairs.Greeting)
  (ch : channel.Channel) (got : alloc.vec.Vec Std.U8)
  (context : alloc.vec.Vec Std.U8) («to» : alloc.vec.Vec Std.Usize) :
  Result channel.Channel
  := do
  loop
    (fun (iter1, ch1) => pairs.Greeting.finish_loop.body self got context «to»
      iter1 ch1)
    (iter, ch)

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::finish]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.Greeting.finish
  (self : pairs.Greeting) (ch : channel.Channel) (task : committee.Task)
  (landed : wire.Landed) :
  Result ((core.result.Result Unit Abort) × channel.Channel)
  := do
  let s ← wire.Cut.at landed.private 1#usize
  let got ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let context ← committee.Task.context task
  let got1 ←
    if ch.group.new > 0#usize
    then
      do
      let s1 ← wire.Cut.at landed.private 2#usize
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 got s1
    else ok got
  let b ← channel.Channel.is_party ch
  let «to» ←
    if b
    then pairs.targets ch.group ch.me
    else ok (alloc.vec.Vec.new Std.Usize)
  let i := alloc.vec.Vec.len «to»
  let ch1 ←
    pairs.Greeting.finish_loop { start := 0#usize, «end» := i } self ch got1
      context «to»
  let ch2 ← channel.Channel.derive_session_keys ch1
  ok (core.result.Result.Ok (), ch2)

/-- Trait implementation: [moulin_majority::pairs::{impl core::default::Default for moulin_majority::pairs::Greeting}]
    Source: 'moulin/majority/src/pairs.rs' -/
@[reducible]
def _root_.moulin_majority.pairs.Greeting.Insts.CoreDefaultDefault : core.default.Default
  pairs.Greeting := {
  default := pairs.Greeting.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority::pairs::encapsulate]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.encapsulate
  (key1 : Slice Std.U8) (coins1 : Array Std.U8 32#usize)
  (sent : alloc.vec.Vec Std.U8)
  (secrets : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (Bool × (alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U8)))
  := do
  let o ← ext.encapsulate key1 coins1
  match o with
  | none => ok (false, sent, secrets)
  | some p =>
    let (ciphertext, secret) := p
    let s ← lift (Array.to_slice ciphertext)
    let sent1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sent s
    let s1 ←
      moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) secret
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) s1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let secrets1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes secrets s2
    ok (true, sent1, secrets1)

/-- [moulin_majority::pairs::key_at]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.key_at
  (group1 : group.Group) (old : committee.Committee)
  (new : committee.Committee) (place : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i := alloc.vec.Vec.len group1.old
  if place < i
  then let i1 ← group.Group.point group1 place
       committee.Committee.key old i1
  else let i1 ← group.Group.point group1 place
       committee.Committee.key new i1

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::greet]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.Greeting.greet
  (self : pairs.Greeting) (group1 : group.Group) (old : committee.Committee)
  (new : committee.Committee) (place : Std.Usize)
  (coins1 : moulin_core.hash.Stream) :
  Result (Bool × pairs.Greeting × moulin_core.hash.Stream)
  := do
  let (a, coins2) ← moulin_core.hash.Stream.bytes 32#usize coins1
  let coins3 ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← pairs.key_at group1 old new place
  let a1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) coins3
  let (b, v, s1) ← pairs.encapsulate s a1 self.sent self.secrets
  ok (b, { self with sent := v, secrets := s1 }, coins2)

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::greet_all]: loop body 0:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.pairs.Greeting.greet_all_loop.body
  (group1 : group.Group) (old : committee.Committee)
  (new : committee.Committee) («to» : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (coins1 : moulin_core.hash.Stream)
  (greeting : pairs.Greeting) (valid : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × pairs.Greeting × Bool) (pairs.Greeting × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (greeting, valid))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «to» k
    let (b, greeting1, coins2) ←
      pairs.Greeting.greet greeting group1 old new i coins1
    ok (cont (iter1, coins2, greeting1, valid && b))

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::greet_all]: loop 0:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop]
def _root_.moulin_majority.pairs.Greeting.greet_all_loop
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (old : committee.Committee) (new : committee.Committee)
  («to» : alloc.vec.Vec Std.Usize) (coins1 : moulin_core.hash.Stream)
  (greeting : pairs.Greeting) (valid : Bool) :
  Result (pairs.Greeting × Bool)
  := do
  loop
    (fun (iter1, coins2, greeting1, valid1) =>
      pairs.Greeting.greet_all_loop.body group1 old new «to» iter1 coins2
      greeting1 valid1)
    (iter, coins1, greeting, valid)

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::greet_all]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.Greeting.greet_all
  (group1 : group.Group) (old : committee.Committee)
  (new : committee.Committee) (me : Std.Usize) (seed : Array Std.U8 64#usize) :
  Result (pairs.Greeting × Bool)
  := do
  let «to» ← pairs.targets group1 me
  let coins1 ← channel.source seed suite.FOR_KEM
  let greeting ← pairs.Greeting.Insts.CoreDefaultDefault.default
  let i := alloc.vec.Vec.len «to»
  pairs.Greeting.greet_all_loop { start := 0#usize, «end» := i } group1 old new
    «to» coins1 greeting true

/-- [moulin_majority::pairs::or_zeros]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.or_zeros
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (length : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) keys
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then
    let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 length
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  else ok keys

/-- [moulin_majority::pairs::place_with]: loop body 0:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.pairs.place_with_loop.body
  (group1 : group.Group) (old : committee.Committee)
  (new : committee.Committee) (joins : Bool) (own : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done me)
  | some i =>
    let i1 := alloc.vec.Vec.len group1.old
    if (i >= i1) = joins
    then
      let s ← pairs.key_at group1 old new i
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s own
      if b
      then ok (cont (iter1, i))
      else ok (cont (iter1, me))
    else ok (cont (iter1, me))

/-- [moulin_majority::pairs::place_with]: loop 0:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop]
def _root_.moulin_majority.pairs.place_with_loop
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (old : committee.Committee) (new : committee.Committee) (joins : Bool)
  (own : Slice Std.U8) (me : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, me1) => pairs.place_with_loop.body group1 old new joins own
      iter1 me1)
    (iter, me)

/-- [moulin_majority::pairs::place_with]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.place_with
  (group1 : group.Group) (old : committee.Committee)
  (new : committee.Committee) (joins : Bool) (own : Slice Std.U8) :
  Result Std.Usize
  := do
  let me ← group.Group.size group1
  let i ← group.Group.size group1
  pairs.place_with_loop { start := 0#usize, «end» := i } group1 old new joins
    own me

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::start]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.Greeting.start
  (task : committee.Task) (old : committee.Committee)
  (new : committee.Committee) (joins : Bool) (kem_seed : Array Std.U8 64#usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (seeds : Array (Array Std.U8 64#usize) 2#usize) :
  Result (core.result.Result (channel.Channel × pairs.Greeting ×
    ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U8))))) Abort)
  := do
  let v ← ext.kem_key kem_seed
  let s := alloc.vec.Vec.deref v
  let me ← pairs.place_with task.group old new joins s
  let i ← group.Group.size task.group
  let r ← require (me < i) Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← Array.index_usize seeds 0#usize
    let (greeting, valid) ← pairs.Greeting.greet_all task.group old new me a
    let r1 ← require valid Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 ←
        moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          kem_seed
      let a1 ← Array.index_usize seeds 1#usize
      let s2 ← channel.source a1 suite.FOR_NONCE
      let (a2, _) ← moulin_core.hash.Stream.bytes 64#usize s2
      let s3 ← lift (Array.to_slice a2)
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      let s4 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v1
      let s5 := alloc.vec.Vec.deref greeting.sent
      let first ← pairs.Greeting.fields task.group s4 s5
      let g ← group.Group.Insts.CoreCloneClone.clone task.group
      let i1 ← group.Group.size task.group
      let i2 ← committee.KEY * i1
      let s6 ← pairs.or_zeros keys i2
      let c ← channel.Channel.new g me s6
      ok (core.result.Result.Ok (c, { greeting with kem_seed := s1 }, first))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (channel.Channel × pairs.Greeting × ((alloc.vec.Vec wire.Field) ×
        (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (channel.Channel × pairs.Greeting × ((alloc.vec.Vec wire.Field) ×
      (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
      (core.convert.FromSame Abort) residual

end moulin_majority
