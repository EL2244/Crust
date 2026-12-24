-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinCore.Models.Hash
import Rust.MoulinUnaided.Funs.Binding
import Rust.MoulinUnaided.Funs.Committee
import Rust.MoulinUnaided.Funs.Convert
import Rust.MoulinUnaided.Funs.Ext
import Rust.MoulinUnaided.Funs.KeygenProgram
import Rust.MoulinUnaided.Funs.Labels
import Rust.MoulinUnaided.Funs.Rounds
import Rust.MoulinUnaided.Funs.Share
import Rust.MoulinUnaided.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::deal::{moulin_unaided::deal::Encapsulated}::none]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.Encapsulated.none : Result deal.Encapsulated := do
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  ok { ciphertexts := (alloc.vec.Vec.new Std.U8), secrets := s }

/-- [moulin_unaided::deal::{moulin_unaided::deal::Encapsulated}::add]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.Encapsulated.add
  (self : deal.Encapsulated) (key : Slice Std.U8) (number : Std.U16)
  (coins : moulin_mpc.coins.Coins) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × deal.Encapsulated)
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 109#u8 ]))
  let r ← moulin_mpc.coins.Coins.impl.early coins s number
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (a, _) ← moulin_core.hash.Stream.bytes 32#usize val
    let random ←
      moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let a1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) random
    let o ← ext.encapsulate key a1
    match o with
    | none => ok (core.result.Result.Err moulin_mpc.error.Abort.KemKey, self)
    | some p =>
      let (ciphertext, secret1) := p
      let s1 := alloc.vec.Vec.deref ciphertext
      let v ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.ciphertexts s1
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) secret1
      let s2 := alloc.vec.Vec.deref v1
      let s3 ←
        moulin_core.secret.SecretVec.extend_from_slice
          U8.Insts.ZeroizeDefaultIsZeroes self.secrets s2
      ok (core.result.Result.Ok (), { ciphertexts := v, secrets := s3 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self)

/-- [moulin_unaided::deal::{moulin_unaided::deal::Encapsulated}::new]: loop body 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.Encapsulated.new_loop.body
  (p : moulin_mpc.parties.Parties) (old : committee.Committee)
  (new : committee.Committee) (coins : moulin_mpc.coins.Coins)
  (keyed : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : deal.Encapsulated) (valid : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deal.Encapsulated ×
    Bool) (deal.Encapsulated × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, valid))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keyed k
    let index ← moulin_mpc.parties.Parties.index p i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keyed k
    let number ← moulin_mpc.parties.Parties.number p i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keyed k
    let b ← moulin_mpc.parties.Parties.is_new p i2
    if b
    then
      let s ← committee.Committee.key new index
      let (r, out1) ← deal.Encapsulated.add out s number coins
      let b1 ← core.result.Result.is_ok r
      ok (cont (iter1, out1, valid && b1))
    else
      let s ← committee.Committee.key old index
      let (r, out1) ← deal.Encapsulated.add out s number coins
      let b1 ← core.result.Result.is_ok r
      ok (cont (iter1, out1, valid && b1))

/-- [moulin_unaided::deal::{moulin_unaided::deal::Encapsulated}::new]: loop 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.Encapsulated.new_loop
  (iter : core.ops.range.Range Std.Usize) (p : moulin_mpc.parties.Parties)
  (old : committee.Committee) (new : committee.Committee)
  (coins : moulin_mpc.coins.Coins) (keyed : alloc.vec.Vec Std.Usize)
  (out : deal.Encapsulated) (valid : Bool) :
  Result (deal.Encapsulated × Bool)
  := do
  loop
    (fun (iter1, out1, valid1) => deal.Encapsulated.new_loop.body p old new
      coins keyed iter1 out1 valid1)
    (iter, out, valid)

/-- [moulin_unaided::deal::{moulin_unaided::deal::Encapsulated}::new]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.Encapsulated.new
  (channel : moulin_mpc.channel.Channel) (old : committee.Committee)
  (new : committee.Committee) (coins : moulin_mpc.coins.Coins) :
  Result (core.result.Result deal.Encapsulated moulin_mpc.error.Abort)
  := do
  let keyed ← moulin_mpc.parties.Parties.keyed channel.parties channel.place
  let out ← deal.Encapsulated.none
  let i := alloc.vec.Vec.len keyed
  let (out1, valid) ←
    deal.Encapsulated.new_loop { start := 0#usize, «end» := i } channel.parties
      old new coins keyed out true
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.KemKey valid
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      deal.Encapsulated (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::deal::joined]: loop body 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.joined_loop.body
  (other : moulin_core.secret.Secret (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (key : moulin_core.secret.Secret (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (Array Std.U8 32#usize)))
    (moulin_core.secret.Secret (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key)
  | some i =>
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) other
    let i1 ← Array.index_usize a i
    let (a1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (i2 ^^^ i1)
    let a2 ← Array.update a1 i i3
    let s := deref_mut_back a2
    ok (cont (iter1, s))

/-- [moulin_unaided::deal::joined]: loop 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (key : moulin_core.secret.Secret (Array Std.U8 32#usize))
  (other : moulin_core.secret.Secret (Array Std.U8 32#usize)) :
  Result (moulin_core.secret.Secret (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, key1) => deal.joined_loop.body other iter1 key1)
    (iter, key)

/-- [moulin_unaided::deal::joined]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.joined
  (a : moulin_core.hash.Stream) (b : moulin_core.hash.Stream) :
  Result (moulin_core.secret.Secret (Array Std.U8 32#usize))
  := do
  let (a1, _) ← moulin_core.hash.Stream.bytes 32#usize a
  let key ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let (a2, _) ← moulin_core.hash.Stream.bytes 32#usize b
  let other ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
  deal.joined_loop { start := 0#usize, «end» := moulin_mpc.channel.PAIR_KEY }
    key other

/-- [moulin_unaided::deal::{moulin_unaided::deal::Encapsulated}::set_key]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.Encapsulated.set_key
  (self : deal.Encapsulated) (channel : moulin_mpc.channel.Channel)
  (seed : Slice Std.U8) (context : Array Std.U8 64#usize) (got : Slice Std.U8)
  (k : Std.Usize) (j : Std.Usize) :
  Result (Bool × moulin_mpc.channel.Channel)
  := do
  let start ← ext.KEM_CIPHERTEXT * k
  let i ← k + 1#usize
  let «end» ← ext.KEM_CIPHERTEXT * i
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) got { start, «end» }
  let o ← ext.decapsulate seed s
  match o with
  | none => ok (false, channel)
  | some secret1 =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.ciphertexts { start, «end» }
    let lower ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) got { start, «end» }
    let higher ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
    let (lower1, higher1) ←
      if j < channel.place
      then ok (higher, lower)
      else ok (lower, higher)
    let me ←
      moulin_mpc.parties.Parties.number_bytes channel.parties channel.place
    let other ← moulin_mpc.parties.Parties.number_bytes channel.parties j
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.secrets
    let i1 ← 32#usize * k
    let i2 ← k + 1#usize
    let i3 ← 32#usize * i2
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i1, «end» := i3 }
    let s4 := alloc.vec.Vec.deref me
    let s5 := alloc.vec.Vec.deref other
    let s6 ← lift (Array.to_slice context)
    let s7 := alloc.vec.Vec.deref lower1
    let s8 := alloc.vec.Vec.deref higher1
    let s9 ← lift (Array.to_slice (Array.make 5#usize [ s4, s5, s6, s7, s8 ]))
    let sent ← moulin_core.hash.prf s3 labels.PAIR s9
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) secret1
    let s10 := alloc.vec.Vec.deref v1
    let s11 := alloc.vec.Vec.deref other
    let s12 := alloc.vec.Vec.deref me
    let s13 ← lift (Array.to_slice context)
    let s14 := alloc.vec.Vec.deref lower1
    let s15 := alloc.vec.Vec.deref higher1
    let s16 ←
      lift (Array.to_slice (Array.make 5#usize [ s11, s12, s13, s14, s15 ]))
    let came ← moulin_core.hash.prf s10 labels.PAIR s16
    let s17 ← deal.joined sent came
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) s17
    let s18 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let channel1 ← moulin_mpc.channel.Channel.set_key channel j s18
    ok (true, channel1)

/-- [moulin_unaided::deal::{moulin_unaided::deal::Encapsulated}::set_keys]: loop body 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.Encapsulated.set_keys_loop.body
  (self : deal.Encapsulated) (seed : Slice Std.U8)
  (context : Array Std.U8 64#usize) (got : Slice Std.U8)
  (keyed : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (channel : moulin_mpc.channel.Channel) (valid : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.channel.Channel × Bool) (moulin_mpc.channel.Channel × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (channel, valid))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keyed k
    let (b, channel1) ←
      deal.Encapsulated.set_key self channel seed context got k i
    ok (cont (iter1, channel1, valid && b))

/-- [moulin_unaided::deal::{moulin_unaided::deal::Encapsulated}::set_keys]: loop 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.Encapsulated.set_keys_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Encapsulated)
  (channel : moulin_mpc.channel.Channel) (seed : Slice Std.U8)
  (context : Array Std.U8 64#usize) (got : Slice Std.U8)
  (keyed : alloc.vec.Vec Std.Usize) (valid : Bool) :
  Result (moulin_mpc.channel.Channel × Bool)
  := do
  loop
    (fun (iter1, channel1, valid1) => deal.Encapsulated.set_keys_loop.body self
      seed context got keyed iter1 channel1 valid1)
    (iter, channel, valid)

/-- [moulin_unaided::deal::{moulin_unaided::deal::Encapsulated}::set_keys]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.Encapsulated.set_keys
  (self : deal.Encapsulated) (channel : moulin_mpc.channel.Channel)
  (seed : Slice Std.U8) (context : Array Std.U8 64#usize) (got : Slice Std.U8)
  :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × deal.Encapsulated
    × moulin_mpc.channel.Channel)
  := do
  let keyed ← moulin_mpc.parties.Parties.keyed channel.parties channel.place
  let i := alloc.vec.Vec.len keyed
  let (channel1, valid) ←
    deal.Encapsulated.set_keys_loop { start := 0#usize, «end» := i } self
      channel seed context got keyed true
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.KemKey valid
  ok (r, { self with secrets := s }, channel1)

/-- [moulin_unaided::deal::stored_keys]: loop body 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.stored_keys_loop.body
  (p : moulin_mpc.parties.Parties) (i : Std.Usize) (b : Bool)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option moulin_mpc.task.Task)
  (o2 : Option (alloc.vec.Vec moulin_mpc.wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done keys)
  | some place =>
    if place != i
    then
      let i3 ← place - i2
      let «at» ← moulin_mpc.channel.PAIR_KEY * i3
      let (v1, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) keys
      let i4 ← «at» + moulin_mpc.channel.PAIR_KEY
      let (s1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v1 { start := «at», «end» := i4 }
      let s2 ←
        binding.stored_key
          {
            parties := p,
            place := i,
            is_party := b,
            sid := a,
            digest := a1,
            crs_seed := o,
            keys := s,
            next := i1,
            task := o1,
            waiting := o2,
            own := v
          } place
      let a2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) s2
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
      let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s3
      let v2 := index_mut_back s4
      let keys1 := deref_mut_back v2
      ok (cont (iter1, keys1))
    else ok (cont (iter1, keys))

/-- [moulin_unaided::deal::stored_keys]: loop 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.stored_keys_loop
  (iter : core.ops.range.Range Std.Usize) (p : moulin_mpc.parties.Parties)
  (i : Std.Usize) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option moulin_mpc.task.Task)
  (o2 : Option (alloc.vec.Vec moulin_mpc.wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i2 : Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => deal.stored_keys_loop.body p i b a a1 o s i1 o1 o2 v
      i2 iter1 keys1)
    (iter, keys)

/-- [moulin_unaided::deal::stored_keys]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.stored_keys
  (channel : moulin_mpc.channel.Channel) (receivers : moulin_mpc.parties.Side)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let group ← moulin_mpc.parties.Parties.places channel.parties receivers
  let i ← group.end - group.start
  let i1 ← moulin_mpc.channel.PAIR_KEY * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  deal.stored_keys_loop group channel.parties channel.place channel.is_party
    channel.sid channel.digest channel.crs_seed channel.keys channel.next
    channel.task channel.waiting channel.own group.start keys

/-- [moulin_unaided::deal::encrypt]: loop body 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.encrypt_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : Slice F) (iter : core.ops.range.Range Std.Usize)
  (hidden : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hidden)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) hidden
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i
    let t1 ← Slice.index_usize values i
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) hidden
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) v1 i
    let v2 := index_mut_back t2
    let hidden1 := deref_mut_back v2
    ok (cont (iter1, hidden1))

/-- [moulin_unaided::deal::encrypt]: loop 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.encrypt_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (hidden : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, hidden1) => deal.encrypt_loop.body moulin_corefieldScalarInst
      values iter1 hidden1)
    (iter, hidden)

/-- [moulin_unaided::deal::encrypt]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.encrypt
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (out : alloc.vec.Vec Std.U8) (values : Slice F)
  (stream : moulin_core.hash.Stream) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (alloc.vec.Vec
    Std.U8) × moulin_core.hash.Stream)
  := do
  let i := Slice.len values
  let (r, stream1) ←
    moulin_mpc.hash.uniform moulin_corefieldScalarInst stream i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len values
    let hidden ←
      deal.encrypt_loop moulin_corefieldScalarInst
        { start := 0#usize, «end» := i1 } values val
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) hidden
    let s := alloc.vec.Vec.deref v
    let v1 ← moulin_core.pack.write_values moulin_corefieldScalarInst s
    let s1 := alloc.vec.Vec.deref v1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (core.result.Result.Ok (), out1, stream1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, out, stream1)

/-- [moulin_unaided::deal::decrypt]: loop body 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.decrypt_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (pad : moulin_core.secret.Secret (alloc.vec.Vec F))
  (hidden : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let t ← Slice.index_usize sums i
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) hidden i
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) pad
    let t3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i
    let t4 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub t2 t3
    let s ← Slice.update sums i t4
    ok (cont (iter1, s))

/-- [moulin_unaided::deal::decrypt]: loop 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.decrypt_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice F)
  (pad : moulin_core.secret.Secret (alloc.vec.Vec F))
  (hidden : alloc.vec.Vec F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, sums1) => deal.decrypt_loop.body moulin_corefieldScalarInst
      pad hidden iter1 sums1)
    (iter, sums)

/-- [moulin_unaided::deal::decrypt]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.decrypt
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (sums : Slice F) (bytes : Slice Std.U8) (stream : moulin_core.hash.Stream) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (Slice F) ×
    moulin_core.hash.Stream)
  := do
  let i := Slice.len sums
  let (r, stream1) ←
    moulin_mpc.hash.uniform moulin_corefieldScalarInst stream i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let hidden ←
      moulin_core.pack.read_into moulin_corefieldScalarInst bytes
        (alloc.vec.Vec.new F)
    let i1 := Slice.len sums
    let sums1 ←
      deal.decrypt_loop moulin_corefieldScalarInst
        { start := 0#usize, «end» := i1 } sums val hidden
    ok (core.result.Result.Ok (), sums1, stream1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, sums, stream1)

/-- [moulin_unaided::deal::{moulin_unaided::deal::Points}::zero]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.Points.zero : Result deal.Points := do
  let i ← rounds.DEALT_P
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← rounds.DEALT_Q
  let v1 ←
    alloc.vec.from_elem moulin_core.field.Fq.Insts.CoreCloneClone
      moulin_core.field.Fq.ZERO i1
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v1
  ok { mod_p := s, mod_q := s1 }

/-- [moulin_unaided::deal::{moulin_unaided::deal::Points}::add_from]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.Points.add_from
  (self : deal.Points) (channel : moulin_mpc.channel.Channel)
  (other : Std.Usize) (entry : Slice Std.U8) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × deal.Points)
  := do
  let i ← rounds.DEALT_P
  let v ← moulin_core.pack.Vector.values i
  let cut ← moulin_core.pack.Vector.len v
  let stream ← moulin_mpc.channel.Channel.key_stream channel other false
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.mod_p
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) entry { «end» := cut }
  let (r, s2, stream1) ←
    deal.decrypt moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s s1 stream
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (v2, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.mod_q
    let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v2)
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
        { start := cut }
    let (r1, s5, _) ←
      deal.decrypt moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s3 s4
        stream1
    let v3 := deref_mut_back1 s2
    let s6 := deref_mut_back v3
    let v4 := deref_mut_back3 s5
    let s7 := deref_mut_back2 v4
    ok (r1, { mod_p := s6, mod_q := s7 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    let v2 := deref_mut_back1 s2
    let s3 := deref_mut_back v2
    ok (r1, { self with mod_p := s3 })

/-- [moulin_unaided::deal::{moulin_unaided::deal::Points}::add_dealt]: loop body 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.Points.add_dealt_loop.body
  (k : moulin_mpc.task.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (i1 : Std.Usize) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U16)
  (o1 : Option moulin_mpc.task.Task)
  (o2 : Option (alloc.vec.Vec moulin_mpc.wire.Field))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (landed : moulin_mpc.channel.Landed) (i3 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : deal.Points) (k1 : Std.Usize)
  (drawn : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deal.Points ×
    Std.Usize × Bool) (deal.Points × Bool))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (self, drawn))
  | some other =>
    if other != i1
    then
      let s1 ← moulin_mpc.channel.Landed.handed landed i3 k1
      let (r, self1) ←
        deal.Points.add_from self
          {
            parties := { kind := k, signers := v, new := i },
            place := i1,
            is_party := b,
            sid := a,
            digest := a1,
            crs_seed := o,
            keys := s,
            next := i2,
            task := o1,
            waiting := o2,
            own := v1
          } other s1
      let b1 ← core.result.Result.is_ok r
      let k2 ← k1 + 1#usize
      ok (cont (iter1, self1, k2, drawn && b1))
    else ok (cont (iter1, self, k1, drawn))

/-- [moulin_unaided::deal::{moulin_unaided::deal::Points}::add_dealt]: loop 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.Points.add_dealt_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Points)
  (k : moulin_mpc.task.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (i1 : Std.Usize) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U16)
  (o1 : Option moulin_mpc.task.Task)
  (o2 : Option (alloc.vec.Vec moulin_mpc.wire.Field))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (landed : moulin_mpc.channel.Landed) (i3 : Std.Usize) (k1 : Std.Usize)
  (drawn : Bool) :
  Result (deal.Points × Bool)
  := do
  loop
    (fun (iter1, self1, k2, drawn1) => deal.Points.add_dealt_loop.body k v i i1
      b a a1 o s i2 o1 o2 v1 landed i3 iter1 self1 k2 drawn1)
    (iter, self, k1, drawn)

/-- [moulin_unaided::deal::{moulin_unaided::deal::Points}::add_dealt]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.Points.add_dealt
  (self : deal.Points) (channel : moulin_mpc.channel.Channel)
  (landed : moulin_mpc.channel.Landed) (i : Std.Usize) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × deal.Points)
  := do
  let i1 := alloc.vec.Vec.len channel.parties.signers
  let (self1, drawn) ←
    deal.Points.add_dealt_loop { start := 0#usize, «end» := i1 } self
      channel.parties.kind channel.parties.signers channel.parties.new
      channel.place channel.is_party channel.sid channel.digest
      channel.crs_seed channel.keys channel.next channel.task channel.waiting
      channel.own landed i 0#usize true
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Draw drawn
  ok (r, self1)

/-- [moulin_unaided::deal::inner]: loop body 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.inner_loop.body
  (weights : Slice moulin_core.field.Fp) (values : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ← Slice.index_usize weights i
    let f1 ← Slice.index_usize values i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add sum f2
    ok (cont (iter1, sum1))

/-- [moulin_unaided::deal::inner]: loop 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.inner_loop
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice moulin_core.field.Fp) (values : Slice moulin_core.field.Fp)
  (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => deal.inner_loop.body weights values iter1 sum1)
    (iter, sum)

/-- [moulin_unaided::deal::inner]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.inner
  (weights : Slice moulin_core.field.Fp) (values : Slice moulin_core.field.Fp)
  :
  Result moulin_core.field.Fp
  := do
  let i := Slice.len weights
  deal.inner_loop { start := 0#usize, «end» := i } weights values
    moulin_core.field.Fp.ZERO

/-- [moulin_unaided::deal::{moulin_unaided::deal::Points}::test_values]: loop body 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.Points.test_values_loop.body
  (self : deal.Points)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.mod_p
    let i ← share.SHARE_P + l
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) weights l
    let s := alloc.vec.Vec.deref v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.mod_p
    let s1 := alloc.vec.Vec.deref v2
    let f1 ← deal.inner s s1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let values1 ← alloc.vec.Vec.push values f2
    ok (cont (iter1, values1))

/-- [moulin_unaided::deal::{moulin_unaided::deal::Points}::test_values]: loop 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.Points.test_values_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Points)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => deal.Points.test_values_loop.body self weights
      iter1 values1)
    (iter, values)

/-- [moulin_unaided::deal::{moulin_unaided::deal::Points}::test_values]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.Points.test_values
  (self : deal.Points) (toss : moulin_mpc.toss.Coin) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) moulin_mpc.error.Abort)
  := do
  let r ← keygen.program.dealing_weights toss
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let values ←
      deal.Points.test_values_loop
        { start := 0#usize, «end» := rounds.TESTS_P } self val
        (alloc.vec.Vec.new moulin_core.field.Fp)
    let s := alloc.vec.Vec.deref values
    let v ←
      moulin_core.pack.write_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_mpc.error.Abort)
      residual

/-- [moulin_unaided::deal::wide_integers]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.wide_integers
  (coins : moulin_mpc.coins.Coins) :
  Result (core.result.Result (moulin_core.secret.Secret (alloc.vec.Vec
    Std.I128)) moulin_mpc.error.Abort)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 119#u8, 105#u8, 100#u8, 101#u8 ]))
  let r ← moulin_mpc.coins.Coins.impl.early coins s 0#u16
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let d ← moulin_mpc.engine.sample.Draws.fresh val
    let c ← moulin_mpc.engine.params.WIDE
    let i ← convert.WIDE
    let s1 ← moulin_mpc.engine.sample.wide d (Rust.toStr "wide") 0#usize c i
    ok (core.result.Result.Ok s1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
      (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::deal::encrypt_to]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.encrypt_to
  (channel : moulin_mpc.channel.Channel) (other : Std.Usize)
  (mod_p : Slice moulin_core.field.Fp) (mod_q : Slice moulin_core.field.Fq)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (alloc.vec.Vec
    Std.U8))
  := do
  let stream ← moulin_mpc.channel.Channel.key_stream channel other true
  let (r, out1, stream1) ←
    deal.encrypt moulin_core.field.Fp.Insts.Moulin_coreFieldScalar out mod_p
      stream
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, out2, _) ←
      deal.encrypt moulin_core.field.Fq.Insts.Moulin_coreFieldScalar out1 mod_q
        stream1
    ok (r1, out2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, out1)

/-- [moulin_unaided::deal::deal]: loop body 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.deal_loop0.body
  (wide : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (narrow : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done narrow)
  | some i =>
    let i1 ← Slice.index_usize wide i
    let f ←
      convert.of_wide moulin_core.field.Fq.Insts.Moulin_coreFieldScalar i1
    let narrow1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes narrow f
    ok (cont (iter1, narrow1))

/-- [moulin_unaided::deal::deal]: loop 0:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (wide : Slice Std.I128)
  (narrow : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, narrow1) => deal.deal_loop0.body wide iter1 narrow1)
    (iter, narrow)

/-- [moulin_unaided::deal::deal]: loop body 1:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.deal.deal_loop1.body
  (p : moulin_mpc.parties.Parties) (i : Std.Usize) (b : Bool)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option moulin_mpc.task.Task)
  (o2 : Option (alloc.vec.Vec moulin_mpc.wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (first : Std.Usize)
  (mod_p : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp)))
  (mod_q : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fq))) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (own : deal.Points) (drawn : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × deal.Points × Bool) ((alloc.vec.Vec Std.U8) × deal.Points ×
    Bool))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (out, own, drawn))
  | some k =>
    let i2 ← first + k
    if i2 = i
    then
      let (v1, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) own.mod_p
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
          mod_p k
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
      let s3 := alloc.vec.Vec.deref v2
      let s4 ←
        core.slice.Slice.copy_from_slice
          moulin_core.field.Fp.Insts.CoreMarkerCopy s1 s3
      let (v3, deref_mut_back2) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) own.mod_q
      let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
      let s6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
          mod_q k
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s6
      let s7 := alloc.vec.Vec.deref v4
      let s8 ←
        core.slice.Slice.copy_from_slice
          moulin_core.field.Fq.Insts.CoreMarkerCopy s5 s7
      let v5 := deref_mut_back3 s8
      let s9 := deref_mut_back2 v5
      let v6 := deref_mut_back1 s4
      let s10 := deref_mut_back v6
      ok (cont (iter1, out, { mod_p := s10, mod_q := s9 }, drawn))
    else
      let i3 ← first + k
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
          mod_p k
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
      let s2 := alloc.vec.Vec.deref v1
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
          mod_q k
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s3
      let s4 := alloc.vec.Vec.deref v2
      let (r, out1) ←
        deal.encrypt_to
          {
            parties := p,
            place := i,
            is_party := b,
            sid := a,
            digest := a1,
            crs_seed := o,
            keys := s,
            next := i1,
            task := o1,
            waiting := o2,
            own := v
          } i3 s2 s4 out
      let b1 ← core.result.Result.is_ok r
      ok (cont (iter1, out1, own, drawn && b1))

/-- [moulin_unaided::deal::deal]: loop 1:
    Source: 'moulin/unaided/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_unaided.deal.deal_loop1
  (iter : core.ops.range.Range Std.Usize) (p : moulin_mpc.parties.Parties)
  (i : Std.Usize) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (o1 : Option moulin_mpc.task.Task)
  (o2 : Option (alloc.vec.Vec moulin_mpc.wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (first : Std.Usize)
  (mod_p : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp)))
  (mod_q : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fq))) (out : alloc.vec.Vec Std.U8) (own : deal.Points)
  (drawn : Bool) :
  Result ((alloc.vec.Vec Std.U8) × deal.Points × Bool)
  := do
  loop
    (fun (iter1, out1, own1, drawn1) => deal.deal_loop1.body p i b a a1 o s i1
      o1 o2 v first mod_p mod_q iter1 out1 own1 drawn1)
    (iter, out, own, drawn)

/-- [moulin_unaided::deal::deal]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.deal
  (channel : moulin_mpc.channel.Channel) (coins : moulin_mpc.coins.Coins)
  («to» : moulin_mpc.parties.Side) (receivers : committee.Committee)
  (masks : Slice moulin_core.field.Fp) (wide : Slice Std.I128) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × deal.Points)
    moulin_mpc.error.Abort)
  := do
  let i := Slice.len wide
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fq i
  let narrow ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len wide
  let narrow1 ← deal.deal_loop0 { start := 0#usize, «end» := i1 } wide narrow
  let t ← committee.Committee.threshold receivers
  let n ← committee.Committee.size receivers
  let r ← moulin_mpc.parties.Parties.places channel.parties «to»
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 100#u8, 101#u8, 97#u8, 108#u8 ]))
  let r1 ← moulin_mpc.coins.Coins.impl.early coins s 0#u16
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r2, _) ←
      convert.share_out moulin_core.field.Fp.Insts.Moulin_coreFieldScalar masks
        t n val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) narrow1
      let s1 := alloc.vec.Vec.deref v1
      let s2 ←
        lift (Array.to_slice
          (Array.make 4#usize [ 100#u8, 101#u8, 97#u8, 108#u8 ]))
      let r3 ← moulin_mpc.coins.Coins.impl.early coins s2 1#u16
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r4, _) ←
          convert.share_out moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
            s1 t n val2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let own ← deal.Points.zero
          let (out, own1, drawn) ←
            deal.deal_loop1 { start := 0#usize, «end» := n } channel.parties
              channel.place channel.is_party channel.sid channel.digest
              channel.crs_seed channel.keys channel.next channel.task
              channel.waiting channel.own r.start val1 val3 (alloc.vec.Vec.new
              Std.U8) own true
          let r5 ← moulin_mpc.error.check moulin_mpc.error.Abort.Draw drawn
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (out, own1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec Std.U8) × deal.Points) (core.convert.FromSame
              moulin_mpc.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × deal.Points) (core.convert.FromSame
            moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × deal.Points) (core.convert.FromSame
          moulin_mpc.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × deal.Points) (core.convert.FromSame
        moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × deal.Points) (core.convert.FromSame
      moulin_mpc.error.Abort) residual

/-- [moulin_unaided::deal::test_round]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.test_round
  (pending : Slice moulin_core.field.Fp) (receivers : moulin_mpc.parties.Side)
  (listed : alloc.vec.Vec Std.U8) :
  Result moulin_mpc.channel.Round
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) pending { «end» := rounds.TESTS_P }
  let v ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fp)
      pending { start := rounds.TESTS_P }
  let v1 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ v, listed, v1 ] : Array
      (alloc.vec.Vec Std.U8) 3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len pending
  let i1 ← i - rounds.TESTS_P
  let v2 ← rounds.deal_test receivers i1
  moulin_mpc.channel.Round.new v2 ret

/-- [moulin_unaided::deal::receive_test]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.receive_test
  (program : moulin_mpc.program.Program) (landed : moulin_mpc.channel.Landed) :
  Result moulin_mpc.program.Program
  := do
  let opened ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let v ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 2#usize
  let s := alloc.vec.Vec.deref v
  let opened1 ←
    alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
      opened s
  let s1 := alloc.vec.Vec.deref opened1
  moulin_mpc.program.Program.receive program s1

/-- [moulin_unaided::deal::test_degree]:
    Source: 'moulin/unaided/src/deal.rs' -/
def _root_.moulin_unaided.deal.test_degree
  (landed : moulin_mpc.channel.Landed) (threshold : Std.Usize) :
  Result (core.result.Result Unit moulin_mpc.error.Abort)
  := do
  let points ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let v ←
    moulin_mpc.channel.Landed.listed
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 1#usize
  let s := alloc.vec.Vec.deref v
  let points1 ←
    alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
      points s
  let b ←
    convert.low_degree moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      points1 rounds.TESTS_P threshold
  moulin_mpc.error.check moulin_mpc.error.Abort.DegreeModP b

end moulin_unaided
