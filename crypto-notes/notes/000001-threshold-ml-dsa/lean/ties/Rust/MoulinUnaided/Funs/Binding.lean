-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinCore.Models.Hash
import Rust.MoulinUnaided.Funs.Labels
import Rust.MoulinUnaided.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::binding::lagrange_hash]: loop body 0:
    Source: 'moulin/unaided/src/binding.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.binding.lagrange_hash_loop.body
  (k : moulin_mpc.task.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (mod_p : alloc.vec.Vec moulin_core.field.Fp)
  (mod_q : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec moulin_core.field.Fq))
    ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (mod_p, mod_q))
  | some place =>
    let f ←
      moulin_mpc.parties.Parties.lagrange
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        { kind := k, signers := v, new := i } place
    let mod_p1 ← alloc.vec.Vec.push mod_p f
    let f1 ←
      moulin_mpc.parties.Parties.lagrange
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
        { kind := k, signers := v, new := i } place
    let mod_q1 ← alloc.vec.Vec.push mod_q f1
    ok (cont (iter1, mod_p1, mod_q1))

/-- [moulin_unaided::binding::lagrange_hash]: loop 0:
    Source: 'moulin/unaided/src/binding.rs' -/
@[rust_loop]
def _root_.moulin_unaided.binding.lagrange_hash_loop
  (iter : core.ops.range.Range Std.Usize) (k : moulin_mpc.task.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (mod_p : alloc.vec.Vec moulin_core.field.Fp)
  (mod_q : alloc.vec.Vec moulin_core.field.Fq) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, mod_p1, mod_q1) => binding.lagrange_hash_loop.body k v i iter1
      mod_p1 mod_q1)
    (iter, mod_p, mod_q)

/-- [moulin_unaided::binding::lagrange_hash]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.lagrange_hash
  (channel : moulin_mpc.channel.Channel) : Result (Array Std.U8 64#usize) := do
  let i := alloc.vec.Vec.len channel.parties.signers
  let (mod_p, mod_q) ←
    binding.lagrange_hash_loop { start := 0#usize, «end» := i }
      channel.parties.kind channel.parties.signers channel.parties.new
      (alloc.vec.Vec.new moulin_core.field.Fp) (alloc.vec.Vec.new
      moulin_core.field.Fq)
  let s := alloc.vec.Vec.deref mod_p
  let v ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref mod_q
  let v1 ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s2
  let s3 := alloc.vec.Vec.deref v1
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ s1, s3 ]))
  moulin_core.hash.hash labels.LAGRANGE s4

/-- [moulin_unaided::binding::pad_nonces]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.pad_nonces
  (channel : moulin_mpc.channel.Channel) (values : Slice moulin_core.field.Fp)
  :
  Result (Slice moulin_core.field.Fp)
  := do
  let s ← lift (Array.to_slice channel.digest)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← binding.lagrange_hash channel
  let s1 ← lift (Array.to_slice a)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  moulin_mpc.channel.Channel.add_zero
    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar channel labels.NONCE_PAD
    s2 values

/-- [moulin_unaided::binding::pad_key_share]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.pad_key_share
  (channel : moulin_mpc.channel.Channel) (values : Slice moulin_core.field.Fq)
  :
  Result (Slice moulin_core.field.Fq)
  := do
  let s ← lift (Array.to_slice channel.digest)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← binding.lagrange_hash channel
  let s1 ← lift (Array.to_slice a)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  moulin_mpc.channel.Channel.add_zero
    moulin_core.field.Fq.Insts.Moulin_coreFieldScalar channel labels.SHARE s2
    values

/-- [moulin_unaided::binding::pad_loading]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.pad_loading
  (channel : moulin_mpc.channel.Channel) (values : Slice moulin_core.field.Fp)
  :
  Result (Slice moulin_core.field.Fp)
  := do
  let s ← lift (Array.to_slice channel.digest)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← binding.lagrange_hash channel
  let s1 ← lift (Array.to_slice a)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  moulin_mpc.channel.Channel.add_zero
    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar channel labels.LOAD s2
    values

/-- [moulin_unaided::binding::params]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.params
  (set : Std.U8) (signers : Std.Usize) :
  Result (Option moulin_core.params.Params)
  := do
  if set = 0#u8
  then
    moulin_core.params.for_signers moulin_core.params.KeyDist.Fips204 signers
  else
    if set = 1#u8
    then
      if signers <= 32#usize
      then moulin_core.params.named 32#usize
      else
        if set = 2#u8
        then
          if signers <= 128#usize
          then moulin_core.params.named 128#usize
          else
            if set = 3#u8
            then moulin_core.params.narrow_for_signers signers
            else ok none
        else
          if set = 3#u8
          then moulin_core.params.narrow_for_signers signers
          else ok none
    else
      if set = 2#u8
      then
        if signers <= 128#usize
        then moulin_core.params.named 128#usize
        else
          if set = 3#u8
          then moulin_core.params.narrow_for_signers signers
          else ok none
      else
        if set = 3#u8
        then moulin_core.params.narrow_for_signers signers
        else ok none

/-- [moulin_unaided::binding::identity_keys]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.identity_keys
  (seed : Array Std.U8 64#usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
  let kem ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
  let coins ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let stream ← moulin_core.hash.g labels.IDENTITY s1
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) kem
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (stream1, s3) ← moulin_core.hash.Stream.fill stream s2
  let (v3, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) coins
  let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
  let (_, s5) ← moulin_core.hash.Stream.fill stream1 s4
  let v4 := deref_mut_back1 s3
  let kem1 := deref_mut_back v4
  let v5 := deref_mut_back3 s5
  let coins1 := deref_mut_back2 v5
  ok (kem1, coins1)

/-- [moulin_unaided::binding::stored_key]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.stored_key
  (channel : moulin_mpc.channel.Channel) (other : Std.Usize) :
  Result (moulin_core.secret.Secret (Array Std.U8 32#usize))
  := do
  let (low, high) ← moulin_mpc.channel.Channel.pair_numbers channel other
  let s ← moulin_mpc.channel.Channel.key channel other
  let s1 := alloc.vec.Vec.deref low
  let s2 := alloc.vec.Vec.deref high
  let s3 ← lift (Array.to_slice channel.sid)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let s5 ← moulin_core.hash.prf s labels.STORED s4
  let (a, _) ← moulin_core.hash.Stream.bytes 32#usize s5
  moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [moulin_unaided::binding::pad_conversion]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.pad_conversion
  (channel : moulin_mpc.channel.Channel) (values : Slice moulin_core.field.Fp)
  :
  Result (Slice moulin_core.field.Fp)
  := do
  let s ← lift (Array.to_slice channel.digest)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  moulin_mpc.channel.Channel.add_zero
    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar channel labels.LOAD s1
    values

/-- [moulin_unaided::binding::pad_online]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.pad_online
  (channel : moulin_mpc.channel.Channel) (round : Std.U8)
  (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ round ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s ← lift (Array.to_slice channel.digest)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ ret, v ]))
  moulin_mpc.channel.Channel.add_zero
    moulin_core.field.Fp.Insts.Moulin_coreFieldScalar channel labels.ONLINE s1
    values

/-- [moulin_unaided::binding::bind_picks]: loop body 0:
    Source: 'moulin/unaided/src/binding.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.binding.bind_picks_loop.body
  (picks : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let v ← Slice.index_usize picks i
    let s := alloc.vec.Vec.deref v
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let parts1 ← alloc.vec.Vec.push parts v1
    ok (cont (iter1, parts1))

/-- [moulin_unaided::binding::bind_picks]: loop 0:
    Source: 'moulin/unaided/src/binding.rs' -/
@[rust_loop]
def _root_.moulin_unaided.binding.bind_picks_loop
  (iter : core.ops.range.Range Std.Usize)
  (picks : Slice (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parts1) => binding.bind_picks_loop.body picks iter1 parts1)
    (iter, parts)

/-- [moulin_unaided::binding::bind_picks]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.bind_picks
  (channel : moulin_mpc.channel.Channel) (picks : Slice (alloc.vec.Vec Std.U8))
  :
  Result moulin_mpc.channel.Channel
  := do
  let s ← lift (Array.to_slice channel.digest)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len picks
  let parts ←
    binding.bind_picks_loop { start := 0#usize, «end» := i } picks ret
  let s1 := alloc.vec.Vec.deref parts
  let a ← moulin_core.hash.hash_owned labels.PICK s1
  ok { channel with digest := a }

/-- [moulin_unaided::binding::bind_vectors]: loop body 0:
    Source: 'moulin/unaided/src/binding.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.binding.bind_vectors_loop.body
  (vectors1 : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some l =>
    let v ← Slice.index_usize vectors1 l
    let s := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.pack.write_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
    let parts1 ← alloc.vec.Vec.push parts v1
    ok (cont (iter1, parts1))

/-- [moulin_unaided::binding::bind_vectors]: loop 0:
    Source: 'moulin/unaided/src/binding.rs' -/
@[rust_loop]
def _root_.moulin_unaided.binding.bind_vectors_loop
  (iter : core.ops.range.Range Std.Usize)
  (vectors1 : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parts1) => binding.bind_vectors_loop.body vectors1 iter1
      parts1)
    (iter, parts)

/-- [moulin_unaided::binding::bind_vectors]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.bind_vectors
  (channel : moulin_mpc.channel.Channel)
  (vectors1 : Slice (alloc.vec.Vec moulin_core.field.Fp)) :
  Result moulin_mpc.channel.Channel
  := do
  let s ← lift (Array.to_slice channel.digest)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len vectors1
  let parts ←
    binding.bind_vectors_loop { start := 0#usize, «end» := i } vectors1 ret
  let s1 := alloc.vec.Vec.deref parts
  let a ← moulin_core.hash.hash_owned labels.VECTORS s1
  ok { channel with digest := a }

/-- [moulin_unaided::binding::bind_weights]: loop body 1:
    Source: 'moulin/unaided/src/binding.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.binding.bind_weights_loop0_loop0.body
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        1280#usize)) weights j
    let i ← Array.index_usize a k
    let i1 ← i + 128#i16
    let byte ← lift (IScalar.hcast .U16 i1)
    massert (byte < 256#u16)
    let i2 ← lift (UScalar.cast .U8 byte)
    let bytes1 ← alloc.vec.Vec.push bytes i2
    ok (cont (iter1, bytes1))

/-- [moulin_unaided::binding::bind_weights]: loop 1:
    Source: 'moulin/unaided/src/binding.rs' -/
@[rust_loop]
def _root_.moulin_unaided.binding.bind_weights_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) (j : Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => binding.bind_weights_loop0_loop0.body weights j
      iter1 bytes1)
    (iter, bytes)

/-- [moulin_unaided::binding::bind_weights]: loop body 0:
    Source: 'moulin/unaided/src/binding.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.binding.bind_weights_loop0.body
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        1280#usize)) weights j
    let s ← lift (Array.to_slice a)
    let i := Slice.len s
    let bytes := alloc.vec.Vec.with_capacity Std.U8 i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        1280#usize)) weights j
    let s1 ← lift (Array.to_slice a1)
    let i1 := Slice.len s1
    let bytes1 ←
      binding.bind_weights_loop0_loop0 { start := 0#usize, «end» := i1 }
        weights j bytes
    let parts1 ← alloc.vec.Vec.push parts bytes1
    ok (cont (iter1, parts1))

/-- [moulin_unaided::binding::bind_weights]: loop 0:
    Source: 'moulin/unaided/src/binding.rs' -/
@[rust_loop]
def _root_.moulin_unaided.binding.bind_weights_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parts1) => binding.bind_weights_loop0.body weights iter1
      parts1)
    (iter, parts)

/-- [moulin_unaided::binding::bind_weights]:
    Source: 'moulin/unaided/src/binding.rs' -/
def _root_.moulin_unaided.binding.bind_weights
  (channel : moulin_mpc.channel.Channel)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize)) :
  Result moulin_mpc.channel.Channel
  := do
  let s ← lift (Array.to_slice channel.digest)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := alloc.vec.Vec.len weights
  let parts ←
    binding.bind_weights_loop0 { start := 0#usize, «end» := i } weights ret
  let s1 := alloc.vec.Vec.deref parts
  let a ← moulin_core.hash.hash_owned labels.WEIGHTS s1
  ok { channel with digest := a }

end moulin_unaided
