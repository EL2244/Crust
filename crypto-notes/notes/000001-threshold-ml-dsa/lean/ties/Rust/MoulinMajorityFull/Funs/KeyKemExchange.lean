-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.Prep
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Rounds
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Guard
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Host
import Rust.MoulinMajorityFull.Models.Line
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::key::kem_exchange::half]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.half
  (secret1 : Slice Std.U8) (parties : ((Slice Std.U8) × (Slice Std.U8)))
  (context : Array Std.U8 64#usize)
  (ciphertexts : ((Slice Std.U8) × (Slice Std.U8))) :
  Result (secret.Secret (Array Std.U8 64#usize))
  := do
  let (s, s1) := parties
  let (s2, s3) := ciphertexts
  let s4 ← lift (Array.to_slice context)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s4, s2, s3 ]))
  let s6 ← hash.prf secret1 (Rust.toStr "pair") s5
  let (a, _) ← hash.Stream.bytes 64#usize s6
  secret.Secret.new (Array.Insts.Moulin_majority_fullSecretWipe 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [moulin_majority_full::key::kem_exchange::pair_key]: loop body 0:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.kem_exchange.pair_key_loop.body
  (other : secret.Secret (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (key1 : secret.Secret (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret (Array
    Std.U8 64#usize))) (secret.Secret (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key1)
  | some b =>
    let a ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.Moulin_majority_fullSecretWipe 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) other
    let i ← Array.index_usize a b
    let (a1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.Moulin_majority_fullSecretWipe 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) key1
    let i1 ← Array.index_usize a1 b
    let i2 ← lift (i1 ^^^ i)
    let a2 ← Array.update a1 b i2
    let s := deref_mut_back a2
    ok (cont (iter1, s))

/-- [moulin_majority_full::key::kem_exchange::pair_key]: loop 0:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.kem_exchange.pair_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (key1 : secret.Secret (Array Std.U8 64#usize))
  (other : secret.Secret (Array Std.U8 64#usize)) :
  Result (secret.Secret (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, key2) => key.kem_exchange.pair_key_loop.body other iter1 key2)
    (iter, key1)

/-- [moulin_majority_full::key::kem_exchange::pair_key]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.pair_key
  (parties : ((Slice Std.U8) × (Slice Std.U8))) (lower : Bool)
  (context : Array Std.U8 64#usize) (sent : ((Slice Std.U8) × (Slice Std.U8)))
  (secrets : ((Slice Std.U8) × (Slice Std.U8))) :
  Result (secret.Secret (Array Std.U8 64#usize))
  := do
  let (s, s1) := parties
  let (s2, s3) := sent
  let (s4, s5) := secrets
  let (s6, s7) ← if lower
                 then ok sent
                 else ok (s3, s2)
  let key1 ← key.kem_exchange.half s4 parties context (s6, s7)
  let other ← key.kem_exchange.half s5 (s1, s) context (s6, s7)
  key.kem_exchange.pair_key_loop { start := 0#usize, «end» := link.PAIR_KEY }
    key1 other

/-- [moulin_majority_full::key::kem_exchange::pair_key_at]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.pair_key_at
  (link1 : link.Link) (context : Array Std.U8 64#usize)
  (t : ((Slice Std.U8) × (Slice Std.U8) × (Slice Std.U8)))
  (p : (Std.Usize × Std.Usize)) (keys : Slice Std.U8) :
  Result (link.Link × (Slice Std.U8))
  := do
  let (sent, secrets, got) := t
  let (j, k) := p
  let i ← rounds.CIPHERTEXT * k
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) got
      { start := i }
  let «from» ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s { «end» := rounds.CIPHERTEXT }
  let (secret1, l) ← link.line.Line.decapsulate link1.line «from»
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let own ← quorum.Quorum.part q link1.place
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let other ← quorum.Quorum.part q1 j
  let i1 ← rounds.CIPHERTEXT * k
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sent
      { start := i1 }
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s1 { «end» := rounds.CIPHERTEXT }
  let s3 := alloc.vec.Vec.deref own
  let s4 := alloc.vec.Vec.deref other
  let i2 ← 32#usize * k
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) secrets
      { start := i2 }
  let s6 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s5 { «end» := 32#usize }
  let a ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.Moulin_majority_fullSecretWipe 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) secret1
  let s7 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let key1 ←
    key.kem_exchange.pair_key (s3, s4) (link1.place < j) context (s2, «from»)
      (s6, s7)
  let i3 ← link.PAIR_KEY * j
  let (s8, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) keys
      { start := i3 }
  let (s9, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s8
      { «end» := link.PAIR_KEY }
  let a1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.Moulin_majority_fullSecretWipe 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) key1
  let s10 ← lift (Array.to_slice a1)
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
  let s12 := index_mut_back1 s11
  let keys1 := index_mut_back s12
  ok ({ link1 with line := l }, keys1)

/-- [moulin_majority_full::key::kem_exchange::pair_keys]: loop body 0:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.kem_exchange.pair_keys_loop.body
  (context : Array Std.U8 64#usize) (s : Slice Std.U8) (s1 : Slice Std.U8)
  (s2 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (link1 : link.Link) (keys : secret.Secret (alloc.vec.Vec Std.U8))
  (k : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.Link ×
    (secret.Secret (alloc.vec.Vec Std.U8)) × Std.Usize) (link.Link ×
    (secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (link1, keys))
  | some j =>
    if j != link1.place
    then
      let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
      let b ← quorum.Quorum.made q link1.place j
      if b
      then
        let (v, deref_mut_back) ←
          secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) keys
        let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
        let (link2, s4) ←
          key.kem_exchange.pair_key_at link1 context (s, s1, s2) (j, k) s3
        let k1 ← k + 1#usize
        let v1 := deref_mut_back1 s4
        let keys1 := deref_mut_back v1
        ok (cont (iter1, link2, keys1, k1))
      else ok (cont (iter1, link1, keys, k))
    else ok (cont (iter1, link1, keys, k))

/-- [moulin_majority_full::key::kem_exchange::pair_keys]: loop 0:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.kem_exchange.pair_keys_loop
  (iter : core.ops.range.Range Std.Usize) (link1 : link.Link)
  (context : Array Std.U8 64#usize) (s : Slice Std.U8) (s1 : Slice Std.U8)
  (s2 : Slice Std.U8) (keys : secret.Secret (alloc.vec.Vec Std.U8))
  (k : Std.Usize) :
  Result (link.Link × (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, link2, keys1, k1) => key.kem_exchange.pair_keys_loop.body
      context s s1 s2 iter1 link2 keys1 k1)
    (iter, link1, keys, k)

/-- [moulin_majority_full::key::kem_exchange::pair_keys]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.pair_keys
  (link1 : link.Link) (context : Array Std.U8 64#usize)
  (made : ((Slice Std.U8) × (Slice Std.U8) × (Slice Std.U8)))
  (keys : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result ((alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8))) × link.Link)
  := do
  let (s, s1, s2) := made
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let all ← quorum.Quorum.places q quorum.Side.All
  let (link2, keys1) ←
    key.kem_exchange.pair_keys_loop all link1 context s s1 s2 keys 0#usize
  let a ← alloc.sync.Arc.new keys1
  ok (a, link2)

/-- [moulin_majority_full::key::kem_exchange::k1_keys]: loop body 0:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.kem_exchange.k1_keys_loop.body
  (received : link.received.Received) (iter : core.ops.range.Range Std.Usize)
  (got : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done got)
  | some i =>
    let s ← link.received.Received.private received i
    let got1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 got s
    ok (cont (iter1, got1))

/-- [moulin_majority_full::key::kem_exchange::k1_keys]: loop 0:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.kem_exchange.k1_keys_loop
  (iter : core.ops.range.Range Std.Usize) (received : link.received.Received)
  (got : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, got1) => key.kem_exchange.k1_keys_loop.body received iter1
      got1)
    (iter, got)

/-- [moulin_majority_full::key::kem_exchange::k1_keys]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.k1_keys
  (link1 : link.Link) (received : link.received.Received)
  (context : Array Std.U8 64#usize) (p : ((Slice Std.U8) × (Slice Std.U8)))
  (keys : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result link.Link
  := do
  let (sent, secrets) := p
  let i ← link.received.Received.count received
  let got ←
    key.kem_exchange.k1_keys_loop { start := 1#usize, «end» := i } received
      (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref got
  let (a, link2) ←
    key.kem_exchange.pair_keys link1 context (sent, secrets, s) keys
  link.Link.key_run { link2 with keys := a }

/-- [moulin_majority_full::key::kem_exchange::encapsulate_to]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.encapsulate_to
  (key1 : Slice Std.U8) (fresh : hash.Stream)
  (ciphertexts : secret.Secret (alloc.vec.Vec Std.U8))
  (secrets : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (Bool × hash.Stream × (secret.Secret (alloc.vec.Vec Std.U8)) ×
    (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (a, fresh1) ← hash.Stream.bytes 32#usize fresh
  let coins ←
    secret.Secret.new (Array.Insts.Moulin_majority_fullSecretWipe 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.Moulin_majority_fullSecretWipe 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) coins
  let o ← participant.host.encapsulate key1 a1
  match o with
  | none => ok (false, fresh1, ciphertexts, secrets)
  | some p =>
    let (ciphertext, secret1) := p
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) ciphertext
    let s := alloc.vec.Vec.deref v
    let ciphertexts1 ←
      secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes
        ciphertexts s
    let a2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.Moulin_majority_fullSecretWipe 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) secret1
    let s1 ← lift (Array.to_slice a2)
    let secrets1 ←
      secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes
        secrets s1
    ok (true, fresh1, ciphertexts1, secrets1)

/-- [moulin_majority_full::key::kem_exchange::host]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.host
  (committee : key_share.Committee) (party : Std.U8) :
  Result (core.result.Result Unit End)
  := do
  let s ← key_share.Committee.key committee party
  let b ← participant.host.kem_valid s
  check Test.KemInput b

/-- [moulin_majority_full::key::kem_exchange::encapsulate]: loop body 0:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.kem_exchange.encapsulate_loop.body
  (quorum1 : quorum.Quorum) (place : Std.Usize) (old : key_share.Committee)
  (new : key_share.Committee) (iter : core.ops.range.Range Std.Usize)
  (fresh : hash.Stream) (ciphertexts : secret.Secret (alloc.vec.Vec Std.U8))
  (secrets : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    (secret.Secret (alloc.vec.Vec Std.U8)) × (secret.Secret (alloc.vec.Vec
    Std.U8))) ((core.result.Result ((secret.Secret (alloc.vec.Vec Std.U8)) ×
    (secret.Secret (alloc.vec.Vec Std.U8))) End) × hash.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (ciphertexts, secrets), fresh))
  | some other =>
    if other != place
    then
      let b ← quorum.Quorum.made quorum1 place other
      if b
      then
        let b1 ← quorum.Quorum.is_new quorum1 other
        let committee ← if b1
                        then ok new
                        else ok old
        let party ← quorum.Quorum.point quorum1 other
        let r ← key.kem_exchange.host committee party
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s ← key_share.Committee.key committee party
          let (made, fresh1, ciphertexts1, secrets1) ←
            key.kem_exchange.encapsulate_to s fresh ciphertexts secrets
          guard.hold made
          ok (cont (iter1, fresh1, ciphertexts1, secrets1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((secret.Secret (alloc.vec.Vec Std.U8)) × (secret.Secret
              (alloc.vec.Vec Std.U8))) (core.convert.FromSame End) residual
          ok (done (r1, fresh))
      else ok (cont (iter1, fresh, ciphertexts, secrets))
    else ok (cont (iter1, fresh, ciphertexts, secrets))

/-- [moulin_majority_full::key::kem_exchange::encapsulate]: loop 0:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.kem_exchange.encapsulate_loop
  (iter : core.ops.range.Range Std.Usize) (quorum1 : quorum.Quorum)
  (place : Std.Usize) (fresh : hash.Stream) (old : key_share.Committee)
  (new : key_share.Committee)
  (ciphertexts : secret.Secret (alloc.vec.Vec Std.U8))
  (secrets : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result ((secret.Secret (alloc.vec.Vec Std.U8)) ×
    (secret.Secret (alloc.vec.Vec Std.U8))) End) × hash.Stream)
  := do
  loop
    (fun (iter1, fresh1, ciphertexts1, secrets1) =>
      key.kem_exchange.encapsulate_loop.body quorum1 place old new iter1 fresh1
      ciphertexts1 secrets1)
    (iter, fresh, ciphertexts, secrets)

/-- [moulin_majority_full::key::kem_exchange::encapsulate]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.encapsulate
  (quorum1 : quorum.Quorum) (place : Std.Usize)
  (p : (key_share.Committee × key_share.Committee)) (fresh : hash.Stream) :
  Result ((core.result.Result ((secret.Secret (alloc.vec.Vec Std.U8)) ×
    (secret.Secret (alloc.vec.Vec Std.U8))) End) × hash.Stream)
  := do
  let (old, new) := p
  let ciphertexts ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let secrets ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let all ← quorum.Quorum.places quorum1 quorum.Side.All
  key.kem_exchange.encapsulate_loop all quorum1 place fresh old new ciphertexts
    secrets

/-- [moulin_majority_full::key::kem_exchange::encapsulate_fresh]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.encapsulate_fresh
  (line : link.line.Line) (quorum1 : quorum.Quorum) (place : Std.Usize)
  (committees : Array key_share.Committee 2#usize) :
  Result ((core.result.Result ((secret.Secret (alloc.vec.Vec Std.U8)) ×
    (secret.Secret (alloc.vec.Vec Std.U8))) End) × link.line.Line)
  := do
  let (r, line1) ← link.line.Line.fresh line hash.FOR_KEM
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let c ← Array.index_usize committees 0#usize
    let c1 ← Array.index_usize committees 1#usize
    let (r1, _) ← key.kem_exchange.encapsulate quorum1 place (c, c1) val
    ok (r1, line1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((secret.Secret (alloc.vec.Vec Std.U8)) × (secret.Secret (alloc.vec.Vec
        Std.U8))) (core.convert.FromSame End) residual
    ok (r1, line1)

/-- [moulin_majority_full::key::kem_exchange::k1_data]: loop body 0:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.key.kem_exchange.k1_data_loop.body
  (sent : secret.Secret (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some _ =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) sent
    let s := alloc.vec.Vec.deref v
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let data1 ← alloc.vec.Vec.push data v1
    ok (cont (iter1, data1))

/-- [moulin_majority_full::key::kem_exchange::k1_data]: loop 0:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.key.kem_exchange.k1_data_loop
  (iter : core.ops.range.Range Std.Usize)
  (sent : secret.Secret (alloc.vec.Vec Std.U8))
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, data1) => key.kem_exchange.k1_data_loop.body sent iter1 data1)
    (iter, data)

/-- [moulin_majority_full::key::kem_exchange::k1_data]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.k1_data
  (link1 : link.Link) (committees : Array key_share.Committee 2#usize)
  (count : Std.Usize) :
  Result ((core.result.Result ((secret.Secret (alloc.vec.Vec Std.U8)) ×
    (secret.Secret (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) End) × link.Link)
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let (r, l) ←
    key.kem_exchange.encapsulate_fresh link1.line q link1.place committees
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (sent, secrets) := val
    let (r1, l1) ← link.line.Line.fresh l hash.FOR_NONCE
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (nonce, _) ← prep.nonce val1
      let data := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) count
      let data1 ← alloc.vec.Vec.push data nonce
      let data2 ←
        key.kem_exchange.k1_data_loop { start := 1#usize, «end» := count } sent
          data1
      ok (core.result.Result.Ok (sent, secrets, data2),
        { link1 with line := l1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((secret.Secret (alloc.vec.Vec Std.U8)) × (secret.Secret
          (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame End) residual
      ok (r2, { link1 with line := l1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((secret.Secret (alloc.vec.Vec Std.U8)) × (secret.Secret (alloc.vec.Vec
        Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame End) residual
    ok (r1, { link1 with line := l })

/-- [moulin_majority_full::key::kem_exchange::exchange_keys]:
    Source: 'moulin/majority-full/src/key/kem_exchange.rs' -/
def _root_.moulin_majority_full.key.kem_exchange.exchange_keys
  (link1 : link.Link) (task1 : task.Task)
  (p : ((Array key_share.Committee 2#usize) × (Array Std.U8 64#usize)))
  (fields : alloc.vec.Vec wire.Field)
  (keys : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit End) × link.Link)
  := do
  let (committees, context) := p
  let i := alloc.vec.Vec.len fields
  let (r, link2) ← key.kem_exchange.k1_data link1 committees i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (sent, secrets, data) := val
    let (r1, link3) ← link.Link.open link2 task1 fields data
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) sent
      let s := alloc.vec.Vec.deref v
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) secrets
      let s1 := alloc.vec.Vec.deref v1
      let link4 ← key.kem_exchange.k1_keys link3 val1 context (s, s1) keys
      ok (core.result.Result.Ok (), link4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame End) residual
      ok (r2, link3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, link2)

end moulin_majority_full
