-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Types
import Rust.Mldsa.Funs.Encode
import Rust.Mldsa.Funs.Hash
import Rust.Mldsa.Funs.Keccak
import Rust.Mldsa.Funs.Params
import Rust.Mldsa.Funs.Ring
import Rust.Mldsa.Funs.Round
import Rust.Mldsa.Funs.Sample
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::sign::MAX_ATTEMPTS]
    Source: 'common/mldsa/src/sign.rs' -/
@[global_simps, irreducible] def _root_.mldsa.sign.MAX_ATTEMPTS : Std.U32 := 1000#u32

/-- [mldsa::sign::STACK]
    Source: 'common/mldsa/src/sign.rs' -/
@[global_simps, irreducible]
def _root_.mldsa.sign.STACK : Result Std.Usize := 192#usize * 1024#usize

/-- [mldsa::sign::reaches]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.reaches (x : Std.U32) (bound : Std.U32) : Result Std.U32 := do
  let i ← bound - 1#u32
  let i1 ← lift (core.num.U32.wrapping_sub i x)
  i1 >>> 31#i32

/-- [mldsa::sign::split_public]: loop body 0:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop_body]
def _root_.mldsa.sign.split_public_loop.body
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (t1 : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × (Array (Array Std.U32 256#usize) 8#usize)) ((Slice (Array
    Std.U32 256#usize)) × (Array (Array Std.U32 256#usize) 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, t1))
  | some r =>
    let a ← Slice.index_usize t r
    let (high, low) ← round.power2rounds a
    let a1 ← Array.update t1 r high
    let a2 ← ring.lifted low
    let s ← Slice.update t r a2
    ok (cont (iter1, s, a1))

/-- [mldsa::sign::split_public]: loop 0:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop]
def _root_.mldsa.sign.split_public_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (t1 : Array (Array Std.U32 256#usize) 8#usize) :
  Result ((Slice (Array Std.U32 256#usize)) × (Array (Array Std.U32 256#usize)
    8#usize))
  := do
  loop
    (fun (iter1, t2, t11) => sign.split_public_loop.body iter1 t2 t11)
    (iter, t, t1)

/-- [mldsa::sign::split_public]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.split_public
  (set : params.Set) (rho : Array Std.U8 32#usize)
  (t : Slice (Array Std.U32 256#usize)) (pk : Slice Std.U8) :
  Result ((Slice (Array Std.U32 256#usize)) × (Slice Std.U8))
  := do
  let a := Array.repeat 256#usize 0#u32
  let t1 := Array.repeat 8#usize a
  let p ← params.Set.params set
  let (t2, t11) ←
    sign.split_public_loop { start := 0#usize, «end» := p.k } t t1
  let s ← lift (Array.to_slice t11)
  let pk1 ← encode.pk_encode set rho s pk
  ok (t2, pk1)

/-- [mldsa::sign::make_keys]: loop body 0:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop_body]
def _root_.mldsa.sign.make_keys_loop.body
  (a : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (a1 : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a1)
  | some r =>
    let (a2, index_mut_back) ← Array.index_mut_usize a1 r
    let a3 ← Array.index_usize a r
    let a4 ← ring.add_assign a2 a3
    let a5 := index_mut_back a4
    ok (cont (iter1, a5))

/-- [mldsa::sign::make_keys]: loop 0:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop]
def _root_.mldsa.sign.make_keys_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 8#usize)
  (a1 : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, a2) => sign.make_keys_loop.body a iter1 a2)
    (iter, a1)

/-- [mldsa::sign::make_keys]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.make_keys
  (set : params.Set) (seed : Array Std.U8 32#usize) (pk : Slice Std.U8)
  (sk : Slice Std.U8) :
  Result (Bool × (Slice Std.U8) × (Slice Std.U8))
  := do
  let p ← params.Set.params set
  let i := Slice.len pk
  let i1 ← params.Set.pk_len set
  if i != i1
  then ok (false, pk, sk)
  else
    let i2 := Slice.len sk
    let i3 ← params.Set.sk_len set
    if i2 != i3
    then ok (false, pk, sk)
    else
      let a := Array.repeat 32#usize 0#u8
      let a1 := Array.repeat 32#usize 0#u8
      let a2 := Array.repeat 256#usize 0#u32
      let a3 := Array.repeat 7#usize a2
      let a4 := Array.repeat 256#usize 0#u32
      let a5 := Array.repeat 8#usize a4
      let a6 := Array.repeat 256#usize 0#u32
      let a7 := Array.repeat 8#usize a6
      let rho_secret := Array.repeat 64#usize 0#u8
      let x ← keccak.Xof.shake256
      let s ← lift (Array.to_slice seed)
      let x1 ← keccak.Xof.with x s
      let i4 ← lift (UScalar.cast .U8 p.k)
      let i5 ← lift (UScalar.cast .U8 p.l)
      let s1 ← lift (Array.to_slice (Array.make 2#usize [ i4, i5 ]))
      let x2 ← keccak.Xof.with x1 s1
      let stream ← keccak.Xof.finish x2
      let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let (stream1, s3) ← keccak.Stream.squeeze stream s2
      let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut rho_secret)
      let (stream2, s5) ← keccak.Stream.squeeze stream1 s4
      let (s6, to_slice_mut_back2) ← lift (Array.to_slice_mut a1)
      let (_, s7) ← keccak.Stream.squeeze stream2 s6
      let a8 := to_slice_mut_back s3
      let s8 ← lift (Array.to_slice a8)
      ct.open_slice core.marker.CopyU8 s8
      let (a9, whole) ← sample.try_expand_a set a8
      let rho_secret1 := to_slice_mut_back1 s5
      let (s9, to_slice_mut_back3) ← lift (Array.to_slice_mut a3)
      let (s10, to_slice_mut_back4) ← lift (Array.to_slice_mut a5)
      let (b, s11, s12) ← sample.expand_s set rho_secret1 s9 s10
      let short ← ct.open core.core.marker.CopyBool b
      if whole
      then
        if short
        then
          let a10 := to_slice_mut_back3 s11
          let s13 ← lift (Array.to_slice a10)
          let (s14, to_slice_mut_back5) ← lift (Array.to_slice_mut a7)
          let s15 ← ring.Matrix.times a9 s13 s14
          let a11 := to_slice_mut_back5 s15
          let a12 := to_slice_mut_back4 s12
          let a13 := to_slice_mut_back2 s7
          let a14 ←
            sign.make_keys_loop { start := 0#usize, «end» := p.k } a12 a11
          let (s16, to_slice_mut_back6) ← lift (Array.to_slice_mut a14)
          let (s17, pk1) ← sign.split_public set a8 s16 pk
          ct.open_slice core.marker.CopyU8 pk1
          let a15 ← hash.tr pk1
          let a16 := to_slice_mut_back6 s17
          let sk1 ←
            encode.sk_encode set
              {
                rho := a8,
                key := a13,
                tr := a15,
                s1 := a10,
                s2 := a12,
                t0 := a16
              } sk
          ok (true, pk1, sk1)
        else ok (false, pk, sk)
      else ok (false, pk, sk)

/-- [mldsa::sign::keygen]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.keygen
  (set : params.Set) (seed : Array Std.U8 32#usize) (pk : Slice Std.U8)
  (sk : Slice Std.U8) :
  Result (Bool × (Slice Std.U8) × (Slice Std.U8))
  := do
  sign.make_keys set seed pk sk

/-- [mldsa::sign::{mldsa::sign::SigningKey}::load]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.SigningKey.load
  (set : params.Set) (sk : Slice Std.U8) :
  Result (Option sign.SigningKey)
  := do
  let i := Slice.len sk
  let i1 ← params.Set.sk_len set
  if i != i1
  then ok none
  else
    let p ← params.Set.params set
    let parts ← encode.sk_decode set sk
    let s ← lift (Array.to_slice parts.rho)
    ct.open_slice core.marker.CopyU8 s
    let s1 ← lift (Array.to_slice parts.tr)
    ct.open_slice core.marker.CopyU8 s1
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut parts.s1)
    let s3 ← ring.vector_ntt s2 p.l
    let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut parts.s2)
    let s5 ← ring.vector_ntt s4 p.k
    let (s6, to_slice_mut_back2) ← lift (Array.to_slice_mut parts.t0)
    let s7 ← ring.vector_ntt s6 p.k
    let (a, good) ← sample.try_expand_a set parts.rho
    if good
    then
      let a1 := to_slice_mut_back s3
      let a2 := to_slice_mut_back1 s5
      let a3 := to_slice_mut_back2 s7
      ok (some
        { set, a, parts := { parts with s1 := a1, s2 := a2, t0 := a3 } })
    else ok none

/-- [mldsa::sign::{mldsa::sign::SigningKey}::expand]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.SigningKey.expand
  (set : params.Set) (sk : Slice Std.U8) :
  Result (Option sign.SigningKey)
  := do
  sign.SigningKey.load set sk

/-- [mldsa::sign::{mldsa::sign::SigningKey}::tr]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.SigningKey.tr
  (self : sign.SigningKey) : Result (Array Std.U8 64#usize) := do
  ok self.parts.tr

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempt]: loop body 0:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop_body]
def _root_.mldsa.sign.SigningKey.attempt_loop0.body
  (self : sign.SigningKey) (w : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (w1 : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some r =>
    let a ← Array.index_usize w r
    let a1 ← round.high_bits self.set a
    let a2 ← Array.update w1 r a1
    ok (cont (iter1, a2))

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempt]: loop 0:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop]
def _root_.mldsa.sign.SigningKey.attempt_loop0
  (self : sign.SigningKey) (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 8#usize)
  (w1 : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, w11) => sign.SigningKey.attempt_loop0.body self w iter1 w11)
    (iter, w1)

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempt]: loop body 1:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop_body]
def _root_.mldsa.sign.SigningKey.attempt_loop1.body
  (sp : encode.SecretParts) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (encode.SecretParts × (Array (Array Std.U32 256#usize)
    7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sp, z))
  | some s =>
    let (a, index_mut_back) ← Array.index_mut_usize z s
    let a1 ← Array.index_usize sp.s1 s
    let a2 ← ring.multiply_out c a1
    let a3 ← ring.add_assign a a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempt]: loop 1:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop]
def _root_.mldsa.sign.SigningKey.attempt_loop1
  (iter : core.ops.range.Range Std.Usize) (sp : encode.SecretParts)
  (z : Array (Array Std.U32 256#usize) 7#usize) (c : Array Std.U32 256#usize) :
  Result (encode.SecretParts × (Array (Array Std.U32 256#usize) 7#usize))
  := do
  loop
    (fun (iter1, z1) => sign.SigningKey.attempt_loop1.body sp c iter1 z1)
    (iter, z)

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempt]: loop body 2:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop_body]
def _root_.mldsa.sign.SigningKey.attempt_loop2.body
  (self : sign.SigningKey) (sp : encode.SecretParts)
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 8#usize) (low : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize) × Std.U32) (encode.SecretParts × (Array (Array Std.U32
    256#usize) 8#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sp, w, low))
  | some r =>
    let (a, index_mut_back) ← Array.index_mut_usize w r
    let a1 ← Array.index_usize sp.s2 r
    let a2 ← ring.multiply_out c a1
    let a3 ← ring.sub_assign a a2
    let w1 := index_mut_back a3
    let a4 ← Array.index_usize w1 r
    let a5 ← round.low_bits self.set a4
    let i ← ring.signed_norm a5
    let low1 ← ring.larger low i
    ok (cont (iter1, w1, low1))

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempt]: loop 2:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop]
def _root_.mldsa.sign.SigningKey.attempt_loop2
  (self : sign.SigningKey) (iter : core.ops.range.Range Std.Usize)
  (sp : encode.SecretParts) (w : Array (Array Std.U32 256#usize) 8#usize)
  (c : Array Std.U32 256#usize) (low : Std.U32) :
  Result (encode.SecretParts × (Array (Array Std.U32 256#usize) 8#usize) ×
    Std.U32)
  := do
  loop
    (fun (iter1, w1, low1) => sign.SigningKey.attempt_loop2.body self sp c
      iter1 w1 low1)
    (iter, w, low)

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempt]: loop body 3:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop_body]
def _root_.mldsa.sign.SigningKey.attempt_loop3.body
  (self : sign.SigningKey) (sp : encode.SecretParts)
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 8#usize)
  (h : Array (Array Bool 256#usize) 8#usize) (carry : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize) × (Array (Array Bool 256#usize) 8#usize) × Std.U32)
    ((Array (Array Bool 256#usize) 8#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, carry))
  | some r =>
    let a ← Array.index_usize sp.t0 r
    let ct0 ← ring.multiply_out c a
    let i ← ring.norm ct0
    let carry1 ← ring.larger carry i
    let a1 ← Array.index_usize w r
    let before ← round.high_bits self.set a1
    let (a2, index_mut_back) ← Array.index_mut_usize w r
    let a3 ← ring.add_assign a2 ct0
    let w1 := index_mut_back a3
    let a4 ← Array.index_usize w1 r
    let a5 ← round.high_bits self.set a4
    let a6 ← round.differences a5 before
    let a7 ← Array.update h r a6
    ok (cont (iter1, w1, a7, carry1))

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempt]: loop 3:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop]
def _root_.mldsa.sign.SigningKey.attempt_loop3
  (self : sign.SigningKey) (iter : core.ops.range.Range Std.Usize)
  (sp : encode.SecretParts) (w : Array (Array Std.U32 256#usize) 8#usize)
  (c : Array Std.U32 256#usize) (h : Array (Array Bool 256#usize) 8#usize)
  (carry : Std.U32) :
  Result ((Array (Array Bool 256#usize) 8#usize) × Std.U32)
  := do
  loop
    (fun (iter1, w1, h1, carry1) => sign.SigningKey.attempt_loop3.body self sp
      c iter1 w1 h1 carry1)
    (iter, w, h, carry)

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempt]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.SigningKey.attempt
  (self : sign.SigningKey) (mu : Array Std.U8 64#usize)
  (rho : Array Std.U8 64#usize) (kappa : Std.U32) (sig : Slice Std.U8) :
  Result ((Bool × Bool) × (Slice Std.U8))
  := do
  let p ← params.Set.params self.set
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 7#usize a
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut z)
  let s1 ← sample.expand_mask self.set rho kappa s
  let a1 := Array.repeat 256#usize 0#u32
  let w := Array.repeat 8#usize a1
  let z1 := to_slice_mut_back s1
  let s2 ← lift (Array.to_slice z1)
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut w)
  let s4 ← ring.Matrix.times self.a s2 s3
  let a2 := Array.repeat 256#usize 0#u32
  let w1 := Array.repeat 8#usize a2
  let w2 := to_slice_mut_back1 s4
  let w11 ←
    sign.SigningKey.attempt_loop0 self { start := 0#usize, «end» := p.k } w2 w1
  let s5 ← lift (Array.to_slice w11)
  let a3 ← hash.commitment_hash self.set mu s5
  let c_tilde ←
    ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a3
  let s6 ← lift (Array.to_slice c_tilde)
  let (c, whole) ← sample.try_challenge self.set s6
  if whole
  then
    let c1 ← ring.ntt c
    let (sp, z2) ←
      sign.SigningKey.attempt_loop1 { start := 0#usize, «end» := p.l }
        self.parts z1 c1
    let (sp1, w3, low) ←
      sign.SigningKey.attempt_loop2 self { start := 0#usize, «end» := p.k } sp
        w2 c1 0#u32
    let s7 ← lift (Array.to_slice z2)
    let i ← ring.vector_norm s7 p.l
    let i1 ← p.gamma1 - p.beta
    let i2 ← sign.reaches i i1
    let i3 ← p.gamma2 - p.beta
    let i4 ← sign.reaches low i3
    let long ← lift (i2 ||| i4)
    let i5 ← ct.open core.marker.CopyU32 long
    if i5 != 0#u32
    then ok ((false, true), sig)
    else
      let a4 := Array.repeat 256#usize false
      let h := Array.repeat 8#usize a4
      let (h1, carry) ←
        sign.SigningKey.attempt_loop3 self { start := 0#usize, «end» := p.k }
          sp1 w3 c1 h 0#u32
      let i6 ← sign.reaches carry p.gamma2
      let s8 ← lift (Array.to_slice h1)
      let i7 ← encode.hint_weight s8 p.k
      let i8 ← lift (UScalar.cast .U32 p.omega)
      let i9 ← i8 + 1#u32
      let i10 ← sign.reaches i7 i9
      let heavy ← lift (i6 ||| i10)
      let i11 ← ct.open core.marker.CopyU32 heavy
      if i11 != 0#u32
      then ok ((false, true), sig)
      else
        let s9 ← lift (Array.to_slice z2)
        ct.open_slice (Array.Insts.CoreMarkerCopy 256#usize
          core.marker.CopyU32) s9
        let s10 ← lift (Array.to_slice h1)
        ct.open_slice (Array.Insts.CoreMarkerCopy 256#usize
          core.core.marker.CopyBool) s10
        let s11 ← lift (Array.to_slice c_tilde)
        let s12 ← lift (Array.to_slice z2)
        let s13 ← lift (Array.to_slice h1)
        let (b, sig1) ← encode.sig_encode self.set s11 s12 s13 sig
        ok ((b, true), sig1)
  else ok ((false, false), sig)

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempts]: loop body 0:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop_body]
def _root_.mldsa.sign.SigningKey.attempts_loop.body
  (s : params.Set) (m : ring.Matrix) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array (Array Std.U32 256#usize) 7#usize)
  (a4 : Array (Array Std.U32 256#usize) 8#usize)
  (a5 : Array (Array Std.U32 256#usize) 8#usize) (mu : Array Std.U8 64#usize)
  (rho : Array Std.U8 64#usize) (l : Std.U32) (sig : Slice Std.U8)
  (done1 : Bool) (go_on : Bool) (n : Std.U32) :
  Result (ControlFlow ((Slice Std.U8) × Bool × Bool × Std.U32) (Bool × (Slice
    Std.U8)))
  := do
  if done1
  then ok (done (true, sig))
  else
    if go_on
    then
      if n < sign.MAX_ATTEMPTS
      then
        let i ← n * l
        let ((signed, whole), sig1) ←
          sign.SigningKey.attempt
            {
              set := s,
              a := m,
              parts :=
                { rho := a, key := a1, tr := a2, s1 := a3, s2 := a4, t0 := a5 }
            } mu rho i sig
        let n1 ← n + 1#u32
        ok (cont (sig1, signed, whole, n1))
      else ok (done (false, sig))
    else ok (done (false, sig))

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempts]: loop 0:
    Source: 'common/mldsa/src/sign.rs' -/
@[rust_loop]
def _root_.mldsa.sign.SigningKey.attempts_loop
  (s : params.Set) (m : ring.Matrix) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array (Array Std.U32 256#usize) 7#usize)
  (a4 : Array (Array Std.U32 256#usize) 8#usize)
  (a5 : Array (Array Std.U32 256#usize) 8#usize) (mu : Array Std.U8 64#usize)
  (sig : Slice Std.U8) (rho : Array Std.U8 64#usize) (l : Std.U32)
  (done1 : Bool) (go_on : Bool) (n : Std.U32) :
  Result (Bool × (Slice Std.U8))
  := do
  loop
    (fun (sig1, done2, go_on1, n1) => sign.SigningKey.attempts_loop.body s m a
      a1 a2 a3 a4 a5 mu rho l sig1 done2 go_on1 n1)
    (sig, done1, go_on, n)

/-- [mldsa::sign::{mldsa::sign::SigningKey}::attempts]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.SigningKey.attempts
  (self : sign.SigningKey) (mu : Array Std.U8 64#usize)
  (rnd : Array Std.U8 32#usize) (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  let i := Slice.len sig
  let i1 ← params.Set.sig_len self.set
  if i != i1
  then ok (false, sig)
  else
    let x ← keccak.Xof.shake256
    let s ← lift (Array.to_slice self.parts.key)
    let x1 ← keccak.Xof.with x s
    let s1 ← lift (Array.to_slice rnd)
    let x2 ← keccak.Xof.with x1 s1
    let s2 ← lift (Array.to_slice mu)
    let x3 ← keccak.Xof.with x2 s2
    let rho ← keccak.Xof.digest64 x3
    let p ← params.Set.params self.set
    let l ← lift (UScalar.cast .U32 p.l)
    sign.SigningKey.attempts_loop self.set self.a self.parts.rho self.parts.key
      self.parts.tr self.parts.s1 self.parts.s2 self.parts.t0 mu sig rho l
      false true 0#u32

/-- [mldsa::sign::{mldsa::sign::SigningKey}::sign_mu]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.SigningKey.sign_mu
  (self : sign.SigningKey) (mu : Array Std.U8 64#usize)
  (rnd : Array Std.U8 32#usize) (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  sign.SigningKey.attempts self mu rnd sig

/-- [mldsa::sign::{mldsa::sign::SigningKey}::sign]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.SigningKey.sign
  (self : sign.SigningKey) (ctx : Slice Std.U8) (message : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  let o ← hash.mu self.parts.tr ctx message
  match o with
  | none => ok (false, sig)
  | some mu => sign.SigningKey.sign_mu self mu rnd sig

/-- [mldsa::sign::{mldsa::sign::SigningKey}::sign_hashed]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.SigningKey.sign_hashed
  (self : sign.SigningKey) (ctx : Slice Std.U8) (oid : Array Std.U8 11#usize)
  (digest : Slice Std.U8) (rnd : Array Std.U8 32#usize) (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  let o ← hash.mu_hashed self.parts.tr ctx oid digest
  match o with
  | none => ok (false, sig)
  | some mu => sign.SigningKey.sign_mu self mu rnd sig

/-- [mldsa::sign::sign_once]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.sign_once
  (set : params.Set) (sk : Slice Std.U8) (ctx : Slice Std.U8)
  (message : Slice Std.U8) (rnd : Array Std.U8 32#usize) (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok (false, sig)
  else
    let o ← sign.SigningKey.expand set sk
    match o with
    | none => ok (false, sig)
    | some key => sign.SigningKey.sign key ctx message rnd sig

/-- [mldsa::sign::sign]:
    Source: 'common/mldsa/src/sign.rs' -/
def _root_.mldsa.sign.sign
  (set : params.Set) (sk : Slice Std.U8) (ctx : Slice Std.U8)
  (message : Slice Std.U8) (rnd : Array Std.U8 32#usize) (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  sign.sign_once set sk ctx message rnd sig

end mldsa
