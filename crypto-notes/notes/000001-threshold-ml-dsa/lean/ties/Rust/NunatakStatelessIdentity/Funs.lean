-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessIdentity.Types
import Rust.NunatakStatelessIdentity.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless_identity

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.nunatak_stateless_identity.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.nunatak_stateless_identity.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- [nunatak_stateless::code::same]: loop body 0:
    Source: 'nunatak-stateless/src/code.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless_identity.code.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (diff : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done diff)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let diff1 ← lift (diff ||| i3)
    ok (cont (iter1, diff1))

/-- [nunatak_stateless::code::same]: loop 0:
    Source: 'nunatak-stateless/src/code.rs' -/
@[rust_loop]
def _root_.nunatak_stateless_identity.code.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (diff : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, diff1) => code.same_loop.body a b iter1 diff1)
    (iter, diff)

/-- [nunatak_stateless::code::same]:
    Source: 'nunatak-stateless/src/code.rs' -/
def _root_.nunatak_stateless_identity.code.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let diff ← code.same_loop { start := 0#usize, «end» := i2 } a b 0#u8
    ct.open core.core.marker.CopyBool (diff = 0#u8)

/-- [nunatak_stateless::ext::ID_PK_LEN]
    Source: 'nunatak-stateless/src/ext.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_identity.ext.ID_PK_LEN : Std.Usize := 1952#usize

/-- [nunatak_stateless::ext::ID_SECRET_LEN]
    Source: 'nunatak-stateless/src/ext.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_identity.ext.ID_SECRET_LEN : Std.Usize := 32#usize

/-- [nunatak_stateless::ext::ID_SIG_LEN]
    Source: 'nunatak-stateless/src/ext.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_identity.ext.ID_SIG_LEN : Std.Usize := 3309#usize

/-- [nunatak_stateless::ext::ID_SK_LEN]
    Source: 'nunatak-stateless/src/ext.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_identity.ext.ID_SK_LEN : Std.Usize := 4032#usize

/-- [nunatak_stateless::ext::CONTEXT]
    Source: 'nunatak-stateless/src/ext.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless_identity.ext.CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 24#usize [
      110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 45#u8, 115#u8,
      116#u8, 97#u8, 116#u8, 101#u8, 108#u8, 101#u8, 115#u8, 115#u8, 47#u8,
      107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8
      ])

/-- [nunatak_stateless::ext::expand]:
    Source: 'nunatak-stateless/src/ext.rs' -/
def _root_.nunatak_stateless_identity.ext.expand
  (secret : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len secret
  if i != ext.ID_SECRET_LEN
  then ok none
  else
    let seed := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s secret
    let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 ext.ID_PK_LEN
    let sk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 ext.ID_SK_LEN
    let seed1 := to_slice_mut_back s1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sk)
    let (made, s4, s5) ← mldsa.sign.keygen mldsa.params.Set.MlDsa65 seed1 s2 s3
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) seed1
    if made
    then
      let pk1 := deref_mut_back s4
      let s6 := alloc.vec.Vec.deref pk1
      ct.open_slice core.marker.CopyU8 s6
      let sk1 := deref_mut_back1 s5
      ok (some (pk1, sk1))
    else
      let sk1 := deref_mut_back1 s5
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) sk1
      ok none

/-- [nunatak_stateless::ext::public_of]:
    Source: 'nunatak-stateless/src/ext.rs' -/
def _root_.nunatak_stateless_identity.ext.public_of
  (secret : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U8)) := do
  let o ← ext.expand secret
  match o with
  | none => ok none
  | some p =>
    let (pk, sk) := p
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) sk
    ok (some pk)

/-- [nunatak_stateless::ext::identity_hash]:
    Source: 'nunatak-stateless/src/ext.rs' -/
def _root_.nunatak_stateless_identity.ext.identity_hash
  (pk : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  mldsa.hash.tr pk

/-- [nunatak_stateless::ext::secret_hash]:
    Source: 'nunatak-stateless/src/ext.rs' -/
def _root_.nunatak_stateless_identity.ext.secret_hash
  (secret : Slice Std.U8) : Result (Option (Array Std.U8 64#usize)) := do
  let o ← ext.public_of secret
  match o with
  | none => ok none
  | some pk =>
    let s := alloc.vec.Vec.deref pk
    let a ← ext.identity_hash s
    ok (some a)

/-- [nunatak_stateless::ext::verify]:
    Source: 'nunatak-stateless/src/ext.rs' -/
def _root_.nunatak_stateless_identity.ext.verify
  (pk : Slice Std.U8) (digest : Array Std.U8 64#usize) (sig : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len sig
  if i = ext.ID_SIG_LEN
  then
    let s ← lift (Array.to_slice digest)
    mldsa.verify.verify mldsa.params.Set.MlDsa65 pk ext.CONTEXT s sig
  else ok false

/-- [nunatak_stateless::ext::sign_once]:
    Source: 'nunatak-stateless/src/ext.rs' -/
def _root_.nunatak_stateless_identity.ext.sign_once
  (secret : Slice Std.U8) (digest : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let o ← ext.expand secret
  match o with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some p =>
    let (_, sk) := p
    let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 ext.ID_SIG_LEN
    let s := alloc.vec.Vec.deref sk
    let a := Array.repeat 32#usize 0#u8
    let s1 ← lift (Array.to_slice digest)
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
    let (made, s3) ←
      mldsa.sign.sign mldsa.params.Set.MlDsa65 s ext.CONTEXT s1 a s2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) sk
    if made
    then ok (deref_mut_back s3)
    else
      let sig1 := deref_mut_back s3
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) sig1
      ok (alloc.vec.Vec.new Std.U8)

/-- [nunatak_stateless::ext::sign]:
    Source: 'nunatak-stateless/src/ext.rs' -/
def _root_.nunatak_stateless_identity.ext.sign
  (secret : Slice Std.U8) (key : Slice Std.U8) (digest : Array Std.U8 64#usize)
  :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let first ← ext.sign_once secret digest
  let s ← core.hint.black_box secret
  let second ← ext.sign_once s digest
  let s1 := alloc.vec.Vec.deref first
  let s2 := alloc.vec.Vec.deref second
  let agree ← code.same s1 s2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) second
  if agree
  then
    let s3 := alloc.vec.Vec.deref first
    let b ← ext.verify key digest s3
    let b1 ← ct.open core.core.marker.CopyBool b
    if b1
    then ok (some first)
    else
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) first
      ok none
  else
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) first
    ok none

end nunatak_stateless_identity
