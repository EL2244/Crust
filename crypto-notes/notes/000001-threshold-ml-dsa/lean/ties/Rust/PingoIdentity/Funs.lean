-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoIdentity.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo_identity

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.pingo_identity.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.pingo_identity.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.pingo_identity.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [pingo::ext::IDENTITY]
    Source: 'glaze/shared/src/ext.rs' -/
@[global_simps, irreducible] def _root_.pingo_identity.ext.IDENTITY : Std.Usize := 2592#usize

/-- [pingo::ext::SIGNATURE]
    Source: 'glaze/shared/src/ext.rs' -/
@[global_simps, irreducible] def _root_.pingo_identity.ext.SIGNATURE : Std.Usize := 4627#usize

/-- [pingo::ext::identity]:
    Source: 'glaze/shared/src/ext.rs' -/
def _root_.pingo_identity.ext.identity
  (seed : Array Std.U8 32#usize) : Result (alloc.vec.Vec Std.U8) := do
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 ext.IDENTITY
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 4896#usize
  let sk ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
  let (v1, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) sk
  let (s1, _) ← lift (alloc.vec.Vec.deref_mut v1)
  let (b, s2, _) ← mldsa.sign.keygen mldsa.params.Set.MlDsa87 seed s s1
  if b
  then ok (deref_mut_back s2)
  else ok (alloc.vec.Vec.new Std.U8)

/-- [pingo::ext::sign]:
    Source: 'glaze/shared/src/ext.rs' -/
def _root_.pingo_identity.ext.sign
  (seed : Array Std.U8 32#usize) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 ext.IDENTITY
  let pk ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 4896#usize
  let sk ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let (v2, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pk
  let (s, _) ← lift (alloc.vec.Vec.deref_mut v2)
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) sk
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let (made, _, s2) ← mldsa.sign.keygen mldsa.params.Set.MlDsa87 seed s s1
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 ext.SIGNATURE
  if made
  then
    let v4 := deref_mut_back1 s2
    let sk1 := deref_mut_back v4
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) sk1
    let s3 := alloc.vec.Vec.deref v5
    let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sig)
    let (b, s5) ← mldsa.sign.sign mldsa.params.Set.MlDsa87 s3 ctx msg rnd s4
    if b
    then let sig1 := deref_mut_back2 s5
         ok (some sig1)
    else ok none
  else ok none

/-- [pingo::ext::verify]:
    Source: 'glaze/shared/src/ext.rs' -/
def _root_.pingo_identity.ext.verify
  (vk : Slice Std.U8) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let b ← mldsa.listed.filled mldsa.params.Set.MlDsa87 vk
  if b
  then mldsa.verify.verify mldsa.params.Set.MlDsa87 vk ctx msg sig
  else ok false

end pingo_identity
