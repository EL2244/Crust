-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedSign.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve_sign

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.varve_sign.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.varve_sign.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.varve_sign.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [varve::ext::pair]:
    Source: 'varve/src/ext.rs' -/
def _root_.varve_sign.ext.pair
  (set : mldsa.params.Set) (seed : Array Std.U8 32#usize) :
  Result (Option (ext.SigningKey × (alloc.vec.Vec Std.U8)))
  := do
  let i ← mldsa.params.Set.pk_len set
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 ← mldsa.params.Set.sk_len set
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let sk ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
  let (v1, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) sk
  let (s1, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v1)
  let (b, s2, s3) ← mldsa.sign.keygen set seed s s1
  if b
  then
    let pk1 := deref_mut_back s2
    let s4 := alloc.vec.Vec.deref pk1
    let b1 ← mldsa.listed.filled set s4
    if b1
    then
      let v2 := deref_mut_back2 s3
      let sk1 := deref_mut_back1 v2
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) sk1
      let s5 := alloc.vec.Vec.deref v3
      let o ← mldsa.sign.SigningKey.expand set s5
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (some ((val, set), pk1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (ext.SigningKey × (alloc.vec.Vec Std.U8)) residual
    else ok none
  else ok none

/-- [varve::ext::lasting_pair]:
    Source: 'varve/src/ext.rs' -/
def _root_.varve_sign.ext.lasting_pair
  (seed : Array Std.U8 32#usize) :
  Result (Option (ext.SigningKey × (alloc.vec.Vec Std.U8)))
  := do
  ext.pair mldsa.params.Set.MlDsa65 seed

/-- [varve::ext::phase_pair]:
    Source: 'varve/src/ext.rs' -/
def _root_.varve_sign.ext.phase_pair
  (seed : Array Std.U8 32#usize) :
  Result (Option (ext.SigningKey × (alloc.vec.Vec Std.U8)))
  := do
  ext.pair mldsa.params.Set.MlDsa87 seed

/-- [varve::ext::lasting_key]:
    Source: 'varve/src/ext.rs' -/
def _root_.varve_sign.ext.lasting_key
  (pk : Slice Std.U8) : Result (Option mldsa.verify.PublicKey) := do
  let b ← mldsa.listed.filled mldsa.params.Set.MlDsa65 pk
  if b
  then mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 pk
  else ok none

/-- [varve::ext::phase_key]:
    Source: 'varve/src/ext.rs' -/
def _root_.varve_sign.ext.phase_key
  (pk : Slice Std.U8) : Result (Option mldsa.verify.PublicKey) := do
  mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa87 pk

/-- [varve::ext::sign]:
    Source: 'varve/src/ext.rs' -/
def _root_.varve_sign.ext.sign
  (key : ext.SigningKey) (context : Slice Std.U8) (message : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let (sk, s) := key
  let i ← mldsa.params.Set.sig_len s
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
  let (b, s2) ← mldsa.sign.SigningKey.sign sk context message rnd s1
  if b
  then let sig1 := deref_mut_back s2
       ok (some sig1)
  else ok none

/-- [varve::ext::verify]:
    Source: 'varve/src/ext.rs' -/
def _root_.varve_sign.ext.verify
  (key : mldsa.verify.PublicKey) (context : Slice Std.U8)
  (message : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  mldsa.verify.PublicKey.verify key context message sig

end varve_sign
