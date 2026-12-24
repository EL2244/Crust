-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingRelation.Types
import Rust.GlazeLastingRelation.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_joined::argument::root]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_lasting.glaze_joined.argument.root
  (su : glaze_joined.argument.Setup) (context : Slice Std.U8)
  (values : Slice glaze_proof.field.Fp) (coins : mldsa.keccak.Stream) :
  Result (((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)) ×
    mldsa.keccak.Stream)
  := do
  let (z, coins1) ← glaze_joined.argument.polynomials su values coins
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) z
  let s := alloc.vec.Vec.deref v
  let (z1, coins2) ← glaze_joined.argument.leaf_polys su s coins1
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) z1
  let s1 := alloc.vec.Vec.deref v1
  let p ← glaze_joined.argument.planted su context s1
  ok (p, coins2)

/-- [glaze_joined::argument::digest_under]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_lasting.glaze_joined.argument.digest_under
  (su : glaze_joined.argument.Setup) (context : Slice Std.U8)
  (values : Slice glaze_proof.field.Fp) (coins : mldsa.keccak.Stream)
  (root : Array Std.U8 64#usize)
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result ((Array Std.U8 64#usize) × mldsa.keccak.Stream)
  := do
  let (z, coins1) ← glaze_joined.argument.polynomials su values coins
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) z
  let s := alloc.vec.Vec.deref v
  let (rows, coins2) ← glaze_joined.argument.leaf_polys su s coins1
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) rows
  let s1 := alloc.vec.Vec.deref v1
  let z1 ← glaze_joined.argument.tested su s1 gamma
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z1
  let s2 := alloc.vec.Vec.deref v2
  let a ← glaze_joined.argument.digest su.p context root s2
  ok (a, coins2)

/-- [glaze_joined::argument::reopen_under]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_lasting.glaze_joined.argument.reopen_under
  (su : glaze_joined.argument.Setup) (context : Slice Std.U8)
  (values : Slice glaze_proof.field.Fp) (coins : mldsa.keccak.Stream)
  (cap : Slice Std.U8) (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result ((Option glaze_joined.argument.Committed) × mldsa.keccak.Stream)
  := do
  let (o, coins1) ← glaze_joined.argument.untested su context values coins cap
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← glaze_proof.pcs.Batch.set_test val.batch su.shape gamma
    ok (some { val with batch := b }, coins1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        glaze_joined.argument.Committed residual
    ok (o1, coins1)

end glaze_lasting
