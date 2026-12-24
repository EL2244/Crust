-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.RimeSrcParts
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::ext::identity]:
    Source: 'ogive/src/ext.rs' -/
def _root_.ogive.ext.identity
  (seed : Array Std.U8 32#usize) : Result (alloc.vec.Vec Std.U8) := do
  rime.parts.identity seed

/-- [ogive::ext::IDENTITY]
    Source: 'ogive/src/ext.rs' -/
@[global_simps, irreducible] def _root_.ogive.ext.IDENTITY : Std.Usize := 2592#usize

/-- [ogive::ext::sign]:
    Source: 'ogive/src/ext.rs' -/
def _root_.ogive.ext.sign
  (seed : Array Std.U8 32#usize) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  rime.parts.sign seed ctx msg rnd

/-- [ogive::ext::verify]:
    Source: 'ogive/src/ext.rs' -/
def _root_.ogive.ext.verify
  (vk : Slice Std.U8) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  rime.parts.verify vk ctx msg sig

/-- [ogive::ext::SIGNATURE]
    Source: 'ogive/src/ext.rs' -/
@[global_simps, irreducible] def _root_.ogive.ext.SIGNATURE : Std.Usize := 4627#usize

/-- [ogive::ext::KEM]
    Source: 'ogive/src/ext.rs' -/
@[global_simps, irreducible] def _root_.ogive.ext.KEM : Std.Usize := 1568#usize

/-- [ogive::ext::verify_stock]:
    Source: 'ogive/src/ext.rs' -/
def _root_.ogive.ext.verify_stock
  (pk : Slice Std.U8) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  rime.parts.verify_stock mldsa.params.Set.MlDsa65 pk ctx msg sig

/-- [ogive::ext::kem_public]:
    Source: 'ogive/src/ext.rs' -/
def _root_.ogive.ext.kem_public
  (dz : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  rime.parts.kem_public dz

/-- [ogive::ext::kem_valid]:
    Source: 'ogive/src/ext.rs' -/
def _root_.ogive.ext.kem_valid (ek : Slice Std.U8) : Result Bool := do
  rime.parts.kem_valid ek

/-- [ogive::ext::encaps]:
    Source: 'ogive/src/ext.rs' -/
def _root_.ogive.ext.encaps
  (ek : Slice Std.U8) (coins : Array Std.U8 32#usize) :
  Result ((alloc.vec.Vec Std.U8) × (wipe.Wiped (Array Std.U8 32#usize)))
  := do
  let a := Array.repeat 32#usize 0#u8
  let key ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (ct1, a1) ← rime.parts.encaps ek coins key
  ok (ct1, a1)

/-- [ogive::ext::decaps]:
    Source: 'ogive/src/ext.rs' -/
def _root_.ogive.ext.decaps
  (dz : Array Std.U8 64#usize) (ct1 : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let key ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ← rime.parts.decaps dz ct1 key
  ok a1

end ogive
