-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

/-- The calls that leave the translated code. -/
class Ext where
  /-- varve::ext::decapsulate -/
  ext_decapsulate : Slice Std.U8 → Slice Std.U8 → Result (Option (zeroize.Zeroizing (Array Std.U8 32#usize)))
  /-- varve::hash::weigh -/
  hash_weigh : Array Std.U8 48#usize → Std.U8 → Std.U8 → Slice (Array Std.U8 48#usize) → Std.Usize → Result (alloc.vec.Vec Std.U16)
  /-- varve::hash::stream -/
  hash_stream : Array Std.U8 48#usize → Std.U8 → Std.U8 → Std.U8 → Array Std.U8 32#usize → Std.Usize → Result (alloc.vec.Vec Std.U16)
  /-- varve::hash::draw_key -/
  hash_draw_key : Array Std.U8 32#usize → Std.U8 → Array Std.U8 48#usize → Std.U8 → Std.U16 → Result (Array Std.U8 32#usize)
  /-- varve::hash::part -/
  hash_part : Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve::ext::encapsulate -/
  ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
  /-- varve::hash::counted -/
  hash_counted : Array Std.U8 48#usize → Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve::ext::kem_key_valid -/
  ext_kem_key_valid : Slice Std.U8 → Result Bool
  /-- varve::hash::run -/
  hash_run : Array Std.U8 48#usize → Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve::hash::draw_wide -/
  hash_draw_wide : Array Std.U8 32#usize → Std.U8 → Array Std.U8 48#usize → Std.U8 → Std.U16 → Result (Array Std.U8 64#usize)
  /-- varve::ext::phase_pair -/
  ext_phase_pair : Array Std.U8 32#usize → Result (Option (ext.SigningKey × (alloc.vec.Vec Std.U8)))
  /-- varve::hash::draw_values -/
  hash_draw_values : Array Std.U8 32#usize → Std.U8 → Array Std.U8 48#usize → Std.U8 → Std.U16 → Std.Usize → Result (alloc.vec.Vec Std.U16)
  /-- varve::ext::kem_key -/
  ext_kem_key : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- varve::ext::kem_expanded -/
  ext_kem_expanded : Array Std.U8 64#usize → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  /-- varve::ext::lasting_pair -/
  ext_lasting_pair : Array Std.U8 32#usize → Result (Option (ext.SigningKey × (alloc.vec.Vec Std.U8)))
  /-- varve::ext::lasting_key -/
  ext_lasting_key : Slice Std.U8 → Result (Option mldsa.verify.PublicKey)
  /-- varve::ext::phase_key -/
  ext_phase_key : Slice Std.U8 → Result (Option mldsa.verify.PublicKey)
  /-- varve::ext::sign -/
  ext_sign : ext.SigningKey → Slice Std.U8 → Slice Std.U8 → Array Std.U8 32#usize → Result (Option (alloc.vec.Vec Std.U8))
  /-- varve::ext::verify -/
  ext_verify : mldsa.verify.PublicKey → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result Bool
  /-- varve::hash::sid -/
  hash_sid : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve::hash::kem_seed -/
  hash_kem_seed : Array Std.U8 64#usize → Result (Array Std.U8 64#usize)
  /-- varve::hash::own -/
  hash_own : Array Std.U8 64#usize → Result (Array Std.U8 32#usize)
  /-- varve::hash::process -/
  hash_process : Std.U8 → Array Std.U8 64#usize → Array Std.U8 32#usize → Array Std.U8 48#usize → Result (Array Std.U8 32#usize)
  /-- varve::hash::post -/
  hash_post : Array Std.U8 48#usize → Std.U8 → Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve::hash::listed -/
  hash_listed : Array Std.U8 48#usize → Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve::hash::key -/
  hash_key : Array Std.U8 48#usize → Std.U32 → Std.U8 → Std.U8 → Array Std.U8 32#usize → Result (Array Std.U8 32#usize)
  /-- varve::hash::pad -/
  hash_pad : Array Std.U8 48#usize → Std.U32 → Std.U8 → Std.U8 → Array Std.U8 32#usize → Std.Usize → Result (alloc.vec.Vec Std.U16)
  /-- varve::hash::seed -/
  hash_seed : Array Std.U8 48#usize → Std.U64 → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- varve::hash::capsules -/
  hash_capsules : Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve::hash::leaf -/
  hash_leaf : Array Std.U8 48#usize → Std.U32 → Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve::hash::node -/
  hash_node : Array Std.U8 48#usize → Array Std.U8 48#usize → Result (Array Std.U8 48#usize)
  /-- varve::hash::root -/
  hash_root : Slice Std.U8 → Array Std.U8 48#usize → Result (Array Std.U8 48#usize)

variable [X : Ext]

def _root_.varve.ext.decapsulate := @X.ext_decapsulate

def _root_.varve.hash.weigh := @X.hash_weigh

def _root_.varve.hash.stream := @X.hash_stream

def _root_.varve.hash.draw_key := @X.hash_draw_key

def _root_.varve.hash.part := @X.hash_part

def _root_.varve.ext.encapsulate := @X.ext_encapsulate

def _root_.varve.hash.counted := @X.hash_counted

def _root_.varve.ext.kem_key_valid := @X.ext_kem_key_valid

def _root_.varve.hash.run := @X.hash_run

def _root_.varve.hash.draw_wide := @X.hash_draw_wide

def _root_.varve.ext.phase_pair := @X.ext_phase_pair

def _root_.varve.hash.draw_values := @X.hash_draw_values

def _root_.varve.ext.kem_key := @X.ext_kem_key

def _root_.varve.ext.kem_expanded := @X.ext_kem_expanded

def _root_.varve.ext.lasting_pair := @X.ext_lasting_pair

def _root_.varve.ext.lasting_key := @X.ext_lasting_key

def _root_.varve.ext.phase_key := @X.ext_phase_key

def _root_.varve.ext.sign := @X.ext_sign

def _root_.varve.ext.verify := @X.ext_verify

def _root_.varve.hash.sid := @X.hash_sid

def _root_.varve.hash.kem_seed := @X.hash_kem_seed

def _root_.varve.hash.own := @X.hash_own

def _root_.varve.hash.process := @X.hash_process

def _root_.varve.hash.post := @X.hash_post

def _root_.varve.hash.listed := @X.hash_listed

def _root_.varve.hash.key := @X.hash_key

def _root_.varve.hash.pad := @X.hash_pad

def _root_.varve.hash.seed := @X.hash_seed

def _root_.varve.hash.capsules := @X.hash_capsules

def _root_.varve.hash.leaf := @X.hash_leaf

def _root_.varve.hash.node := @X.hash_node

def _root_.varve.hash.root := @X.hash_root

end varve
