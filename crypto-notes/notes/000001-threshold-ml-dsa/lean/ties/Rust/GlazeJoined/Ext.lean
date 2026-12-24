-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

/-- The calls that leave the translated code. -/
class Ext extends toGlaze : glaze.Ext, toMoulinUnaided : moulin_unaided.Ext where
  /-- glaze_joined::grid::check -/
  grid_check : glaze.params.Derived → glaze.key.Rest → Result (core.result.Result (Array Std.I64 256#usize) glaze.key.KeyCheck)
  /-- glaze_joined::grid::test -/
  grid_test : glaze.params.Row → glaze.params.Derived → glaze.key.Rest → Result (core.result.Result glaze.key.Tested glaze.key.KeyCheck)
  /-- glaze_joined::late::veil -/
  late_veil : keys.Key → Array Std.U8 64#usize → Std.Usize → Std.Usize → Std.Usize → Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  /-- glaze_joined::late::nonce -/
  late_nonce : glaze.draw.Draw → keys.Group → keys.Key → Slice Std.I128 → Slice (Array Std.I64 256#usize) → Result (glaze.nonce.Nonce × glaze.draw.Draw)
  /-- glaze_joined::late::{glaze_joined::late::Radii}::push -/
  late_Radii_push : late.Radii → keys.Group → Slice Std.U8 → glaze.draw.Draw → glaze_proof.field.Fp → Result (late.Radii × glaze.draw.Draw)
  /-- glaze_joined::late::{glaze_joined::late::Radii}::root -/
  late_Radii_root : late.Radii → keys.Group → Slice Std.U8 → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  /-- glaze_joined::late::{glaze_joined::late::Radii}::open -/
  late_Radii_open : late.Radii → keys.Group → Slice Std.U8 → Std.Usize → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  /-- glaze_joined::late::bound -/
  late_bound : keys.Group → Slice Std.U8 → Std.Usize → glaze_proof.field.Fp → Slice Std.U8 → Slice Std.U8 → Result Bool
  /-- glaze_joined::relation::tossed::root -/
  relation_tossed_root : relation.Block → Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
  /-- glaze_joined::relation::tossed::digest -/
  relation_tossed_digest : relation.Block → Array Std.U8 64#usize → Slice (alloc.vec.Vec glaze_proof.field.Fp) → Result (Array Std.U8 64#usize)
  /-- glaze_joined::relation::radius_mask -/
  relation_radius_mask : Slice Std.U8 → Array Std.U8 32#usize → Result glaze_proof.field.Fp
  /-- glaze_joined::relation::sent_radius -/
  relation_sent_radius : form.Layout → Slice Std.U8 → Result glaze_proof.field.Fp
  /-- glaze_joined::sign::tossed::answer -/
  sign_tossed_answer : sign.Pool → keys.Group → keys.Key → Slice Std.U8 → Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Pool)
  /-- glaze_joined::slots::{glaze_joined::slots::Shape}::bytes -/
  slots_Shape_bytes : slots.Shape → Result (Array Std.U8 7#usize)
  /-- glaze_joined::slots::choose -/
  slots_choose : Std.Usize → Std.Usize → Std.Usize → Std.Usize → Bool → Result (Option slots.Shape)
  /-- glaze_joined::slots::{glaze_joined::slots::Slots}::new -/
  slots_Slots_new : Std.Usize → Std.Usize → Std.Usize → slots.Shape → Result (Option slots.Slots)
  /-- glaze_joined::slots::{glaze_joined::slots::Slots}::layout -/
  slots_Slots_impl_layout : slots.Slots → Result moulin_mpc.layout.Layout
  /-- glaze_joined::squares::{glaze_joined::squares::Squares}::new -/
  squares_Squares_new : slots.Slots → Std.U64 → Result squares.Squares
  /-- glaze_joined::squares::{glaze_joined::squares::Squares}::stage -/
  squares_Squares_impl_stage : squares.Squares → moulin_mpc.program.Program → Result ((core.result.Result Bool moulin_mpc.error.Abort) × squares.Squares × moulin_mpc.program.Program)
  /-- glaze_joined::squares::{glaze_joined::squares::Squares}::keep -/
  squares_Squares_keep : squares.Squares → moulin_mpc.program.Program → Result listing.Shares
  /-- glaze_joined::squares::{glaze_joined::squares::Squares}::links -/
  squares_Squares_links : squares.Squares → moulin_mpc.program.Program → Array (Array glaze_proof.field.Fp 4#usize) 4#usize → Result moulin_mpc.program.Program
  /-- glaze_joined::tossed::early_commit -/
  tossed_early_commit : Array Std.U8 64#usize → Std.Usize → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- glaze_joined::tossed::early -/
  tossed_early : Array Std.U8 64#usize → Slice Std.U8 → Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- glaze_joined::tossed::coefficients -/
  tossed_coefficients : Array Std.U8 64#usize → Slice Std.U8 → Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  /-- glaze_joined::tossed::call_secret -/
  tossed_call_secret : Slice Std.U8 → Array Std.U8 32#usize → Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  /-- glaze_joined::tossed::half -/
  tossed_half : Slice Std.U8 → Array Std.U8 64#usize → Array Std.U8 64#usize → Result (Array Std.U8 64#usize)
  /-- glaze_joined::tossed::node -/
  tossed_node : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)

variable [X : Ext]

def _root_.glaze_joined.grid.check := @X.grid_check

def _root_.glaze_joined.grid.test := @X.grid_test

def _root_.glaze_joined.late.veil := @X.late_veil

def _root_.glaze_joined.late.nonce := @X.late_nonce

def _root_.glaze_joined.late.Radii.push := @X.late_Radii_push

def _root_.glaze_joined.late.Radii.root := @X.late_Radii_root

def _root_.glaze_joined.late.Radii.open := @X.late_Radii_open

def _root_.glaze_joined.late.bound := @X.late_bound

def _root_.glaze_joined.relation.tossed.root := @X.relation_tossed_root

def _root_.glaze_joined.relation.tossed.digest := @X.relation_tossed_digest

def _root_.glaze_joined.relation.radius_mask := @X.relation_radius_mask

def _root_.glaze_joined.relation.sent_radius := @X.relation_sent_radius

def _root_.glaze_joined.sign.tossed.answer := @X.sign_tossed_answer

def _root_.glaze_joined.slots.Shape.bytes := @X.slots_Shape_bytes

def _root_.glaze_joined.slots.choose := @X.slots_choose

def _root_.glaze_joined.slots.Slots.new := @X.slots_Slots_new

def _root_.glaze_joined.slots.Slots.impl.layout := @X.slots_Slots_impl_layout

def _root_.glaze_joined.squares.Squares.new := @X.squares_Squares_new

def _root_.glaze_joined.squares.Squares.impl.stage := @X.squares_Squares_impl_stage

def _root_.glaze_joined.squares.Squares.keep := @X.squares_Squares_keep

def _root_.glaze_joined.squares.Squares.links := @X.squares_Squares_links

def _root_.glaze_joined.tossed.early_commit := @X.tossed_early_commit

def _root_.glaze_joined.tossed.early := @X.tossed_early

def _root_.glaze_joined.tossed.coefficients := @X.tossed_coefficients

def _root_.glaze_joined.tossed.call_secret := @X.tossed_call_secret

def _root_.glaze_joined.tossed.half := @X.tossed_half

def _root_.glaze_joined.tossed.node := @X.tossed_node

end glaze_joined
