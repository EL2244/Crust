import Refine.Ogive.Proof.Blocks.Open
/-! # The claims on pools and blocks -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}

theorem blocks_claims (hX : Computes φ) : BlockClaims φ IsKeeper where
  new _ _ := keeper_new_spec
  shows _ _ h := ⟨(spec_ok _).2 h.s, (spec_ok _).2 (by simpa using h.free.length_eq), keeper_lists_spec h⟩
  keep _ _ _ _ _ h hp fit := keep_spec h hp fit
  forget _ _ id h := forget_spec h id
  close _ _ id h := close_spec h id
  dropBlocks _ _ := drop_blocks_spec
  commit _ _ b h := commit_spec hX h b
  «open» _ _ b h := keeper_open_spec hX h b
  take _ _ b h := take_spec hX h b
end Refine.Ogive
