import Refine.Ogive.Proof.Desk.Calls
import Refine.Ogive.Proof.Desk.Opened
/-! # The claims on a coordinator and on a block in work -/
namespace Refine.Ogive
open Aeneas Aeneas.Std Aeneas.Std.WP Rust ogive

theorem desk_claims [ogive.Ext] {φ : Fns} (hX : Computes φ) : DeskClaims φ IsDesk IsStocking where
  new _ _ S h := Desk.new_spec h S
  shows _ _ h := ⟨(spec_ok _).2 h.g, (spec_ok _).2 (by rw [deref_val]; exact h.places),
    (spec_ok _).2 (by rw [vec_len_val]; exact h.free.length_eq)⟩
  keep _ _ _ _ _ h hx fit := Desk.keep_spec h hx fit
  forget _ _ id h := Desk.forget_spec h id
  left _ _ id h := desk_left_spec h id
  commit _ _ id K h := Desk.commit_spec h id K
  committed _ _ _ _ replies h hu fit := Desk.committed_spec h hu fit replies
  opened _ _ _ _ replies h hu fit room := Desk.opened_spec hX h hu fit room replies
end Refine.Ogive
