import Refine.Frazil.Statement.List
/-! # Signers with no second keys -/
namespace Refine.Frazil
open Aeneas Aeneas.Std Rust frazil
open frazil.list (Signer)

/-- On a row on which any T holders sign, a signer has no second keys. -/
theorem SignerOn.alone {K} {s : Signer} (h : SignerOn Listed K s) : s.second = none := by
  have := h.second
  cases e : s.second with
  | none => rfl
  | some x => rw [e] at this; exact absurd this.1 h.share.group.row.loose
theorem seedKeys_none {s : Signer} (h : s.second = none) : seedKeys s = s.keys := by rw [seedKeys, h]; rfl
theorem working_none {s : Signer} (h : s.second = none) : working s = s.share := by rw [working, h]; rfl

end Refine.Frazil
