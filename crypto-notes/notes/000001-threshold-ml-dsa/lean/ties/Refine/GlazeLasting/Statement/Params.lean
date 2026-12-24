import Refine.GlazeLasting.Statement.Plan
/-! # The form of a store and the bits of a product (sections 1 and 2 of specs/glaze-lasting.md) -/
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting
open params.Form (LATE)

/-- **The late form has rank 32, digits of 11 bits and the bytes 1, 32, 11, and no other bytes give a form.** A share of a product has the bits of the text. -/
def Params.Claim : Prop :=
  params.Form.impl.rank LATE ⦃ r => r.val = 32 ⦄ ∧ params.Form.impl.digit LATE ⦃ r => r.val = 11 ⦄ ∧ LATE.keyed ⦃ r => r.val = 8192 ⦄ ∧
  LATE.dealt ⦃ r => r.val = 143360 ⦄ ∧ LATE.rows ⦃ r => r.val = 683 ⦄ ∧ LATE.bytes ⦃ r => bytes r.val = [1, 32, 11] ⦄ ∧
  (∀ b : Slice U8, params.Form.read b ⦃ r => r = if bytes b.val = [1, 32, 11] then some LATE else none ⦄) ∧
  ∀ s : Usize, 2 ≤ s.val → s.val ≤ 32 → params.product_bits s ⦃ r => r.val = productBits s.val ⦄

end Refine.GlazeLasting
