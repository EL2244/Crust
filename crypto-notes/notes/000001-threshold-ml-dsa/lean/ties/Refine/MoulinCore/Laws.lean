import Rust.MoulinCore.Funs.Field
/-! # Premises of the claims, proved of the translated code -/
namespace Refine.MoulinCore.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP moulin_core

/-- At both instances of Scalar, value returns the word that holds the element, on every element. -/
theorem value_returns : (∀ a : U64, field.Fp.Insts.Moulin_coreFieldScalar.value a ⦃ r => r.val = a.val ⦄) ∧
    ∀ a : U32, field.Fq.Insts.Moulin_coreFieldScalar.value a ⦃ r => r.val = a.val ⦄ :=
  ⟨fun _ => (spec_ok _).2 rfl, fun a => (spec_ok _).2 (by simp)⟩
end Refine.MoulinCore.Laws
