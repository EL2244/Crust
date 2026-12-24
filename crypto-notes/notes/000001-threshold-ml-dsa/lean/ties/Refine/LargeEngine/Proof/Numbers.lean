import Refine.LargeEngine.Proof.Numbers.Among
/-! # Numbers and terms -/
namespace Refine.LargeEngine.Proof
open Aeneas.Std.WP large_engine Refine.LargeEngine.Proof.Numbers

theorem numbers_holds : Numbers := fun W =>
  ⟨fun ρ => ⟨bits_spec ρ, planes_spec ρ, lanes_spec ρ, degree_spec ρ, wider_eq ρ⟩, by simp [base.RINGS], bytes_spec W, mask_spec,
    odd_inverse_spec, fun _ _ => rfl⟩
theorem onTerms_holds : OnTerms := fun W =>
  ⟨fun n f s => ⟨spec_mono (new_spec n f s) fun _ ⟨a, b, c, d⟩ => ⟨by rw [a], by rw [b], by rw [c], d⟩, most_spec W n f⟩, fun t =>
    ⟨whole_spec t, fun h => valid_spec W t (.inl h), encode_spec t,
      fun h => ⟨degree_spec' t h.corrupt (by have := sizes h; omega) (by have := sizes h; omega), values_spec t h⟩,
      fun a b => ⟨number_spec t a, ends_spec t a b⟩, eq_spec t, among_spec W t⟩⟩

end Refine.LargeEngine.Proof
