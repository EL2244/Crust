import Mathlib

namespace Aggregate.Circuit.ListBound
open Finset Polynomial

theorem card_agree_le {F ι : Type*} [Field F] (ω : ι → F) (hω : Function.Injective ω) (D : ℕ)
    (p p' : F[X]) (hp : p.natDegree ≤ D) (hp' : p'.natDegree ≤ D) (hne : p ≠ p')
    (T : Finset ι) (hT : ∀ x ∈ T, p.eval (ω x) = p'.eval (ω x)) : T.card ≤ D := by
  classical
  by_contra h
  apply hne
  refine eq_of_natDegree_lt_card_of_eval_eq' p p' (T.image ω) ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact hT x hx
  · rw [card_image_of_injective _ hω]; omega

end Aggregate.Circuit.ListBound
