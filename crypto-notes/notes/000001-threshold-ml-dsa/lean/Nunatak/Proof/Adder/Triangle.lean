import Common.Tools.Mean
/-! # Triangular maps keep the uniform distribution

A map of functions on a finite set of slots that adds to each slot a value read only from slots of earlier time is a
bijection. So a uniform draw stays uniform under it. This is the one-time pad applied slot after slot: each slot's own
uniform value hides what is added to it, even though that value may be used by later slots. -/
noncomputable section
namespace Nunatak.Adder
open Common Function

variable {α G : Type} [Fintype α] [AddCommGroup G] [Fintype G]

/-- The map that adds to the value at each slot `j` the value `f j u`. -/
def tri (f : α → (α → G) → G) (u : α → G) : α → G := fun j => u j + f j u

omit [Fintype α] [Fintype G] in
/-- If each `f j` reads only the slots of earlier time, the map is injective. -/
theorem tri_injective (t : α → ℕ) (f : α → (α → G) → G)
    (hf : ∀ j u u', (∀ i, t i < t j → u i = u' i) → f j u = f j u') : Injective (tri f) := by
  intro u u' h
  have key : ∀ k, ∀ j, t j = k → u j = u' j := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hj
      have hfe : f j u = f j u' := hf j u u' fun i hi => ih (t i) (hj ▸ hi) i rfl
      have hj' := congrFun h j
      simp only [tri] at hj'
      rw [hfe] at hj'
      exact add_right_cancel hj'
  funext j
  exact key (t j) j rfl

theorem tri_bijective (t : α → ℕ) (f : α → (α → G) → G)
    (hf : ∀ j u u', (∀ i, t i < t j → u i = u' i) → f j u = f j u') : Bijective (tri f) :=
  (Finite.injective_iff_bijective).1 (tri_injective t f hf)

/-- The map as a bijection. -/
def triEquiv (t : α → ℕ) (f : α → (α → G) → G)
    (hf : ∀ j u u', (∀ i, t i < t j → u i = u' i) → f j u = f j u') : (α → G) ≃ (α → G) :=
  Equiv.ofBijective (tri f) (tri_bijective t f hf)

@[simp] theorem triEquiv_apply (t : α → ℕ) (f : α → (α → G) → G)
    (hf : ∀ j u u', (∀ i, t i < t j → u i = u' i) → f j u = f j u') (u : α → G) :
    triEquiv t f hf u = tri f u := rfl

/-- A uniform draw stays uniform under the map. -/
theorem unif_map_tri [DecidableEq α] (t : α → ℕ) (f : α → (α → G) → G)
    (hf : ∀ j u u', (∀ i, t i < t j → u i = u' i) → f j u = f j u') :
    (unif (α → G)).map (tri f) = unif (α → G) :=
  unif_map_equiv (triEquiv t f hf)
end Nunatak.Adder
