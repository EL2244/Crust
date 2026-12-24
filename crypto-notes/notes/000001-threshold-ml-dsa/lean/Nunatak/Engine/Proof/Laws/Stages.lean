import Nunatak.Engine.Proof.Laws.Tools
/-! # Two stages of independent coordinates

Uniform values read coordinate by coordinate, in two stages, where each coordinate of the second stage may depend on all of
the first stage: if each coordinate's values are uniform for every value of what it may depend on, all are uniform. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common
open scoped ENNReal

section Stages
variable {β : Type} [Fintype β] [Nonempty β]

/-- The values of coordinates of a subset, each a function of one input. -/
theorem unif_map_coords {K X Q : Type} [Fintype K] [DecidableEq K] [Fintype X] [Nonempty X] [Fintype Q] [DecidableEq Q]
    (C : K → Prop) (G : {k // C k} → X → Q → β) (h : ∀ k, (unif X).map (G k) = unif (Q → β)) :
    (unif (K → X)).map (fun r (i : {k // C k} × Q) => G i.1 (r i.1.val) i.2) = unif ({k // C k} × Q → β) := by
  have e1 : (fun r (i : {k // C k} × Q) => G i.1 (r i.1.val) i.2) =
      (Equiv.curry {k // C k} Q β).symm ∘ (fun y k => G k (y k)) ∘ fun r : K → X => r ∘ Subtype.val := by
    funext r i; rfl
  rw [e1, ← PMF.map_comp, ← PMF.map_comp, unif_map_restrict _ Subtype.val_injective, unif_eq_pi, ← Subgaussian.pi_map]
  simp only [h]
  rw [← unif_eq_pi, unif_map_equiv]

/-- **Two stages.** The first stage reads, at each coordinate of a subset, its own input; the second stage reads, at each
coordinate of a subset, its own input and all inputs of the first stage. If every coordinate's values are uniform for
every value of what it depends on, all values are uniform. -/
theorem unif_map_stages {K₁ K₂ X₁ X₂ Q₁ Q₂ : Type} [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂]
    [Fintype X₁] [Nonempty X₁] [Fintype X₂] [Nonempty X₂] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (C₁ : K₁ → Prop) (C₂ : K₂ → Prop) (G₁ : {k // C₁ k} → X₁ → Q₁ → β)
    (G₂ : (K₁ → X₁) → {k // C₂ k} → X₂ → Q₂ → β)
    (h₁ : ∀ k, (unif X₁).map (G₁ k) = unif (Q₁ → β)) (h₂ : ∀ y k, (unif X₂).map (G₂ y k) = unif (Q₂ → β)) :
    (unif ((K₁ → X₁) × (K₂ → X₂))).map (fun r => Sum.elim (fun i : {k // C₁ k} × Q₁ => G₁ i.1 (r.1 i.1.val) i.2)
      (fun i : {k // C₂ k} × Q₂ => G₂ r.1 i.1 (r.2 i.1.val) i.2)) =
      unif ((({k // C₁ k} × Q₁) ⊕ ({k // C₂ k} × Q₂)) → β) := by
  have e1 : (fun r : (K₁ → X₁) × (K₂ → X₂) => Sum.elim (fun i : {k // C₁ k} × Q₁ => G₁ i.1 (r.1 i.1.val) i.2)
      (fun i : {k // C₂ k} × Q₂ => G₂ r.1 i.1 (r.2 i.1.val) i.2)) =
      (Equiv.sumArrowEquivProdArrow _ _ β).symm ∘ fun r => ((fun i : {k // C₁ k} × Q₁ => G₁ i.1 (r.1 i.1.val) i.2),
        (fun i : {k // C₂ k} × Q₂ => G₂ r.1 i.1 (r.2 i.1.val) i.2)) := by
    funext r; rfl
  have key := unif_map_tri (fun r₁ : K₁ → X₁ => fun i : {k // C₁ k} × Q₁ => G₁ i.1 (r₁ i.1.val) i.2)
    (fun r₁ (r₂ : K₂ → X₂) => fun i : {k // C₂ k} × Q₂ => G₂ r₁ i.1 (r₂ i.1.val) i.2) (unif ({k // C₂ k} × Q₂ → β))
    fun y => unif_map_coords C₂ (G₂ y) (h₂ y)
  beta_reduce at key
  rw [e1, ← PMF.map_comp, key, unif_map_coords C₁ G₁ h₁, ← unif_prod, unif_map_equiv]
end Stages
end Nunatak.Engine.Laws
