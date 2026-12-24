import LowerBounds.Timelock.Proof.Kem.Sparse
/-! Few foreign strings, for a random function. -/

namespace LowerBounds.Timelock

open Finset
open scoped Classical

variable {K Pb : Type*} [Fintype K] [DecidableEq K] [Fintype Pb] [DecidableEq Pb]

theorem sparse_one (A : Tree K Pb (List Pb)) (u r : ℕ) (hu : ∀ Γ, (Tree.run Γ A).length ≤ u) :
    (univ.filter fun Γ : K → Pb => r ≤ (foreign A Γ).card).card * Fintype.card Pb ^ r ≤
      u ^ r * Fintype.card K ^ r * Fintype.card Pb ^ Fintype.card K := by
  have hsub : (univ.filter fun Γ : K → Pb => r ≤ (foreign A Γ).card) ⊆
      (univ : Finset (Fin r → Fin u)).biUnion fun ι => (univ : Finset (Fin r ↪ K)).biUnion fun ξ =>
        univ.filter (Ev A (fun j => (ι j : ℕ)) ξ) := by
    intro Γ hΓ
    simp only [mem_filter, mem_univ, true_and] at hΓ
    obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hΓ
    set e : Fin r ≃ t := (htc ▸ t.equivFin).symm
    have hmem : ∀ j, ((e j : Pb) ∈ foreign A Γ) := fun j => ht (e j).2
    have hwit : ∀ j, ∃ x, Γ x = (e j : Pb) ∧ x ∉ Tree.calls Γ A := fun j => (mem_filter.1 (hmem j)).2
    choose ξ hξ using hwit
    have hin : ∀ j, (e j : Pb) ∈ Tree.run Γ A := fun j => List.mem_toFinset.1 (mem_filter.1 (hmem j)).1
    have hξinj : Function.Injective ξ := fun j j' h => by
      have := (hξ j).1.symm.trans (h ▸ (hξ j').1); exact e.injective (Subtype.ext this)
    set ι : Fin r → Fin u := fun j => ⟨(Tree.run Γ A).idxOf (e j : Pb),
      lt_of_lt_of_le (List.idxOf_lt_length_iff.2 (hin j)) (hu Γ)⟩
    refine mem_biUnion.2 ⟨ι, mem_univ _, mem_biUnion.2 ⟨⟨ξ, hξinj⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, fun j => ⟨(hξ j).2, ?_⟩⟩⟩⟩
    simp only [ι, Function.Embedding.coeFn_mk, (hξ j).1]
    exact List.getElem?_idxOf (hin j)
  have h1 := Nat.mul_le_mul_right (Fintype.card Pb ^ r) ((card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun ι _ => card_biUnion_le)))
  rw [sum_mul] at h1
  have h2 : ∀ ι : Fin r → Fin u, (∑ ξ : Fin r ↪ K, (univ.filter (Ev A (fun j => (ι j : ℕ)) ξ)).card) * Fintype.card Pb ^ r ≤
      Fintype.card K ^ r * Fintype.card Pb ^ Fintype.card K := by
    intro ι
    rw [sum_mul]
    calc _ ≤ ∑ _ξ : Fin r ↪ K, Fintype.card Pb ^ Fintype.card K :=
          sum_le_sum fun ξ _ => card_event A _ ξ ξ.injective
      _ = Fintype.card (Fin r ↪ K) * Fintype.card Pb ^ Fintype.card K := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ Fintype.card K ^ r * Fintype.card Pb ^ Fintype.card K := by
          apply Nat.mul_le_mul_right
          rw [Fintype.card_embedding_eq, Fintype.card_fin]; exact Nat.descFactorial_le_pow _ _
  calc _ ≤ ∑ ι : Fin r → Fin u, (∑ ξ : Fin r ↪ K, (univ.filter (Ev A (fun j => (ι j : ℕ)) ξ)).card) * Fintype.card Pb ^ r := h1
    _ ≤ ∑ _ι : Fin r → Fin u, Fintype.card K ^ r * Fintype.card Pb ^ Fintype.card K := sum_le_sum fun ι _ => h2 ι
    _ = u ^ r * Fintype.card K ^ r * Fintype.card Pb ^ Fintype.card K := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_assoc]

theorem sparse {Adv : Type*} [Fintype Adv] (A : Adv → Tree K Pb (List Pb)) (u r : ℕ)
    (hu : ∀ p Γ, (Tree.run Γ (A p)).length ≤ u) (P : (K → Pb) → Adv) :
    (univ.filter fun Γ : K → Pb => r ≤ (foreign (A (P Γ)) Γ).card).card * Fintype.card Pb ^ r ≤
      Fintype.card Adv * u ^ r * Fintype.card K ^ r * Fintype.card Pb ^ Fintype.card K := by
  have hsub : (univ.filter fun Γ : K → Pb => r ≤ (foreign (A (P Γ)) Γ).card) ⊆
      (univ : Finset Adv).biUnion fun p => univ.filter fun Γ : K → Pb => r ≤ (foreign (A p) Γ).card := by
    intro Γ hΓ; simp only [mem_filter, mem_univ, true_and] at hΓ
    exact mem_biUnion.2 ⟨P Γ, mem_univ _, mem_filter.2 ⟨mem_univ _, hΓ⟩⟩
  have h1 := Nat.mul_le_mul_right (Fintype.card Pb ^ r) ((card_le_card hsub).trans card_biUnion_le)
  rw [sum_mul] at h1
  calc _ ≤ _ := h1
    _ ≤ ∑ _p : Adv, u ^ r * Fintype.card K ^ r * Fintype.card Pb ^ Fintype.card K :=
        sum_le_sum fun p _ => sparse_one (A p) u r (hu p)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; ring

end LowerBounds.Timelock
