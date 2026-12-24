import Aggregate.Outer.Proof.Fold.Samples
open Compressed

open Polynomial

namespace Aggregate.Iop

namespace NearProof

variable {E : Type} [Field E] {nz T : ℕ}

theorem eq_of_lo_hi {R : Type} (W₁ W₂ : Fin (T + T) → R) (hlo : lo W₁ = lo W₂)
    (hhi : hi W₁ = hi W₂) : W₁ = W₂ := by
  funext i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · exact congrFun hlo t
  · exact congrFun hhi t

theorem chance_equal_sums_le [Fintype E] {D : ℕ} (W₁ W₂ : Fin (T + T) → E[X])
    (h₁ : ∀ t, (W₁ t).natDegree ≤ D) (h₂ : ∀ t, (W₂ t).natDegree ≤ D) (hne : W₁ ≠ W₂)
    (S : Finset (Fin nz)) :
    chance {pt : Fin nz → E × E | ∀ s ∈ S, sumAt (pt s) (lo W₁) = sumAt (pt s) (lo W₂) ∧
      sumAt (pt s) (hi W₁) = sumAt (pt s) (hi W₂)} ≤ rho (Fintype.card E) D T ^ S.card := by
  have key : ∀ P Q : Fin T → E[X], P ≠ Q → (∀ t, (P t).natDegree ≤ D) →
      (∀ t, (Q t).natDegree ≤ D) →
      chance {pt : Fin nz → E × E | ∀ s ∈ S, sumAt (pt s) P = sumAt (pt s) Q} ≤
        rho (Fintype.card E) D T ^ S.card := by
    intro P Q hPQ hP hQ
    refine (chance_mono fun pt hpt s hs => ?_).trans
      (chance_sumAt_vanish_on (P := fun t => P t - Q t) (sub_ne_zero.mpr hPQ)
        (fun t => (natDegree_sub_le _ _).trans ((max_le (hP t) (hQ t)).trans D.le_succ)) S)
    rw [sumAt_sub, hpt s hs, sub_self]
  by_cases hlo : lo W₁ = lo W₂
  · exact (chance_mono fun pt hpt s hs => (hpt s hs).2).trans
      (key _ _ (fun hhi => hne (eq_of_lo_hi W₁ W₂ hlo hhi)) (fun _ => h₁ _) fun _ => h₂ _)
  · exact (chance_mono fun pt hpt s hs => (hpt s hs).1).trans
      (key _ _ hlo (fun _ => h₁ _) fun _ => h₂ _)

theorem exists_common_samples (pt : Fin nz → E × E) (b₁ b₂ : Fin nz → E)
    (W₁ W₂ : Fin (T + T) → E[X]) (h₁ : Near pt b₁ b₂ W₁) (h₂ : Near pt b₁ b₂ W₂) :
    ∃ S : Finset (Fin nz), S.card = nz - 2 ∧ ∀ W ∈ ({W₁, W₂} : Set (Fin (T + T) → E[X])),
      ∀ s ∈ S, sumAt (pt s) (lo W) = b₁ s ∧ sumAt (pt s) (hi W) = b₂ s := by
  classical
  let M : (Fin (T + T) → E[X]) → Finset (Fin nz) := fun W => Finset.univ.filter fun s =>
    ¬ (sumAt (pt s) (lo W) = b₁ s ∧ sumAt (pt s) (hi W) = b₂ s)
  have hM : ∀ W, Near pt b₁ b₂ W → (M W).card ≤ 1 := by
    intro W hW
    rw [← Set.ncard_coe_finset]
    simpa [Near, M] using hW
  have hU : (M W₁ ∪ M W₂).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hM W₁ h₁) (hM W₂ h₂))
  have hC : nz - 2 ≤ (M W₁ ∪ M W₂)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hC
  refine ⟨S, hcard, fun W hW s hs => ?_⟩
  by_contra h
  have hmem : s ∈ M W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  refine Finset.mem_compl.mp (hS hs) (Finset.mem_union.mpr ?_)
  rcases hW with rfl | rfl
  · exact Or.inl hmem
  · exact Or.inr hmem

end NearProof

theorem fold_near : FoldNearStmt := by
  intro E _ _ _ N T D a nz L xs w hL hnz
  classical
  have hfin : (listOf xs D a w).Finite := Set.finite_of_encard_le_coe hL
  have hLcard : hfin.toFinset.card ≤ L := by
    have h := hfin.cast_ncard_eq
    rw [Set.ncard_eq_toFinset_card _ hfin] at h
    exact_mod_cast h.trans_le hL
  refine (chance_le_card_mul
    (hfin.toFinset.powersetCard 2 ×ˢ (Finset.univ : Finset (Fin nz)).powersetCard (nz - 2))
    (fun i => {pt | ∀ W₁ ∈ i.1, ∀ W₂ ∈ i.1, ∀ s ∈ i.2,
      sumAt (pt s) (lo W₁) = sumAt (pt s) (lo W₂) ∧ sumAt (pt s) (hi W₁) = sumAt (pt s) (hi W₂)})
    (p := rho (Fintype.card E) D T ^ (nz - 2)) ?_ ?_).trans ?_
  · rintro pt ⟨b₁, b₂, W₁, hW₁, W₂, hW₂, hne, hn₁, hn₂⟩
    obtain ⟨S, hcard, hS⟩ := NearProof.exists_common_samples pt b₁ b₂ W₁ W₂ hn₁ hn₂
    refine ⟨({W₁, W₂}, S), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨?_, Finset.card_pair hne⟩, Finset.mem_powersetCard.mpr ⟨S.subset_univ, hcard⟩⟩, ?_⟩
    · exact Finset.insert_subset (hfin.mem_toFinset.mpr hW₁)
        (Finset.singleton_subset_iff.mpr (hfin.mem_toFinset.mpr hW₂))
    · intro V₁ hV₁ V₂ hV₂ s hs
      have e₁ := hS V₁ (by simpa using hV₁) s hs
      have e₂ := hS V₂ (by simpa using hV₂) s hs
      exact ⟨e₁.1.trans e₂.1.symm, e₁.2.trans e₂.2.symm⟩
  · rintro ⟨p, S⟩ hi
    obtain ⟨hp, hS⟩ := Finset.mem_product.mp hi
    obtain ⟨hpL, hp2⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨W₁, W₂, hne, rfl⟩ := Finset.card_eq_two.mp hp2
    have hm₁ : W₁ ∈ ({W₁, W₂} : Finset (Fin (T + T) → E[X])) := by simp
    have hm₂ : W₂ ∈ ({W₁, W₂} : Finset (Fin (T + T) → E[X])) := by simp
    rw [← (Finset.mem_powersetCard.mp hS).2]
    refine (chance_mono ?_).trans
      (NearProof.chance_equal_sums_le W₁ W₂ (hfin.mem_toFinset.mp (hpL hm₁)).1
        (hfin.mem_toFinset.mp (hpL hm₂)).1 hne S)
    exact fun pt hpt => hpt W₁ hm₁ W₂ hm₂
  · rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, Nat.choose_symm hnz, eN, Nat.cast_mul]
    have hrho : 0 ≤ rho (Fintype.card E) D T := by unfold rho; positivity
    gcongr

end Aggregate.Iop
