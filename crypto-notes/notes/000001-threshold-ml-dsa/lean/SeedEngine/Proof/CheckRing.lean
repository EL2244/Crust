import SeedEngine.Proof.CheckTools

/-! # Counts in a finite local ring: ideals, roots, blinds and weights -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Polynomial IsLocalRing
open scoped ENNReal

namespace Check
variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

/-- Elements with distinct residues have a unit difference. -/
theorem isUnit_sub_iff (a b : Λ) : IsUnit (a - b) ↔ residue Λ a ≠ residue Λ b := by
  rw [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]

theorem residues_pos [Finite Λ] : 0 < residues Λ := by
  have : Finite (ResidueField Λ) := Finite.of_surjective _ residue_surjective
  exact Nat.card_pos

/-- A uniform element has a residue in a set of at most `d` residues with chance at most `d / k`. -/
theorem mean_residue_mem [Fintype Λ] (S : Set (ResidueField Λ)) (d : ℕ) (h : S.encard ≤ d) :
    mean (unif Λ) (fun z => ind (residue Λ z ∈ S)) ≤ d / residues Λ := by
  have : Fintype (ResidueField Λ) := Fintype.ofSurjective _ residue_surjective
  have e := unif_map_onto (residue Λ).toAddMonoidHom residue_surjective
  have := mean_unif_set S d h
  rw [← e, mean_map, ← Nat.card_eq_fintype_card] at this
  exact this

/-- The roots of a polynomial other than zero meet at most as many residue classes as its degree. -/
theorem encard_residue_roots [Finite Λ] {g : Λ[X]} (hg : g ≠ 0) :
    (residue Λ '' {z | g.eval z = 0}).encard ≤ g.natDegree := by
  set S := residue Λ '' {z | g.eval z = 0}
  have hf : S.Finite := (Set.toFinite _).image _
  choose! l hl using fun r (hr : r ∈ S) => hr
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_le]
  by_contra! h
  refine hg (eq_zero_of_roots (s := hf.toFinset) (v := l) (fun i hi j hj hij => ?_) h fun i hi => (hl i (by simpa using hi)).1)
  rw [isUnit_sub_iff, (hl i (by simpa using hi)).2, (hl j (by simpa using hj)).2]
  exact hij

/-- The sum of the tested values under given blinds, as an additive map of the blinds. -/
def blind {R I : Type} [CommRing R] [Fintype I] (Δ : I → R) : (I → R) →+ R where
  toFun b := ∑ i, b i * Δ i
  map_zero' := by simp
  map_add' b b' := by simp [add_mul, sum_add_distrib]

theorem mem_range_blind {R I : Type} [CommRing R] [Fintype I] (Δ : I → R) (y : R) :
    y ∈ (blind Δ).range ↔ y ∈ Ideal.span (Set.range Δ) := Ideal.mem_span_range_iff_exists_fun.symm
end Check
open Check

theorem idealSize : IdealSize := by
  intro Λ _ _ _ I hI
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  choose l hl using residue_surjective (R := Λ)
  refine Nat.card_le_card_of_injective (fun r => (⟨l r * x, I.mul_mem_left _ hx⟩ : I)) fun r r' e => by_contra fun h => x0 ?_
  have u : IsUnit (l r - l r') := by rwa [isUnit_sub_iff, hl, hl]
  exact u.mul_right_eq_zero.1 (by rw [sub_mul, sub_eq_zero]; exact congrArg Subtype.val e)

theorem fewRoots : FewRoots := fun Λ _ _ _ g d hg hd =>
  (mean_ind_mono _ fun z _ hz => ⟨z, hz, rfl⟩).trans
    (mean_residue_mem (residue Λ '' {z | g.eval z = 0}) d ((encard_residue_roots hg).trans (Nat.cast_le.2 hd)))

theorem blinds : Blinds := by
  intro Λ I _ _ _ _ Δ
  refine ⟨?_, fun hΔ y => (mean_hom_le (blind Δ) y).trans ?_⟩
  · have := unif_map_range (blind Δ)
    simp only [mem_range_blind] at this
    exact this
  · have h : residues Λ ≤ Nat.card (blind Δ).range := by
      refine (idealSize Λ (Ideal.span (Set.range Δ)) fun e => hΔ (funext fun i => ?_)).trans_eq ?_
      · exact Ideal.span_eq_bot.1 e _ ⟨i, rfl⟩
      · exact Nat.card_congr (Equiv.subtypeEquivRight fun y => (mem_range_blind Δ y).symm)
    gcongr

theorem weights : Weights := by
  intro Λ A B R _ _ _ _ _ _ row h
  refine ⟨fun pair => ?_, (blinds Λ R row).2 h 0⟩
  obtain ⟨p₀, hp⟩ := Function.ne_iff.1 h
  let col : (B → Λ) → A → Λ := fun β a => ∑ b, β b * ∑ p with pair p = (a, b), row p
  have e (α : A → Λ) (β : B → Λ) : ∑ p, α (pair p).1 * β (pair p).2 * row p = ∑ a, α a * col β a := by
    simp only [col, mul_sum, ← sum_product', univ_product_univ]
    rw [← sum_fiberwise univ pair]
    refine sum_congr rfl fun q _ => sum_congr rfl fun p hp => ?_
    rw [(mem_filter.1 hp).2, mul_assoc]
  have first : mean (unif (B → Λ)) (fun β => ind (col β = 0)) ≤ 1 / residues Λ := by
    refine (mean_ind_mono _ fun β _ hβ => congrFun hβ (pair p₀).1).trans ((blinds Λ B _).2 (fun z => hp ?_) 0)
    have := congrFun z (pair p₀).2
    rwa [sum_eq_single p₀ (fun p hp ne => absurd (pair.injective (mem_filter.1 hp).2) ne) (by simp)] at this
  rw [mean_unif_prod, mean_comm]
  refine (mean_le_add_bad _ (g' := fun _ => 1 / residues Λ) (B := fun β => col β = 0)
    (fun _ => mean_ind_le_one ..) fun β _ hβ => ?_).trans ?_
  · simpa only [e] using (blinds Λ A (col β)).2 hβ 0
  · rw [mean_const, show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_div]
    gcongr

end SeedEngine.Proof
