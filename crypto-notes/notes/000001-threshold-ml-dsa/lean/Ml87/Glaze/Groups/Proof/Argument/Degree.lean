import Ml87.Glaze.Groups.Proof.Argument.Coset
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Degree` for keys on small groups.
/-! # The degree test -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {κ : Kind}

theorem Fits.sub_smul {G a b} (ha : Fits κ G a) (hb : Fits κ G b) (c : Score) : Fits κ G fun p => c * (a p - b p) := by
  obtain ⟨f, df, hf⟩ := ha; obtain ⟨g, dg, hg⟩ := hb
  exact ⟨c • (f - g), (degree_smul_le _ _).trans_lt ((degree_sub_le _ _).trans_lt (max_lt df dg)), fun p hp => by
    rw [eval_smul, eval_sub, hf p hp, hg p hp, smul_eq_mul]⟩
theorem Fits.mono {G G' a} (h : Fits κ G a) (s : G' ⊆ G) : Fits κ G' a := h.imp fun _ h => ⟨h.1, fun p hp => h.2 p (s hp)⟩

theorem shifted_sum {F : Type} [Field F] {n : ℕ} (γ x : Fin n → Fin 22 → F) (k₀ r₀) (c : F) :
    ∑ k, ∑ r, (γ + Pi.single k₀ (Pi.single r₀ c) : Fin n → Fin 22 → F) k r * x k r = ∑ k, ∑ r, γ k r * x k r + c * x k₀ r₀ := by
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  congr 1
  rw [sum_eq_single k₀ (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp), Pi.single_eq_same,
    sum_eq_single r₀ (fun r _ hr => by simp [Pi.single_eq_of_ne hr]) (by simp), Pi.single_eq_same]

theorem fits_small {G : Finset (Fin 16384)} (h : #G ≤ κ.span) (a) : Fits κ G a :=
  ⟨Lagrange.interpolate G pointAt a, (Lagrange.degree_interpolate_lt a (coset.1.injOn (s := G))).trans_le (by exact_mod_cast h),
    fun p hp => Lagrange.eval_interpolate_at_node a coset.1.injOn hp⟩

/-- Two polynomials of degree below `n` that agree at `n` positions are equal. -/
theorem eq_of_agree {n : ℕ} {f g : Score[X]} (df : f.degree < n) (dg : g.degree < n) {G : Finset (Fin 16384)} (h : n ≤ #G)
    (e : ∀ p ∈ G, f.eval (pointAt p) = g.eval (pointAt p)) : f = g := by
  have le : (n : WithBot ℕ) ≤ #G := by exact_mod_cast h
  exact eq_of_degrees_lt_of_eval_index_eq G coset.1.injOn (df.trans_le le) (dg.trans_le le) e

theorem fits_of_parts {G : Finset (Fin 16384)} {a} (h : ∀ G' ⊆ G, #G' = κ.span + 1 → Fits κ G' a) : Fits κ G a := by
  by_cases c : #G ≤ κ.span
  · exact fits_small c a
  obtain ⟨G₀, sub, card⟩ := exists_subset_card_eq (s := G) (n := κ.span) (not_le.1 c).le
  obtain ⟨f, df, hf⟩ := fits_small card.le a
  refine ⟨f, df, fun p hp => ?_⟩
  by_cases m : p ∈ G₀
  · exact hf p m
  obtain ⟨g, dg, hg⟩ := h (insert p G₀) (insert_subset hp sub) (by rw [card_insert_of_notMem m, card])
  rw [eq_of_agree df dg card.ge fun r hr => (hf r hr).trans (hg r (mem_insert_of_mem hr)).symm]
  exact hg p (mem_insert_self ..)

theorem count_sets (κ : Kind) : Nat.choose 16384 (κ.span + 1) * 2 ^ 202 ≤ prime ^ 17 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; cases κ <;> decide +kernel

theorem degreeTest : DegreeTest := by
  refine fun κ A x => ⟨?_, fun γ h G sub all k r => fits_of_parts fun G' s c => ?_⟩
  swap
  · by_contra bad
    exact h ⟨G', s.trans sub, c, ⟨k, r, bad⟩, fun j => (all j).mono s⟩
  have one (G : Finset (Fin 16384)) : mean (Common.unif (Fin 17 → Lines κ)) (fun γ => ind ((∃ k r, ¬ Fits κ G fun p => (x p).1 k r) ∧
      ∀ j, Fits κ G fun p => (x p).2 j + ∑ k, ∑ r, γ j k r * (x p).1 k r)) ≤ (prime : ℝ≥0∞)⁻¹ ^ 17 := by
    by_cases b : ∃ k r, ¬ Fits κ G fun p => (x p).1 k r
    swap
    · simp [b, ind, mean]
    obtain ⟨k₀, r₀, bad⟩ := b
    refine (mean_ind_mono _ fun _ _ h => h.2).trans
      (all_places (fun j (γ : Lines κ) => Fits κ G fun p => (x p).2 j + ∑ k, ∑ r, γ k r * (x p).1 k r) fun j => ?_)
    rw [← card_score]
    refine once_on_lines (fun a : Score => Pi.single k₀ (Pi.single r₀ a)) _ fun γ a b ha hb => ?_
    by_contra ne
    refine bad ((ha.sub_smul hb (a - b)⁻¹).imp fun f hf => ⟨hf.1, fun p hp => (hf.2 p hp).trans ?_⟩)
    beta_reduce
    rw [shifted_sum, shifted_sum]
    exact solve_line ne ..
  calc _ ≤ mean (Common.unif (Fin 17 → Lines κ)) (fun γ => ind (∃ G ∈ powersetCard (κ.span + 1) (univ : Finset (Fin 16384)),
        (∃ k r, ¬ Fits κ G fun p => (x p).1 k r) ∧ ∀ j, Fits κ G fun p => (x p).2 j + ∑ k, ∑ r, γ j k r * (x p).1 k r)) :=
        mean_ind_mono _ fun _ _ ⟨G, _, c, h⟩ => ⟨G, mem_powersetCard.2 ⟨subset_univ _, c⟩, h⟩
    _ ≤ ∑ _G ∈ powersetCard (κ.span + 1) (univ : Finset (Fin 16384)), (prime : ℝ≥0∞)⁻¹ ^ 17 :=
        (mean_ind_exists_le ..).trans (sum_le_sum fun G _ => one G)
    _ ≤ _ := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.inv_pow, ← ENNReal.inv_pow,
        ← div_eq_mul_inv, ENNReal.div_le_iff (by simp [prime]) (by simp), mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      exact_mod_cast count_sets κ

end Glaze.Game.Joined.Argument
