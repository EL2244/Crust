import Ml87.Glaze.Centred.Game.Proof.Argument.Coset
import Ml87.Glaze.Common.Tools.GaussVec
-- A copy of `Glaze.Centred.Game.Proof.Argument.Degree` at the constants of ML-DSA-87.
/-! # The degree test -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal

/-- An event that holds at most once on each line in the direction `δ` has chance at most one over the size of the line. -/
theorem once_on_lines {G F : Type} [Fintype G] [AddCommGroup G] [Fintype F] [Nonempty F] (δ : F → G) (E : G → Prop)
    (h : ∀ γ a b, E (γ + δ a) → E (γ + δ b) → a = b) : mean (Common.unif G) (fun γ => ind (E γ)) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have s : (Fintype.card F : ℝ≥0∞) * mean (Common.unif G) (fun γ => ind (E γ)) ≤ 1 := by
    calc _ = ∑ a : F, mean (Common.unif G) (fun γ => ind (E (γ + δ a))) := by
          have e (a) : mean (Common.unif G) (fun γ => ind (E (γ + δ a))) = _ := mean_unif_equiv (Equiv.addRight (δ a)) fun γ => ind (E γ)
          simp only [e, sum_const, card_univ, nsmul_eq_mul]
      _ = mean (Common.unif G) fun γ => ∑ a : F, ind (E (γ + δ a)) := (mean_sum ..).symm
      _ ≤ 1 := mean_le_one _ fun γ => by
          by_cases e : ∃ a, E (γ + δ a)
          · obtain ⟨a, ha⟩ := e
            rw [sum_eq_single a (fun b _ hb => ind_neg fun hb' => hb (h γ b a hb' ha)) (by simp)]
            exact ind_le_one _
          · rw [sum_eq_zero fun a _ => ind_neg fun ha => e ⟨a, ha⟩]; exact zero_le
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact s

/-- Independent events on the places of a uniform function. -/
theorem all_places {n : ℕ} {G : Type} [Fintype G] [Nonempty G] (E : Fin n → G → Prop) {ε : ℝ≥0∞}
    (h : ∀ j, mean (Common.unif G) (fun γ => ind (E j γ)) ≤ ε) :
    mean (Common.unif (Fin n → G)) (fun γ => ind (∀ j, E j (γ j))) ≤ ε ^ n := by
  have e (γ : Fin n → G) : ind (∀ j, E j (γ j)) = ∏ j, ind (E j (γ j)) := by
    by_cases a : ∀ j, E j (γ j)
    · rw [ind_pos a, prod_eq_one fun j _ => ind_pos (a j)]
    · obtain ⟨j, hj⟩ := not_forall.1 a
      rw [ind_neg a, prod_eq_zero (mem_univ j) (ind_neg hj)]
  simp only [e]
  rw [unif_pi, Gauss.mean_each_prod (fun _ => Common.unif G) fun j γ => ind (E j γ)]
  exact (prod_le_prod' fun j _ => h j).trans (by simp)

theorem card_score : (Fintype.card Score : ℝ≥0∞) = prime := by rw [ZMod.card]

theorem Fits.sub_smul {G a b} (ha : Fits G a) (hb : Fits G b) (c : Score) : Fits G fun p => c * (a p - b p) := by
  obtain ⟨f, df, hf⟩ := ha; obtain ⟨g, dg, hg⟩ := hb
  exact ⟨c • (f - g), (degree_smul_le _ _).trans ((degree_sub_le _ _).trans (max_le df dg)), fun p hp => by
    rw [eval_smul, eval_sub, hf p hp, hg p hp, smul_eq_mul]⟩
theorem Fits.mono {G G' a} (h : Fits G a) (s : G' ⊆ G) : Fits G' a := h.imp fun _ h => ⟨h.1, fun p hp => h.2 p (s hp)⟩

theorem degree_lt_iff_le_pred {n : ℕ} {f : Score[X]} : f.degree < (n + 1 : ℕ) ↔ f.degree ≤ n := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [WithBot.bot_lt_coe, Nat.cast_withBot]
  · rw [degree_eq_natDegree h]; norm_cast; omega

theorem shifted_sum {F : Type} [Field F] (γ x : Fin 4 → Fin 22 → F) (k₀ r₀) (c : F) :
    ∑ k, ∑ r, (γ + Pi.single k₀ (Pi.single r₀ c) : Fin 4 → Fin 22 → F) k r * x k r = ∑ k, ∑ r, γ k r * x k r + c * x k₀ r₀ := by
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  congr 1
  rw [sum_eq_single k₀ (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp), Pi.single_eq_same,
    sum_eq_single r₀ (fun r _ hr => by simp [Pi.single_eq_of_ne hr]) (by simp), Pi.single_eq_same]
theorem solve_line {F : Type} [Field F] {a b : F} (ne : a ≠ b) (m s x : F) : (a - b)⁻¹ * (m + (s + a * x) - (m + (s + b * x))) = x := by
  field_simp [sub_ne_zero.2 ne]
  ring

theorem fits_small {G : Finset (Fin 8192)} (h : #G ≤ 83) (a) : Fits G a := by
  refine ⟨Lagrange.interpolate G pointAt a, ?_, fun p hp => Lagrange.eval_interpolate_at_node a coset.1.injOn hp⟩
  have := Lagrange.degree_interpolate_lt a (coset.1.injOn (s := G))
  have lt : (Lagrange.interpolate G pointAt a).degree < (83 : ℕ) := this.trans_le (by exact_mod_cast h)
  exact (degree_lt_iff_le_pred (n := 82)).1 lt

/-- Two polynomials of degree 82 that agree at 83 positions are equal. -/
theorem eq_of_agree {f g : Score[X]} (df : f.degree ≤ 82) (dg : g.degree ≤ 82) {G : Finset (Fin 8192)} (h : 83 ≤ #G)
    (e : ∀ p ∈ G, f.eval (pointAt p) = g.eval (pointAt p)) : f = g := by
  have lt : (82 : WithBot ℕ) < #G := by exact_mod_cast (by omega : 82 < #G)
  exact eq_of_degrees_lt_of_eval_index_eq G coset.1.injOn (df.trans_lt lt) (dg.trans_lt lt) e

theorem fits_of_parts {G : Finset (Fin 8192)} {a} (h : ∀ G' ⊆ G, #G' = 84 → Fits G' a) : Fits G a := by
  by_cases c : #G ≤ 83
  · exact fits_small c a
  obtain ⟨G₀, sub, card⟩ := exists_subset_card_eq (s := G) (n := 83) (by omega)
  obtain ⟨f, df, hf⟩ := fits_small card.le a
  refine ⟨f, df, fun p hp => ?_⟩
  by_cases m : p ∈ G₀
  · exact hf p m
  obtain ⟨g, dg, hg⟩ := h (insert p G₀) (insert_subset hp sub) (by rw [card_insert_of_notMem m, card])
  rw [eq_of_agree df dg card.ge fun r hr => (hf r hr).trans (hg r (mem_insert_of_mem hr)).symm]
  exact hg p (mem_insert_self ..)

theorem count_sets : Nat.choose 8192 84 * 2 ^ 206 ≤ prime ^ 20 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem degreeTest : DegreeTest := by
  refine fun A x => ⟨?_, fun γ h G sub all k r => fits_of_parts fun G' s c => ?_⟩
  swap
  · by_contra bad
    exact h ⟨G', s.trans sub, c, ⟨k, r, bad⟩, fun j => (all j).mono s⟩
  have one (G : Finset (Fin 8192)) : mean (Common.unif (Fin 20 → Rows)) (fun γ => ind ((∃ k r, ¬ Fits G fun p => (x p).1 k r) ∧
      ∀ j, Fits G fun p => (x p).2 j + ∑ k, ∑ r, γ j k r * (x p).1 k r)) ≤ (prime : ℝ≥0∞)⁻¹ ^ 20 := by
    by_cases b : ∃ k r, ¬ Fits G fun p => (x p).1 k r
    swap
    · simp [b, ind, mean]
    obtain ⟨k₀, r₀, bad⟩ := b
    refine (mean_ind_mono _ fun _ _ h => h.2).trans (all_places (fun j (γ : Rows) => Fits G fun p => (x p).2 j + ∑ k, ∑ r, γ k r * (x p).1 k r) fun j => ?_)
    rw [← card_score]
    refine once_on_lines (fun a : Score => Pi.single k₀ (Pi.single r₀ a)) _ fun γ a b ha hb => ?_
    by_contra ne
    refine bad ((ha.sub_smul hb (a - b)⁻¹).imp fun f hf => ⟨hf.1, fun p hp => (hf.2 p hp).trans ?_⟩)
    beta_reduce
    rw [shifted_sum, shifted_sum]
    exact solve_line ne ..
  calc _ ≤ mean (Common.unif (Fin 20 → Rows)) (fun γ => ind (∃ G ∈ powersetCard 84 (univ : Finset (Fin 8192)),
        (∃ k r, ¬ Fits G fun p => (x p).1 k r) ∧ ∀ j, Fits G fun p => (x p).2 j + ∑ k, ∑ r, γ j k r * (x p).1 k r)) :=
        mean_ind_mono _ fun _ _ ⟨G, _, c, h⟩ => ⟨G, mem_powersetCard.2 ⟨subset_univ _, c⟩, h⟩
    _ ≤ ∑ _G ∈ powersetCard 84 (univ : Finset (Fin 8192)), (prime : ℝ≥0∞)⁻¹ ^ 20 :=
        (mean_ind_exists_le ..).trans (sum_le_sum fun G _ => one G)
    _ ≤ _ := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.inv_pow, ← ENNReal.inv_pow,
        ← div_eq_mul_inv, ENNReal.div_le_iff (by simp [prime]) (by simp), mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      exact_mod_cast count_sets

end Glaze.Game.Argument
