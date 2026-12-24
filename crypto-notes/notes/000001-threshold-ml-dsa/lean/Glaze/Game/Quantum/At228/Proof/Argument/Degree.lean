import Glaze.Game.Quantum.At228.Proof.Argument.Coset
import Common.Tools.GaussVec
import Glaze.Game.Proof.Argument.Degree
/-! # The degree test -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (all_places card_score degree_lt_iff_le_pred once_on_lines solve_line)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal

theorem Fits.sub_smul {G a b} (ha : Fits G a) (hb : Fits G b) (c : Score) : Fits G fun p => c * (a p - b p) := by
  obtain ⟨f, df, hf⟩ := ha; obtain ⟨g, dg, hg⟩ := hb
  exact ⟨c • (f - g), (degree_smul_le _ _).trans ((degree_sub_le _ _).trans (max_le df dg)), fun p hp => by
    rw [eval_smul, eval_sub, hf p hp, hg p hp, smul_eq_mul]⟩
theorem Fits.mono {G G' a} (h : Fits G a) (s : G' ⊆ G) : Fits G' a := h.imp fun _ h => ⟨h.1, fun p hp => h.2 p (s hp)⟩

theorem shifted_sum {F : Type} [Field F] (γ x : Fin 4 → Fin 23 → F) (k₀ r₀) (c : F) :
    ∑ k, ∑ r, (γ + Pi.single k₀ (Pi.single r₀ c) : Fin 4 → Fin 23 → F) k r * x k r = ∑ k, ∑ r, γ k r * x k r + c * x k₀ r₀ := by
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  congr 1
  rw [sum_eq_single k₀ (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp), Pi.single_eq_same,
    sum_eq_single r₀ (fun r _ hr => by simp [Pi.single_eq_of_ne hr]) (by simp), Pi.single_eq_same]

theorem fits_small {G : Finset (Fin 8192)} (h : #G ≤ 91) (a) : Fits G a := by
  refine ⟨Lagrange.interpolate G pointAt a, ?_, fun p hp => Lagrange.eval_interpolate_at_node a coset.1.injOn hp⟩
  have := Lagrange.degree_interpolate_lt a (coset.1.injOn (s := G))
  have lt : (Lagrange.interpolate G pointAt a).degree < (91 : ℕ) := this.trans_le (by exact_mod_cast h)
  exact (degree_lt_iff_le_pred (n := 90)).1 lt

/-- Two polynomials of degree 90 that agree at 91 positions are equal. -/
theorem eq_of_agree {f g : Score[X]} (df : f.degree ≤ 90) (dg : g.degree ≤ 90) {G : Finset (Fin 8192)} (h : 91 ≤ #G)
    (e : ∀ p ∈ G, f.eval (pointAt p) = g.eval (pointAt p)) : f = g := by
  have lt : (90 : WithBot ℕ) < #G := by exact_mod_cast (by omega : 90 < #G)
  exact eq_of_degrees_lt_of_eval_index_eq G coset.1.injOn (df.trans_lt lt) (dg.trans_lt lt) e

theorem fits_of_parts {G : Finset (Fin 8192)} {a} (h : ∀ G' ⊆ G, #G' = 92 → Fits G' a) : Fits G a := by
  by_cases c : #G ≤ 91
  · exact fits_small c a
  obtain ⟨G₀, sub, card⟩ := exists_subset_card_eq (s := G) (n := 91) (by omega)
  obtain ⟨f, df, hf⟩ := fits_small card.le a
  refine ⟨f, df, fun p hp => ?_⟩
  by_cases m : p ∈ G₀
  · exact hf p m
  obtain ⟨g, dg, hg⟩ := h (insert p G₀) (insert_subset hp sub) (by rw [card_insert_of_notMem m, card])
  rw [eq_of_agree df dg card.ge fun r hr => (hf r hr).trans (hg r (mem_insert_of_mem hr)).symm]
  exact hg p (mem_insert_self ..)

theorem count_sets : Nat.choose 8192 92 * 2 ^ 242 ≤ prime ^ 22 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem degreeTest : DegreeTest := by
  refine fun A x => ⟨?_, fun γ h G sub all k r => fits_of_parts fun G' s c => ?_⟩
  swap
  · by_contra bad
    exact h ⟨G', s.trans sub, c, ⟨k, r, bad⟩, fun j => (all j).mono s⟩
  have one (G : Finset (Fin 8192)) : mean (Common.unif (Fin 22 → Rows)) (fun γ => ind ((∃ k r, ¬ Fits G fun p => (x p).1 k r) ∧
      ∀ j, Fits G fun p => (x p).2 j + ∑ k, ∑ r, γ j k r * (x p).1 k r)) ≤ (prime : ℝ≥0∞)⁻¹ ^ 22 := by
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
  calc _ ≤ mean (Common.unif (Fin 22 → Rows)) (fun γ => ind (∃ G ∈ powersetCard 92 (univ : Finset (Fin 8192)),
        (∃ k r, ¬ Fits G fun p => (x p).1 k r) ∧ ∀ j, Fits G fun p => (x p).2 j + ∑ k, ∑ r, γ j k r * (x p).1 k r)) :=
        mean_ind_mono _ fun _ _ ⟨G, _, c, h⟩ => ⟨G, mem_powersetCard.2 ⟨subset_univ _, c⟩, h⟩
    _ ≤ ∑ _G ∈ powersetCard 92 (univ : Finset (Fin 8192)), (prime : ℝ≥0∞)⁻¹ ^ 22 :=
        (mean_ind_exists_le ..).trans (sum_le_sum fun G _ => one G)
    _ ≤ _ := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.inv_pow, ← ENNReal.inv_pow,
        ← div_eq_mul_inv, ENNReal.div_le_iff (by simp [prime]) (by simp), mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      exact_mod_cast count_sets

end Glaze.Game.At228.Argument
