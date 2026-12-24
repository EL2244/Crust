import Glaze.Game.Proof.RimeKeys.Top
import Glaze.Game.Proof.RimeKeys.Pick
/-! # Pieces under a narrower check, and how often each party finds a piece -/
noncomputable section
namespace Glaze.Game.RimeKeys
open Common hiding Vec
open Common.Subgaussian Classical
open Finset hiding image pi
open scoped ENNReal

theorem narrower (test φ : Pair → Prop) (x s) (h : piece test x = some s) :
    (φ s → piece (fun y => test y ∧ φ y) x = some s) ∧ (¬ φ s → piece (fun y => test y ∧ φ y) x ≠ some s) := by
  refine ⟨fun hs => ?_, fun hs e => hs (by have := List.find?_some (p := _) (l := List.ofFn x) e; simp only [decide_eq_true_eq] at this; exact this.2)⟩
  obtain ⟨a, l, r, e, b⟩ := List.find?_eq_some_iff_append.1 h
  refine List.find?_eq_some_iff_append.2 ⟨by simpa [hs] using a, l, r, e, fun y hy => ?_⟩
  have := b y hy
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this ⊢
  exact fun c => this c.1
theorem empty_le {α : Type} (χ : PMF α) (test : α → Prop) {c : ℝ≥0∞} (miss : mean χ (fun x => ind ¬ test x) ≤ c) (k : ℕ) :
    mean (each k fun _ => χ) (fun x => ind ((List.ofFn x).find? (test ·) = none)) ≤ c ^ k := by
  induction k with
  | zero => exact (mean_ind_le_one ..).trans_eq (pow_zero _).symm
  | succ k ih =>
    have he (h : (Fin (k + 1) → α) → ℝ≥0∞) : mean (each (k + 1) fun _ => χ) h =
        mean χ fun a => mean (each k fun _ => χ) fun w => h (Fin.cons a w) := by
      show mean (χ.bind fun a => (each k fun _ => χ).bind fun w => PMF.pure (Fin.cons a w)) h = _
      simp
    rw [he, pow_succ']
    refine le_trans ?_ (mul_le_mul' miss le_rfl)
    rw [← mean_mul_const]
    refine mean_mono _ fun a _ => ?_
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases h : test a
    · simp [h]
    · simpa [h] using ih
theorem finds : Finds := by
  intro ρ row e c hc
  have rate := passRates ρ row e c hc
  generalize tried ρ c.1 = test at rate ⊢
  have low : (0.925 : ℝ) ≤ passRate test := le_trans (by
    simp only [checks, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num) rate
  have both {α : Type} (p : PMF α) (P : α → Prop) : (mean p fun a => ind (P a)).toReal + (mean p fun a => ind ¬ P a).toReal = 1 := by
    rw [← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), mean_ind_add_not, ENNReal.toReal_one]
  have miss : mean (gauss₂ 7.2 1.475) (fun x => ind ¬ test x) ≤ .ofReal 0.075 := by
    rw [ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) (by norm_num)]
    have := both (gauss₂ 7.2 1.475) test
    rw [passRate, ← mean_ind] at low
    linarith
  have one (i : Party ρ) : mean (redrawn test ρ) (fun s => ind (s i = none)) ≤ .ofReal 0.075 ^ 64 := by
    rw [redrawn, indep_update _ i]
    simp only [mean_bind, mean_map, Function.update_self, mean_const]
    exact empty_le _ test miss 64
  have some : mean (redrawn test ρ) (fun s => ind ¬ ∀ i, s i ≠ none) ≤ .ofReal (2⁻¹ ^ 230) := by
    refine (mean_ind_mono _ (fun s _ h => ?_)).trans ((mean_ind_exists_le univ (redrawn test ρ) fun i s => s i = none).trans
      ((sum_le_card_nsmul _ _ _ fun i _ => one i).trans ?_))
    · simpa using h
    · have N : ρ.N ≤ 20 := (by decide : ∀ ρ ∈ rows, ρ.N ≤ 20) ρ row
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_right (show (ρ.N : ℝ) ≤ 20 by exact_mod_cast N) (by positivity)) (by norm_num))
  have := both (redrawn test ρ) fun s => ∀ i, s i ≠ none
  rw [ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) (by positivity)] at some
  rw [allFind, ← mean_ind]
  linarith

end Glaze.Game.RimeKeys
