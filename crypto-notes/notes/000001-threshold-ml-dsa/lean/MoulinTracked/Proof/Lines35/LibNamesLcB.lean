import MoulinTracked.Proof.Lines35.LibNamesLcA

open Finset PowerSeries
open scoped BigOperators Classical Nat

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi

def sg (b : Bool) : ℝ := if b then 1 else -1

noncomputable def coinS (t : Prop) [Decidable t] (u : ℝ) : ℝ⟦X⟧ := (1 / 2 : ℝ) • ∑ b : Bool, (if t then sg b else 1) • HS u (sg b)

lemma coeff_coinS (t : Prop) [Decidable t] (u : ℝ) (k : ℕ) :
    coeff k (coinS t u) = if (Even k ↔ ¬ t) then u ^ k * He k 1 / k ! else 0 := by
  simp only [coinS, Fintype.sum_bool, map_smul, map_add, HS, coeff_mk, sg, smul_eq_mul, if_true, Bool.false_eq_true,
    if_false, herm_parity k 1]
  rcases Nat.even_or_odd k with h | h
  · by_cases ht : t
    · simp [h, ht, h.neg_one_pow]
    · simp [h, ht, h.neg_one_pow]; ring
  · by_cases ht : t <;> simp [Nat.not_even_iff_odd.2 h, ht, h.neg_one_pow] <;> ring

noncomputable def coinR (t : Prop) [Decidable t] (u : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k => if Even k then (if t then u ^ k * He (k + 1) 1 / (k + 1)! else u ^ k * He k 1 / k !) else 0

lemma coinS_eq (t : Prop) [Decidable t] (u : ℝ) : coinS t u = (if t then C u * X else 1) * coinR t u := by
  ext k
  rw [coeff_coinS]
  by_cases ht : t
  · rw [if_pos ht, mul_assoc, coeff_C_mul]
    rcases k with _ | k
    · simp [ht]
    · rw [coeff_succ_X_mul]
      simp only [coinR, coeff_mk, ht, not_true, iff_false, Nat.even_add_one, not_not, if_true]
      split_ifs <;> ring
  · simp [coinR, ht]

noncomputable def coinM (t : Prop) [Decidable t] (u v : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k => if Even k then (if t then v ^ k * |He (k + 1) 1| / (k + 1)! else u ^ k * |He k 1| / k !) else 0

lemma dom_coin (t : Prop) [Decidable t] {u v : ℝ} (h : u ^ 2 ≤ v ^ 2) : Dom (coinR t u) (coinM t u v) := fun k => by
  simp only [coinR, coinM, coeff_mk]
  split_ifs with hk ht
  · obtain ⟨j, rfl⟩ := hk
    rw [abs_div, abs_mul, Nat.abs_cast, ← two_mul, pow_mul, pow_mul, abs_of_nonneg (by positivity)]
    gcongr
  · rw [abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (hk.pow_nonneg _)]
  · simp

lemma coinM_nonneg (t : Prop) [Decidable t] (u v : ℝ) (k : ℕ) : 0 ≤ coeff k (coinM t u v) := by
  simp only [coinM, coeff_mk]
  split_ifs with hk ht
  · have := hk.pow_nonneg v; positivity
  · have := hk.pow_nonneg u; positivity
  · exact le_rfl

lemma coinM_zero (t : Prop) [Decidable t] (u v : ℝ) : coeff 0 (coinM t u v) = 1 := by
  simp [coinM, herm_rec.1, herm_rec.2.1]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

noncomputable def Psi (T : Finset κ) (u : κ → ℝ) : ℝ⟦X⟧ := ∏ x, coinS (x ∈ T) (u x)

lemma Psi_eq (T : Finset κ) (u : κ → ℝ) :
    Psi T u = C (∏ x ∈ T, u x) * (X ^ T.card * ∏ x, coinR (x ∈ T) (u x)) := by
  simp only [Psi, coinS_eq, prod_mul_distrib]
  rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const, map_prod, mul_assoc]

lemma Psi_low (T : Finset κ) (u : κ → ℝ) {n : ℕ} (h : n < T.card) : coeff n (Psi T u) = 0 := by
  rw [Psi_eq, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), mul_zero]

def EOK (j : ℕ) (P : ℕ → ℝ) (v : ℝ) (E : ℕ → ℝ) (N : ℕ) : Prop :=
  1 ≤ E 0 ∧ ∀ n, n < N → ∑ r ∈ range (n + 1),
    (if Even (r + 1) then P (r + 1) * |He (r + 1) 1| / (r + 1)! + j * (v ^ (r + 1) * |He (r + 2) 1| / (r + 2)!) else 0) *
      (r + 1) * E (n - r) ≤ E (n + 1) * (n + 1)

theorem Psi_le (T : Finset κ) (u : κ → ℝ) {v : ℝ} (hv : ∀ x ∈ T, u x ^ 2 ≤ v ^ 2) {P E : ℕ → ℝ} {N : ℕ}
    (hP : ∀ r, Even r → r ≤ N → ∑ x, u x ^ r ≤ P r) (hE : EOK T.card P v E N) {n : ℕ} (h1 : T.card ≤ n)
    (h2 : n - T.card ≤ N) : |coeff n (Psi T u)| ≤ |∏ x ∈ T, u x| * E (n - T.card) := by
  rw [Psi_eq, coeff_C_mul, coeff_X_pow_mul', if_pos h1, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hd : Dom (∏ x, coinR (x ∈ T) (u x)) (∏ x, coinM (x ∈ T) (u x) (if x ∈ T then v else u x)) :=
    dom_prod _ _ _ fun x _ => dom_coin _ (by split_ifs with hx; exacts [hv x hx, le_rfl])
  refine (hd _).trans (prod_le_exp univ _ (fun x n => coinM_nonneg _ _ _ n) (fun x => coinM_zero _ _ _)
    (fun r => if Even r then P r * |He r 1| / r ! + T.card * (v ^ r * |He (r + 1) 1| / (r + 1)!) else 0) E N
    (fun r hr => ?_) hE.1 hE.2 _ h2)
  simp only [coinM, coeff_mk]
  split_ifs with he
  · have e : ∀ x, (if x ∈ T then v ^ (r + 1) * |He (r + 1 + 1) 1| / (r + 1 + 1)!
        else u x ^ (r + 1) * |He (r + 1) 1| / (r + 1)!) ≤ u x ^ (r + 1) * (|He (r + 1) 1| / (r + 1)!) +
        (if x ∈ T then v ^ (r + 1) * |He (r + 1 + 1) 1| / (r + 1 + 1)! else 0) := fun x => by
      have := he.pow_nonneg (u x)
      by_cases hx : x ∈ T
      · simp only [if_pos hx]; exact le_add_of_nonneg_left (by positivity)
      · simp only [if_neg hx]; rw [add_zero, mul_div_assoc]
    refine (sum_le_sum fun x _ => e x).trans ?_
    rw [sum_add_distrib, ← sum_mul, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_div_assoc (P _)]
    exact add_le_add (mul_le_mul_of_nonneg_right (hP _ he (by omega)) (by positivity)) le_rfl
  · simp

lemma HS_scale (a c y : ℝ) : HS (a * c) y = rescale a (HS c y) := by
  ext k; simp only [HS, coeff_rescale, coeff_mk, mul_pow]; ring

lemma sum_coins (T : Finset κ) (u : κ → ℝ) (a : ℝ) :
    ∑ σ : κ → Bool, (∏ x, if x ∈ T then sg (σ x) else 1) • ∏ x, HS (a * u x) (sg (σ x)) =
      (2 : ℝ) ^ Fintype.card κ • rescale a (Psi T u) := by
  have e : ∀ σ : κ → Bool, (∏ x, if x ∈ T then sg (σ x) else 1) • ∏ x, HS (a * u x) (sg (σ x)) =
      ∏ x, (fun x (b : Bool) => (if x ∈ T then sg b else 1) • HS (a * u x) (sg b)) x (σ x) := fun σ => by
    rw [prod_smul]
  rw [sum_congr rfl fun σ _ => e σ, ← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) (fun x (b : Bool) => (if x ∈ T then sg b else 1) • HS (a * u x) (sg b)),
    Psi, map_prod, ← card_univ, ← prod_const, ← prod_smul]
  refine prod_congr rfl fun x _ => ?_
  ext k
  simp only [coinS, HS_scale, map_sum, map_smul, coeff_rescale, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun b _ => by ring

def kr (i m : ℕ) : ℤ :=
  (([[1, 4, 6, 4, 1], [1, 2, 0, -2, -1], [1, 0, -2, 0, 1], [1, -2, 0, 2, -1], [1, -4, 6, -4, 1]] : List (List ℤ)).getD i []).getD m 0

lemma sum_fin4 (F : (Fin 4 → Bool) → ℝ) :
    ∑ l, F l = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, F ![a, b, c, d] := by
  simp only [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

lemma kraw (t : Fin 4 → Prop) [DecidablePred t] (F : ℝ → ℝ) :
    ∑ l : Fin 4 → Bool, (∏ i, if t i then sg (l i) else 1) * F (∑ i, sg (l i)) =
      ∑ m ∈ range 5, (kr (univ.filter t).card m : ℝ) * F (4 - 2 * m) := by
  have hc : (univ.filter t).card = (if t 0 then 1 else 0) + (if t 1 then 1 else 0) + (if t 2 then 1 else 0) +
      (if t 3 then 1 else 0) := by rw [card_filter, Fin.sum_univ_four]
  rw [sum_fin4, hc]
  by_cases h0 : t 0 <;> by_cases h1 : t 1 <;> by_cases h2 : t 2 <;> by_cases h3 : t 3 <;>
    simp [Fin.sum_univ_four, Fin.prod_univ_four, h0, h1, h2, h3, sg, kr, sum_range_succ] <;> ring_nf

end MoulinTracked.Proof.Signs35.Names
