import Moulin.Model.Window.Gate
import Moulin.Proof.Window.GateY0

open scoped ENNReal BigOperators Classical
open Finset

namespace Moulin.Proof.Window
open Shared.Mldsa.WhiteoutG (unif)

variable {τ : Ty} (P : Par τ)

def Par.dv (u : Fin 11 → Fin (2 ^ 46)) : Fin 11 → Fin 2 := fun i => if (u i).val < P.cdig i then 1 else 0
def Par.tv3 (v : Fin (2 ^ 46)) : Fin 3 := if v.val < P.ctop.2 then 2 else if v.val < P.ctop.1 then 1 else 0
def eDT (d : Fin 11 → Fin 2) (t : Fin 3) : ℤ := ∑ i, (2 : ℤ) ^ i.val * (d i : ℕ) + 2 ^ 11 * (t : ℕ)
noncomputable def piR (d : Fin 11 → Fin 2) (t : Fin 3) : ℝ :=
  (∏ i, if d i = 1 then pR P i else 1 - pR P i) * tR P t

lemma digOf_eq (u : Fin 11 → Fin (2 ^ 46)) (i : Fin 11) : P.digOf u i = ((P.dv u i : ℕ) : ℤ) := by
  unfold Par.digOf Par.dv; split_ifs <;> rfl

lemma topOf_eq (h : P.ctop.2 ≤ P.ctop.1) (v : Fin (2 ^ 46)) : P.topOf v = ((P.tv3 v : ℕ) : ℤ) := by
  unfold Par.topOf Par.tv3
  by_cases h2 : v.val < P.ctop.2
  · have h1 : v.val < P.ctop.1 := lt_of_lt_of_le h2 h
    simp [h1, h2]
  · by_cases h1 : v.val < P.ctop.1
    · simp [h1, h2]
    · simp [h1, h2]

lemma eOf_eq (h : P.ctop.2 ≤ P.ctop.1) (u : Fin 11 → Fin (2 ^ 46)) (v : Fin (2 ^ 46)) :
    P.eOf u v = eDT (P.dv u) (P.tv3 v) := by
  unfold Par.eOf eDT
  simp only [digOf_eq, topOf_eq P h]

lemma card_dv (hle : ∀ i, P.cdig i ≤ 2 ^ 46) (d : Fin 11 → Fin 2) :
    ((univ.filter fun u => P.dv u = d).card : ℝ) =
      ∏ i, (if d i = 1 then (P.cdig i : ℝ) else 2 ^ 46 - P.cdig i) := by
  have hs : (univ.filter fun u : Fin 11 → Fin (2 ^ 46) => P.dv u = d) =
      Fintype.piFinset fun i => univ.filter fun x : Fin (2 ^ 46) =>
        (if x.val < P.cdig i then (1 : Fin 2) else 0) = d i := by
    ext u; simp [Par.dv, funext_iff, Fintype.mem_piFinset]
  rw [hs, Fintype.card_piFinset, Nat.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  rcases Fin.exists_fin_two.mp ⟨d i, rfl⟩ with h0 | h1
  · rw [h0]
    have : (univ.filter fun x : Fin (2 ^ 46) => (if x.val < P.cdig i then (1 : Fin 2) else 0) = 0) =
        univ.filter fun x : Fin (2 ^ 46) => ¬ x.val < P.cdig i := by
      ext x; by_cases hx : x.val < P.cdig i <;> simp
    rw [this, filter_not, card_univ_sdiff, Fintype.card_fin, Fin.card_filter_val_lt,
      min_eq_right (hle i), Nat.cast_sub (hle i)]
    norm_num
  · rw [h1]
    have : (univ.filter fun x : Fin (2 ^ 46) => (if x.val < P.cdig i then (1 : Fin 2) else 0) = 1) =
        univ.filter fun x : Fin (2 ^ 46) => x.val < P.cdig i := by
      ext x; by_cases hx : x.val < P.cdig i <;> simp [hx]
    rw [this, Fin.card_filter_val_lt, min_eq_right (hle i)]
    simp

lemma card_tv (h : P.ctop.2 ≤ P.ctop.1 ∧ P.ctop.1 ≤ 2 ^ 46) (t : Fin 3) :
    ((univ.filter fun v => P.tv3 v = t).card : ℝ) = 2 ^ 46 * tR P t := by
  obtain ⟨h21, h1⟩ := h
  have h2 : P.ctop.2 ≤ 2 ^ 46 := h21.trans h1
  have c0 : ((univ.filter fun v => P.tv3 v = 0).card : ℝ) = 2 ^ 46 * tR P 0 := by
    have : (univ.filter fun v : Fin (2 ^ 46) => P.tv3 v = 0) =
        univ.filter fun v : Fin (2 ^ 46) => ¬ v.val < P.ctop.1 := by
      ext v; simp only [Par.tv3, mem_filter, mem_univ, true_and]
      by_cases a : v.val < P.ctop.2
      · have b : v.val < P.ctop.1 := lt_of_lt_of_le a h21
        simp [a, b]
      · by_cases b : v.val < P.ctop.1 <;> simp [a, b]
    rw [this, filter_not, card_univ_sdiff, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right h1,
      Nat.cast_sub h1]
    simp [tR]; ring
  have c1 : ((univ.filter fun v => P.tv3 v = 1).card : ℝ) = 2 ^ 46 * tR P 1 := by
    have : (univ.filter fun v : Fin (2 ^ 46) => P.tv3 v = 1) =
        (univ.filter fun v : Fin (2 ^ 46) => v.val < P.ctop.1) \
          univ.filter fun v : Fin (2 ^ 46) => v.val < P.ctop.2 := by
      ext v; simp only [Par.tv3, mem_filter, mem_univ, true_and, mem_sdiff]
      by_cases a : v.val < P.ctop.2
      · have b : v.val < P.ctop.1 := lt_of_lt_of_le a h21
        simp [a, b]
      · by_cases b : v.val < P.ctop.1 <;> simp [a, b]
    have hsub : (univ.filter fun v : Fin (2 ^ 46) => v.val < P.ctop.2) ⊆
        univ.filter fun v : Fin (2 ^ 46) => v.val < P.ctop.1 := by
      intro v; simp only [mem_filter, mem_univ, true_and]; intro a; exact lt_of_lt_of_le a h21
    rw [this, card_sdiff_of_subset hsub, Fin.card_filter_val_lt, Fin.card_filter_val_lt, min_eq_right h1,
      min_eq_right h2, Nat.cast_sub h21]
    simp [tR]; ring
  have c2 : ((univ.filter fun v => P.tv3 v = 2).card : ℝ) = 2 ^ 46 * tR P 2 := by
    have : (univ.filter fun v : Fin (2 ^ 46) => P.tv3 v = 2) =
        univ.filter fun v : Fin (2 ^ 46) => v.val < P.ctop.2 := by
      ext v; simp only [Par.tv3, mem_filter, mem_univ, true_and]
      by_cases a : v.val < P.ctop.2
      · simp [a]
      · by_cases b : v.val < P.ctop.1 <;> simp [a, b]
    rw [this, Fin.card_filter_val_lt, min_eq_right h2]
    simp [tR]; ring
  fin_cases t
  exacts [c0, c1, c2]

lemma card_dv' (hle : ∀ i, P.cdig i ≤ 2 ^ 46) (d : Fin 11 → Fin 2) :
    ((univ.filter fun u => P.dv u = d).card : ℝ) =
      (2 ^ 46) ^ 11 * ∏ i, (if d i = 1 then pR P i else 1 - pR P i) := by
  rw [card_dv P hle]
  have : ∀ i, (if d i = 1 then (P.cdig i : ℝ) else 2 ^ 46 - P.cdig i) =
      2 ^ 46 * (if d i = 1 then pR P i else 1 - pR P i) := by
    intro i; unfold pR; split_ifs <;> field_simp
  simp only [this, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem gate_dig (hd : ∀ i, P.cdig i ≤ 2 ^ 46) (ht : P.ctop.2 ≤ P.ctop.1 ∧ P.ctop.1 ≤ 2 ^ 46)
    (l : ZMod τ.Pm) (Y : ℤ) :
    P.gate l Y = (∑ w : Fin 4 → Fin (2 ^ 31), ∑ d : Fin 11 → Fin 2, ∑ t : Fin 3,
      piR P d t * (if P.Adm l ((Y + 2 ^ 31 * eDT d t + nOf w : ℤ) : ZMod τ.Pm) then 1 else 0)) /
        hU ^ 4 := by
  set G : (Fin 11 → Fin 2) → Fin 3 → (Fin 4 → Fin (2 ^ 31)) → ℝ := fun d t w =>
    if P.Adm l ((Y + 2 ^ 31 * eDT d t + nOf w : ℤ) : ZMod τ.Pm) then 1 else 0 with hG
  rw [gate_eq]
  have hA : ((univ.filter fun ω : Coins => P.Adm l ((Y + P.y0Of ω : ℤ) : ZMod τ.Pm)).card : ℝ) =
      ∑ u : Fin 11 → Fin (2 ^ 46), ∑ v : Fin (2 ^ 46), ∑ w : Fin 4 → Fin (2 ^ 31),
        G (P.dv u) (P.tv3 v) w := by
    rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    simp only [hG, Par.y0Of, eOf_eq P ht.1, add_assoc]
    split_ifs <;> simp
  have hB : ∑ u : Fin 11 → Fin (2 ^ 46), ∑ v : Fin (2 ^ 46), ∑ w, G (P.dv u) (P.tv3 v) w =
      ∑ d, ∑ t, ((univ.filter fun u => P.dv u = d).card : ℝ) *
        (((univ.filter fun v => P.tv3 v = t).card : ℝ) * ∑ w, G d t w) := by
    rw [← sum_fiberwise' univ P.dv (fun d => ∑ v : Fin (2 ^ 46), ∑ w, G d (P.tv3 v) w)]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_const, nsmul_eq_mul, ← sum_fiberwise' univ P.tv3 (fun t => ∑ w, G d t w), mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_const, nsmul_eq_mul]
  have hC : (Fintype.card Coins : ℝ) = (2 ^ 46) ^ 11 * (2 ^ 46 * hU ^ 4) := by
    simp only [Coins, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hU]; norm_num
  have hR : (∑ w : Fin 4 → Fin (2 ^ 31), ∑ d : Fin 11 → Fin 2, ∑ t : Fin 3, piR P d t * G d t w) =
      ∑ d, ∑ t, piR P d t * ∑ w, G d t w := by
    rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
  rw [hA, hB, hC, hR, sum_div, sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_div, sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [card_dv' P hd, card_tv P ht, piR]
  field_simp

end Moulin.Proof.Window
