import MoulinCores.Statement.Test

/-! # Masses in proportion to integers, and alias tables -/
noncomputable section
namespace MoulinCores.CoinCheck
open Common Finset Classical
open scoped ENNReal

theorem byMass_eq {n : ℕ} (w : Fin (n + 1) → ℕ) {N : ℕ} (hN : ∑ j, w j = N) (h0 : N ≠ 0) (j : Fin (n + 1)) :
    byMass w j = (w j : ℝ≥0∞) / N := by
  have e : tsum (fun j => (w j : ℝ≥0∞)) = N := by rw [tsum_fintype, ← Nat.cast_sum, hN]
  have h : tsum (fun j => (w j : ℝ≥0∞)) ≠ 0 ∧ tsum (fun j => (w j : ℝ≥0∞)) ≠ ⊤ := by
    rw [e]; exact ⟨by exact_mod_cast h0, ENNReal.natCast_ne_top _⟩
  unfold byMass
  simp only []
  rw [dif_pos h, PMF.normalize_apply, e, div_eq_mul_inv]

theorem byMass_toReal {n : ℕ} (w : Fin (n + 1) → ℕ) {N : ℕ} (hN : ∑ j, w j = N) (h0 : N ≠ 0) (j : Fin (n + 1)) :
    (byMass w j).toReal = (w j : ℝ) / N := by
  rw [byMass_eq w hN h0, ENNReal.toReal_div]; simp

theorem sum_restAtZero {n : ℕ} (b : ℕ) (w : Fin (n + 1) → ℕ) (h : ∑ i with i ≠ 0, w i ≤ 2 ^ b) :
    ∑ j, restAtZero b w j = 2 ^ b := by
  rw [← Finset.add_sum_erase _ _ (mem_univ 0)]
  have e : ∑ j ∈ univ.erase 0, restAtZero b w j = ∑ i with i ≠ 0, w i := by
    rw [filter_ne']
    exact sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj)
  rw [e, restAtZero, if_pos rfl]
  omega

/-- Each cell keeps a part of its share `F` and gives the rest to its alias. -/
theorem exists_alias {ι : Type} (F : ℕ) : ∀ (m : ℕ) (S : Finset ι) (w : ι → ℕ), #S = m → ∑ j ∈ S, w j = m * F →
    ∃ (keep : ι → ℕ) (other : ι → ι), (∀ j ∈ S, keep j ≤ F ∧ other j ∈ S) ∧
      ∀ l ∈ S, w l = keep l + ∑ j ∈ S with other j = l, (F - keep j) := by
  intro m
  induction m with
  | zero => intro S w hS _; exact ⟨w, id, by simp [card_eq_zero.1 hS], by simp [card_eq_zero.1 hS]⟩
  | succ m ih =>
    intro S w hS hw
    have hne : S.Nonempty := card_pos.1 (by omega)
    obtain ⟨a, haS, ha⟩ : ∃ a ∈ S, w a ≤ F := by
      by_contra hc
      push Not at hc
      have := sum_lt_sum_of_nonempty hne hc
      rw [sum_const, hS, smul_eq_mul] at this
      omega
    have hc : #(S.erase a) = m := by rw [card_erase_of_mem haS]; omega
    have hs : w a + ∑ j ∈ S.erase a, w j = (m + 1) * F := by rw [add_sum_erase _ _ haS, hw]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have he : S.erase a = ∅ := card_eq_zero.1 hc
      have hS' : S = {a} := by rw [← insert_erase haS, he]; rfl
      rw [he, sum_empty] at hs
      refine ⟨fun _ => F, id, fun _ h => ⟨le_rfl, h⟩, fun l hl => ?_⟩
      rw [hS', mem_singleton] at hl
      subst hl
      simp only [Nat.sub_self, sum_const_zero]
      omega
    obtain ⟨b, hbS, hb⟩ : ∃ b ∈ S.erase a, F ≤ w b := by
      by_contra hc'
      push Not at hc'
      have := sum_lt_sum_of_nonempty (card_pos.1 (by omega)) hc'
      rw [sum_const, hc, smul_eq_mul] at this
      nlinarith
    have hba : b ≠ a := ne_of_mem_erase hbS
    obtain ⟨keep, other, h1, h2⟩ := ih (S.erase a) (Function.update w b (w b - (F - w a))) hc (by
      rw [← add_sum_erase _ _ hbS] at hs ⊢
      rw [Function.update_self, sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ w]
      have e1 := Nat.sub_add_cancel ha
      have e2 := Nat.sub_add_cancel (show F - w a ≤ w b by omega)
      rw [add_mul, one_mul] at hs
      linarith)
    refine ⟨Function.update keep a (w a), Function.update other a b, fun j hj => ?_, fun l hl => ?_⟩
    · by_cases e : j = a
      · rw [e, Function.update_self, Function.update_self]; exact ⟨ha, mem_of_mem_erase hbS⟩
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact ⟨(h1 j (mem_erase.2 ⟨e, hj⟩)).1, mem_of_mem_erase (h1 j (mem_erase.2 ⟨e, hj⟩)).2⟩
    have split : ∑ j ∈ S with Function.update other a b j = l, (F - Function.update keep a (w a) j) =
        (if b = l then F - w a else 0) + ∑ j ∈ S.erase a with other j = l, (F - keep j) := by
      rw [sum_filter, sum_filter, ← add_sum_erase _ _ haS, Function.update_self, Function.update_self]
      congr 1
      exact sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
    rw [split]
    by_cases e : l = a
    · subst e
      rw [Function.update_self, if_neg hba, sum_eq_zero, add_zero, add_zero]
      intro j hj
      rw [mem_filter] at hj
      exact absurd hj.2 (ne_of_mem_erase (h1 j hj.1).2)
    · have := h2 l (mem_erase.2 ⟨e, hl⟩)
      rw [Function.update_of_ne e]
      by_cases e' : b = l
      · subst e'; rw [Function.update_self] at this; rw [if_pos rfl]; omega
      · rw [Function.update_of_ne (Ne.symm e')] at this; rw [if_neg e']; omega

theorem aliasDraw_apply {n : ℕ} (t : ℕ) (keep : Fin (n + 1) → ℕ) (other : Fin (n + 1) → Fin (n + 1)) (hk : ∀ j, keep j ≤ 2 ^ t)
    (l : Fin (n + 1)) : aliasDraw t keep other l =
      ((keep l + ∑ j with other j = l, (2 ^ t - keep j) : ℕ) : ℝ≥0∞) / ((n + 1) * 2 ^ t : ℕ) := by
  have below (j : Fin (n + 1)) : #{u : Fin (2 ^ t) | u.val < keep j} = keep j := by
    rw [Fin.card_filter_val_lt]; exact min_eq_right (hk j)
  have above (j : Fin (n + 1)) : #{u : Fin (2 ^ t) | ¬ u.val < keep j} = 2 ^ t - keep j := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ t)))) fun u => u.val < keep j
    rw [below, card_univ, Fintype.card_fin] at this
    omega
  have cell (j : Fin (n + 1)) : ∑ u : Fin (2 ^ t), (if l = (if u.val < keep j then j else other j) then 1 else 0 : ℕ) =
      (if j = l then keep j else 0) + if other j = l then 2 ^ t - keep j else 0 := by
    rw [← sum_filter_add_sum_filter_not univ fun u : Fin (2 ^ t) => u.val < keep j,
      sum_congr rfl fun u hu => by rw [if_pos (mem_filter.1 hu).2],
      sum_congr (s₁ := filter (fun u : Fin (2 ^ t) => ¬ u.val < keep j) univ) rfl fun u hu => by rw [if_neg (mem_filter.1 hu).2],
      sum_const, sum_const, below, above]
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
  have total : ∑ j, ∑ u : Fin (2 ^ t), (if l = (if u.val < keep j then j else other j) then 1 else 0 : ℕ) =
      keep l + ∑ j with other j = l, (2 ^ t - keep j) := by
    rw [sum_congr rfl fun j _ => cell j, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_filter]
  rw [← total]
  change ((unif (Fin (n + 1))).bind fun j => (unif (Fin (2 ^ t))).bind fun u => PMF.pure _) l = _
  simp only [PMF.bind_apply, PMF.pure_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [Nat.cast_mul, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

theorem alias_exists (n t : ℕ) (w : Fin (n + 1) → ℕ) (h : ∑ j, w j = (n + 1) * 2 ^ t) :
    ∃ keep other, aliasDraw t keep other = byMass w := by
  obtain ⟨keep, other, h1, h2⟩ := exists_alias (2 ^ t) (n + 1) univ w (by simp) h
  refine ⟨keep, other, PMF.ext fun l => ?_⟩
  rw [aliasDraw_apply t keep other (fun j => (h1 j (mem_univ _)).1), byMass_eq w h (by positivity), h2 l (mem_univ _)]
  congr!

end MoulinCores.CoinCheck
