import Rime.Proof.Lemmas.Sampler.SHermBasic
import Rime.Proof.Lemmas.Sampler.SStmt

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Fix
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

def Pq (κ β : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => κ
  | n + 2 => κ * Pq κ β (n + 1) + ((n : ℚ) + 1) * β * Pq κ β n

theorem Pq_nonneg {κ β : ℚ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) : ∀ n, 0 ≤ Pq κ β n
  | 0 => by simp [Pq]
  | 1 => by simpa [Pq] using hκ
  | n + 2 => by
    have h1 := Pq_nonneg hκ hβ (n + 1)
    have h0 := Pq_nonneg hκ hβ n
    simp only [Pq]; positivity

theorem psiM_le_Pq {U X c : ℝ} {κ β : ℚ} (hU : 0 < U) (hX : 0 ≤ X) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    (h1 : X * c ≤ (κ : ℝ) * U) (h2 : c ^ 2 ≤ (β : ℝ) * U) :
    ∀ n, c ^ n * psiM U X n ≤ (Pq κ β n : ℝ) ∧ c ^ (n + 1) * psiM U X (n + 1) ≤ (Pq κ β (n + 1) : ℝ)
  | 0 => by
    refine ⟨by simp [psiM_zero, Pq], ?_⟩
    rw [psiM_one, pow_one]
    simp only [Pq]
    rw [show c * (X / U) = (X * c) / U by ring, div_le_iff₀ hU]
    exact h1
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := psiM_le_Pq hU hX hc hκ hβ h1 h2 n
    refine ⟨ih1, ?_⟩
    have hP0 := psiM_nonneg hU hX n
    have hP1 := psiM_nonneg hU hX (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring, psiM_succ_succ]
    simp only [Pq]
    push_cast
    have e : c ^ (n + 2) * ((X * psiM U X (n + 1) + ((n : ℝ) + 1) * psiM U X n) / U) =
        (X * c / U) * (c ^ (n + 1) * psiM U X (n + 1)) + ((n : ℝ) + 1) * (c ^ 2 / U) * (c ^ n * psiM U X n) := by
      field_simp; ring
    rw [e]
    have hk : X * c / U ≤ κ := by rw [div_le_iff₀ hU]; exact h1
    have hb : c ^ 2 / U ≤ β := by rw [div_le_iff₀ hU]; exact h2
    have hq1 : 0 ≤ (Pq κ β (n + 1) : ℝ) := by exact_mod_cast Pq_nonneg hκ hβ (n + 1)
    have hq0 : 0 ≤ (Pq κ β n : ℝ) := by exact_mod_cast Pq_nonneg hκ hβ n
    have hA : 0 ≤ c ^ (n + 1) * psiM U X (n + 1) := by positivity
    have hB : 0 ≤ c ^ n * psiM U X n := by positivity
    have hXc : 0 ≤ X * c / U := by positivity
    have hcc : 0 ≤ c ^ 2 / U := by positivity
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    calc X * c / U * (c ^ (n + 1) * psiM U X (n + 1)) + ((n : ℝ) + 1) * (c ^ 2 / U) * (c ^ n * psiM U X n)
        ≤ (κ : ℝ) * (Pq κ β (n + 1) : ℝ) + ((n : ℝ) + 1) * (β : ℝ) * (Pq κ β n : ℝ) := by
          gcongr
      _ = _ := by ring

theorem foldl_snoc_getD {α : Type*} (f : List α → ℕ → α) (x : α) :
    ∀ (l : List ℕ) (init : List α) (k : ℕ), k < init.length →
      (l.foldl (fun d n => d ++ [f d n]) init).getD k x = init.getD k x
  | [], _, _, _ => rfl
  | a :: l, init, k, hk => by
    rw [List.foldl_cons, foldl_snoc_getD f x l _ k (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem dR_zero (m : List ℕ) : dR m 0 = 1 := by
  unfold dR dQ
  rw [foldl_snoc_getD _ _ _ _ 0 (by simp)]
  simp

theorem dR_one (m : List ℕ) : dR m 1 = 0 := by
  unfold dR dQ
  rw [foldl_snoc_getD _ _ _ _ 1 (by simp)]
  simp

theorem par_ratios {m : List ℕ} {W : ℝ} (hP : Par m W) :
    0 < W - (Asum m 1 : ℝ) ∧ 13 * √W * TT m ≤ (118 / 100 : ℝ) * (W - (Asum m 1 : ℝ)) ∧
      TT m ^ 2 ≤ (1 / 123 : ℝ) * (W - (Asum m 1 : ℝ)) := by
  have hT : 0 < TT m := by unfold TT; positivity
  have hlo := hP.lo
  have ha := hP.a1
  have hW0 : 0 ≤ W := by nlinarith
  set s := √W with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = W := Real.sq_sqrt hW0
  set t := TT m
  have h124 : 124 * t ^ 2 ≤ s ^ 2 := by rw [hss]; exact hlo
  have hst : 11.13 * t ≤ s := by nlinarith [sq_nonneg (s - 11.13 * t), sq_nonneg (s + 11.13 * t)]
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  nlinarith [mul_nonneg (sub_nonneg.2 hst) hT.le, mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hst)]

theorem sNear : SNear := by
  intro m W X hP hX
  obtain ⟨hU, hk, hb⟩ := par_ratios hP
  set U := W - (Asum m 1 : ℝ) with hUdef
  have hT : 0 < TT m := by unfold TT; positivity
  have hX0 : 0 ≤ 13 * √W := by positivity
  have hterm : ∀ r, |(-1) ^ r * dR m r * psi U X (2 * r)| ≤ (dMax r : ℝ) * (Pq (118 / 100) (1 / 123) (2 * r) : ℝ) := by
    intro r
    have hd := hP.d r
    have hpsi := abs_psi_le hU hX (2 * r)
    have hPq := (psiM_le_Pq (κ := 118 / 100) (β := 1 / 123) hU hX0 hT.le (by norm_num) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith) (2 * r)).1
    have hM0 := psiM_nonneg hU hX0 (2 * r)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hd.1]
    calc dR m r * |psi U X (2 * r)| ≤ ((dMax r : ℝ) * TT m ^ (2 * r)) * psiM U (13 * √W) (2 * r) :=
          mul_le_mul hd.2 hpsi (abs_nonneg _) (hd.1.trans hd.2)
      _ = (dMax r : ℝ) * (TT m ^ (2 * r) * psiM U (13 * √W) (2 * r)) := by ring
      _ ≤ (dMax r : ℝ) * (Pq (118 / 100) (1 / 123) (2 * r) : ℝ) := by
          have : (0 : ℝ) ≤ (dMax r : ℝ) := by
            have : (0 : ℚ) ≤ dMax r := by
              unfold dMax
              rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;> norm_num
            exact_mod_cast this
          gcongr
  have hsplit : sR m W X - 1 = ∑ r ∈ Finset.range 9, (-1) ^ (r + 2) * dR m (r + 2) * psi U X (2 * (r + 2)) := by
    unfold sR
    rw [Finset.sum_range_succ' _ 10, Finset.sum_range_succ' _ 9, dR_zero, dR_one]
    simp only [psi_zero, pow_zero, mul_one, mul_zero, zero_mul, add_zero, add_sub_cancel_right]
    rfl
  rw [hsplit]
  have hnum : ∑ r ∈ Finset.range 9, (dMax (r + 2) : ℝ) * (Pq (118 / 100) (1 / 123) (2 * (r + 2)) : ℝ) ≤ 1 / 50 := by
    have : ∑ r ∈ Finset.range 9, dMax (r + 2) * Pq (118 / 100) (1 / 123) (2 * (r + 2)) ≤ 1 / 50 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [dMax, Pq]
    have h2 : ((∑ r ∈ Finset.range 9, dMax (r + 2) * Pq (118 / 100) (1 / 123) (2 * (r + 2)) : ℚ) : ℝ) ≤
        ((1 / 50 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    exact h2
  calc |∑ r ∈ Finset.range 9, (-1) ^ (r + 2) * dR m (r + 2) * psi U X (2 * (r + 2))|
      ≤ ∑ r ∈ Finset.range 9, |(-1) ^ (r + 2) * dR m (r + 2) * psi U X (2 * (r + 2))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range 9, (dMax (r + 2) : ℝ) * (Pq (118 / 100) (1 / 123) (2 * (r + 2)) : ℝ) :=
        Finset.sum_le_sum fun r _ => hterm (r + 2)
    _ ≤ 1 / 50 := hnum

end Rime.Lemmas.Sampler.S.Fix
