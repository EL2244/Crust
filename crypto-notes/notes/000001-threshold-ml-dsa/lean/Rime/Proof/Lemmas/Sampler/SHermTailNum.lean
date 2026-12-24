import Rime.Proof.Lemmas.Sampler.SHermBasic
import Rime.Proof.Lemmas.Sampler.SHermMaj

open scoped BigOperators Nat
open Finset

namespace Rime.Lemmas.Sampler.S

theorem tn_alM_succ (A l : ℝ) (n : ℕ) :
    alM A l (n + 1) = alM A l n * (|l| + √(A * ((n : ℝ) + 1))) / ((n : ℝ) + 1) := rfl

theorem tn_beM_succ (W X : ℝ) (n : ℕ) :
    beM W X (n + 1) = beM W X n * (|X| + √(W * ((n : ℝ) + 1))) / W := rfl

theorem tn_alM_nonneg {A : ℝ} (l : ℝ) (hA : 0 ≤ A) : ∀ n, 0 ≤ alM A l n
  | 0 => by simp [alM]
  | n + 1 => by
    rw [tn_alM_succ]
    have := tn_alM_nonneg l hA n
    have h2 := Real.sqrt_nonneg (A * ((n : ℝ) + 1))
    positivity

theorem beM_pos {W : ℝ} (X : ℝ) (hW : 0 < W) : ∀ n, 0 < beM W X n
  | 0 => by simp [beM]
  | n + 1 => by
    rw [tn_beM_succ]
    have h1 := beM_pos X hW n
    have h2 : 0 < √(W * ((n : ℝ) + 1)) := Real.sqrt_pos.2 (by positivity)
    have h3 : 0 ≤ |X| := abs_nonneg X
    positivity

theorem psiM_le_beM {W : ℝ} (X : ℝ) (hW : 0 < W) : ∀ n, psiM W |X| n ≤ beM W X n
  | 0 => by simp [psiM, beM]
  | 1 => by
    have e : beM W X 1 = (|X| + √W) / W := by simp [beM]
    rw [e, psiM_one]
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg W]) hW.le
  | n + 2 => by
    have ih1 := psiM_le_beM X hW (n + 1)
    have ih0 := psiM_le_beM X hW n
    have hb0 := beM_pos X hW n
    have hX := abs_nonneg X
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hs1n : 0 ≤ √(W * ((n : ℝ) + 1)) := Real.sqrt_nonneg _
    have hs1sq : √(W * ((n : ℝ) + 1)) ^ 2 = W * ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
    have h12 : √(W * ((n : ℝ) + 1)) ≤ √(W * (((n + 1 : ℕ) : ℝ) + 1)) :=
      Real.sqrt_le_sqrt (by push_cast; nlinarith)
    have hbe1 : beM W X (n + 1) = beM W X n * (|X| + √(W * ((n : ℝ) + 1))) / W := rfl
    have hbe2 : beM W X (n + 2) = beM W X (n + 1) * (|X| + √(W * (((n + 1 : ℕ) : ℝ) + 1))) / W := rfl
    rw [psiM_succ_succ, hbe2]
    have hp1 : 0 ≤ psiM W |X| (n + 1) := psiM_nonneg hW hX (n + 1)
    apply div_le_div_of_nonneg_right _ hW.le
    have key : ((n : ℝ) + 1) * beM W X n ≤ beM W X (n + 1) * √(W * (((n + 1 : ℕ) : ℝ) + 1)) := by
      rw [hbe1]
      have h3 : W * ((n : ℝ) + 1) ≤ (|X| + √(W * ((n : ℝ) + 1))) * √(W * (((n + 1 : ℕ) : ℝ) + 1)) := by
        nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hW]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ih1 hX,
      mul_le_mul_of_nonneg_left ih0 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

theorem fac_le {T W X : ℝ} (hT : 0 < T) (hW : 124 * T ^ 2 ≤ W) (hX : |X| ≤ 12 * √W + 5.1 * T)
    {y : ℝ} (_hy : 0 ≤ y) :
    (|X| + √(W * y)) / W ≤ (|12 * √124 + 5.1| + √(124 * y)) / 124 / T := by
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  set w := √W with hw
  set c := √(124 : ℝ) with hc
  set s := √y with hs
  have hw0 : 0 < w := Real.sqrt_pos.2 hW0
  have hc0 : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg y
  have hww : w ^ 2 = W := Real.sq_sqrt hW0.le
  have hcc : c ^ 2 = 124 := Real.sq_sqrt (by norm_num)
  have hcT : c * T ≤ w := by
    have : √((124 : ℝ) * T ^ 2) ≤ w := Real.sqrt_le_sqrt hW
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hT.le] at this
  have e1 : √(W * y) = w * s := Real.sqrt_mul hW0.le y
  have e2 : √(124 * y) = c * s := Real.sqrt_mul (by norm_num) y
  have e3 : |12 * c + 5.1| = 12 * c + 5.1 := abs_of_pos (by positivity)
  rw [e1, e2, e3]
  have hcT0 : 0 < c * T := by positivity
  have hL : (|X| + w * s) / W ≤ (12 + s) / w + 5.1 * T / w ^ 2 := by
    rw [← hww]
    have : (|X| + w * s) / w ^ 2 ≤ (12 * w + 5.1 * T + w * s) / w ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have hR : (12 * c + 5.1 + c * s) / 124 / T = (12 + s) / (c * T) + 5.1 / (c ^ 2 * T) := by
    rw [← hcc]; field_simp; ring
  rw [hR]
  refine hL.trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_left (by positivity) hcT0 hcT
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (c * T) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hcT0.le hcT 2
    nlinarith

theorem beM_scale_le {T W X : ℝ} (hT : 0 < T) (hW : 124 * T ^ 2 ≤ W) (hX : |X| ≤ 12 * √W + 5.1 * T) :
    ∀ n, beM W X n ≤ beM 124 (12 * √124 + 5.1) n / T ^ n
  | 0 => by simp [beM]
  | n + 1 => by
    have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
    have ih := beM_scale_le hT hW hX n
    have hb := beM_pos X hW0 n
    rw [tn_beM_succ, tn_beM_succ]
    have hf := fac_le hT hW hX (y := (n : ℝ) + 1) (by positivity)
    have hf0 : 0 ≤ (|X| + √(W * ((n : ℝ) + 1))) / W := by
      have := Real.sqrt_nonneg (W * ((n : ℝ) + 1)); have := abs_nonneg X; positivity
    calc beM W X n * (|X| + √(W * ((n : ℝ) + 1))) / W
        = beM W X n * ((|X| + √(W * ((n : ℝ) + 1))) / W) := by ring
      _ ≤ (beM 124 (12 * √124 + 5.1) n / T ^ n) *
            ((|12 * √124 + 5.1| + √(124 * ((n : ℝ) + 1))) / 124 / T) :=
          mul_le_mul ih hf hf0 (hb.le.trans ih)
      _ = beM 124 (12 * √124 + 5.1) n * (|12 * √124 + 5.1| + √(124 * ((n : ℝ) + 1))) / 124 /
            T ^ (n + 1) := by
          rw [pow_succ]; field_simp

theorem ratio_half {T A l W X : ℝ} (hT : 0 < T) (hA0 : 0 ≤ A) (hA : A ≤ T ^ 2) (hl : |l| ≤ 5.1 * T)
    (hW : 124 * T ^ 2 ≤ W) (hX : |X| ≤ 12 * √W + 5.1 * T) {j k : ℕ} (hj : 77 ≤ j) (hk : k ≤ 20) :
    alM A l (j + 1) * beM W X (j + 1 + k) ≤ (1 / 2) * (alM A l j * beM W X (j + k)) := by
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have e : j + 1 + k = (j + k) + 1 := by omega
  rw [e, tn_alM_succ, tn_beM_succ]
  have ha := tn_alM_nonneg l hA0 j
  have hb := beM_pos X hW0 (j + k)
  set s := √((j : ℝ) + 1) with hs
  have hj77 : (77 : ℝ) ≤ j := by exact_mod_cast hj
  have hj1 : (78 : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have hss : s ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs88 : (8.8 : ℝ) ≤ s := by nlinarith
  have hA1 : √(A * ((j : ℝ) + 1)) ≤ T * s := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, hss]
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  have hr1 : (|l| + √(A * ((j : ℝ) + 1))) / ((j : ℝ) + 1) ≤ T * (5.1 + s) / s ^ 2 := by
    rw [hss]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hr2 := fac_le hT hW hX (y := ((j + k : ℕ) : ℝ) + 1) (by positivity)
  set c := √(124 : ℝ) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hcc : c ^ 2 = 124 := Real.sq_sqrt (by norm_num)
  have hclo : (11.135 : ℝ) ≤ c := by nlinarith
  set s' := √(((j + k : ℕ) : ℝ) + 1) with hs'
  have hs'0 : 0 ≤ s' := Real.sqrt_nonneg _
  have hs'le : s' ≤ s + 1.14 := by
    rw [hs', Real.sqrt_le_left (by positivity)]
    have : (((j + k : ℕ) : ℝ) + 1) ≤ s ^ 2 + 20 := by
      rw [hss]; push_cast; have : (k : ℝ) ≤ 20 := by exact_mod_cast hk
      linarith
    nlinarith
  have e2 : √(124 * (((j + k : ℕ) : ℝ) + 1)) = c * s' := Real.sqrt_mul (by norm_num) _
  have e3 : |12 * c + 5.1| = 12 * c + 5.1 := abs_of_pos (by positivity)
  rw [e2, e3] at hr2
  have hr2' : (12 * c + 5.1 + c * s') / 124 / T ≤ ((13.14 + s) / 11.135 + 0.0412) / T := by
    apply div_le_div_of_nonneg_right _ hT.le
    rw [← hcc]
    have h1 : (12 * c + 5.1 + c * s') / c ^ 2 = (12 + s') / c + 5.1 / c ^ 2 := by field_simp; ring
    rw [h1]
    have h2 : (12 + s') / c ≤ (13.14 + s) / 11.135 :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hclo
    have h3 : 5.1 / c ^ 2 ≤ 0.0412 := by rw [hcc]; norm_num
    linarith
  have hq1 : 0 ≤ (|l| + √(A * ((j : ℝ) + 1))) / ((j : ℝ) + 1) := by
    have := Real.sqrt_nonneg (A * ((j : ℝ) + 1)); have := abs_nonneg l; positivity
  have hq2 : 0 ≤ (|X| + √(W * (((j + k : ℕ) : ℝ) + 1))) / W := by
    have := Real.sqrt_nonneg (W * (((j + k : ℕ) : ℝ) + 1)); have := abs_nonneg X; positivity
  have hprod : (|l| + √(A * ((j : ℝ) + 1))) / ((j : ℝ) + 1) * ((|X| + √(W * (((j + k : ℕ) : ℝ) + 1))) / W)
      ≤ 1 / 2 := by
    have h1 := mul_le_mul hr1 (hr2.trans hr2') hq2 (by positivity)
    have h4 : T * (5.1 + s) / s ^ 2 * (((13.14 + s) / 11.135 + 0.0412) / T) =
        (5.1 + s) * ((13.14 + s) / 11.135 + 0.0412) / s ^ 2 := by
      field_simp
    have h5 : (5.1 + s) * ((13.14 + s) / 11.135 + 0.0412) / s ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h : (5.1 + s) * ((13.14 + s) / 11.135 + 0.0412) =
          (5.1 + s) * (13.14 + s) / 11.135 + 0.0412 * (5.1 + s) := by ring
      rw [h, div_add' _ _ _ (by norm_num : (11.135 : ℝ) ≠ 0), div_le_iff₀ (by norm_num)]
      nlinarith [sq_nonneg (s - 8.8), hs88]
    linarith
  calc alM A l j * (|l| + √(A * ((j : ℝ) + 1))) / ((j : ℝ) + 1) *
        (beM W X (j + k) * (|X| + √(W * (((j + k : ℕ) : ℝ) + 1))) / W)
      = (alM A l j * beM W X (j + k)) * ((|l| + √(A * ((j : ℝ) + 1))) / ((j : ℝ) + 1) *
          ((|X| + √(W * (((j + k : ℕ) : ℝ) + 1))) / W)) := by ring
    _ ≤ (alM A l j * beM W X (j + k)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg ha hb.le)
    _ = 1 / 2 * (alM A l j * beM W X (j + k)) := by ring

def qs : List ℚ := [0, 1, 23/16, 7/4, 2, 9/4, 5/2, 43/16, 23/8, 3, 51/16, 27/8, 7/2, 29/8, 15/4, 31/8, 4, 33/8, 17/4, 35/8, 9/2, 37/8, 19/4, 77/16, 79/16, 5, 41/8, 21/4, 85/16, 87/16, 11/2, 45/8, 91/16, 23/4, 47/8, 95/16, 6, 49/8, 99/16, 25/4, 51/8, 103/16, 13/2, 105/16, 107/16, 27/4, 109/16, 55/8, 111/16, 7, 57/8, 115/16, 29/4, 117/16, 59/8, 119/16, 15/2, 121/16, 61/8, 123/16, 31/4, 125/16, 63/8, 127/16, 8, 129/16, 65/8, 131/16, 33/4, 133/16, 67/8, 135/16, 17/2, 137/16, 69/8, 139/16, 35/4, 141/16, 71/8, 143/16, 9, 9, 145/16, 73/8, 147/16, 37/4, 149/16, 75/8, 151/16, 151/16, 19/2, 153/16, 77/8, 155/16, 39/4, 39/4, 157/16, 79/8]

theorem qs_ok : ∀ i ∈ List.range 98, (i : ℚ) ≤ (qs.getD i 0) ^ 2 ∧ 0 ≤ qs.getD i 0 := by decide +kernel

def alQ : ℕ → ℚ
  | 0 => 1
  | n + 1 => alQ n * (51 / 10 + qs.getD (n + 1) 0) / ((n : ℚ) + 1)

def c124 : ℚ := 111356 / 10000

def beQ : ℕ → ℚ
  | 0 => 1
  | n + 1 => beQ n * (12 * c124 + 51 / 10 + c124 * qs.getD (n + 1) 0) / 124

theorem sqrt_le_q {i : ℕ} (hi : i < 98) : √((i : ℝ)) ≤ ((qs.getD i 0 : ℚ) : ℝ) := by
  have h := qs_ok i (List.mem_range.2 hi)
  rw [Real.sqrt_le_left (by exact_mod_cast h.2)]
  exact_mod_cast h.1

theorem alM_le_alQ : ∀ n, n ≤ 97 → alM 1 5.1 n ≤ ((alQ n : ℚ) : ℝ)
  | 0, _ => by simp [alM, alQ]
  | n + 1, hn => by
    have ih := alM_le_alQ n (by omega)
    have h0 := tn_alM_nonneg (5.1 : ℝ) (zero_le_one) n
    rw [tn_alM_succ]
    have hq := sqrt_le_q (i := n + 1) (by omega)
    have e : (alQ (n + 1) : ℝ) = (alQ n : ℝ) * (51 / 10 + (qs.getD (n + 1) 0 : ℝ)) / ((n : ℝ) + 1) := by
      simp only [alQ]; push_cast; ring
    rw [e, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5.1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hq' : √((n : ℝ) + 1) ≤ (qs.getD (n + 1) 0 : ℝ) := by exact_mod_cast hq
    have h51 : (5.1 : ℝ) = 51 / 10 := by norm_num
    apply mul_le_mul ih (by rw [h51]; linarith) (by positivity) (h0.trans ih)

theorem beM_le_beQ : ∀ n, n ≤ 97 → beM 124 (12 * √124 + 5.1) n ≤ ((beQ n : ℚ) : ℝ)
  | 0, _ => by simp [beM, beQ]
  | n + 1, hn => by
    have ih := beM_le_beQ n (by omega)
    have h0 := beM_pos (12 * √124 + 5.1) (by norm_num : (0 : ℝ) < 124) n
    rw [tn_beM_succ]
    have hq := sqrt_le_q (i := n + 1) (by omega)
    have hq' : √((n : ℝ) + 1) ≤ (qs.getD (n + 1) 0 : ℝ) := by exact_mod_cast hq
    have hc : √(124 : ℝ) ≤ (c124 : ℝ) := by
      rw [Real.sqrt_le_left (by unfold c124; norm_num)]; unfold c124; norm_num
    have hc0 : 0 ≤ √(124 : ℝ) := Real.sqrt_nonneg _
    have e : (beQ (n + 1) : ℝ) =
        (beQ n : ℝ) * (12 * (c124 : ℝ) + 51 / 10 + (c124 : ℝ) * (qs.getD (n + 1) 0 : ℝ)) / 124 := by
      simp only [beQ]; push_cast; ring
    rw [e, abs_of_pos (by positivity : (0 : ℝ) < 12 * √124 + 5.1)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have e2 : √(124 * ((n : ℝ) + 1)) = √124 * √((n : ℝ) + 1) := Real.sqrt_mul (by norm_num) _
    rw [e2]
    have hs0 : 0 ≤ √((n : ℝ) + 1) := Real.sqrt_nonneg _
    have : 12 * √124 + 5.1 + √124 * √((n : ℝ) + 1) ≤
        12 * (c124 : ℝ) + 51 / 10 + (c124 : ℝ) * (qs.getD (n + 1) 0 : ℝ) := by
      have := mul_le_mul hc hq' hs0 (by unfold c124; positivity)
      have h51 : (5.1 : ℝ) = 51 / 10 := by norm_num
      have hc' : 12 * √(124 : ℝ) ≤ 12 * (c124 : ℝ) := by linarith
      rw [h51]; linarith
    exact mul_le_mul ih this (by positivity) (h0.le.trans ih)

theorem tail_num_q :
    ∑ r ∈ Finset.range 11, dMax r * (2 * (alQ (97 - 2 * r) * beQ 97)) ≤ 1 / 2 ^ 65 := by
  decide +kernel

theorem tail_num :
    ∑ r ∈ Finset.range 11, (dMax r : ℝ) * (2 * (alM 1 5.1 (97 - 2 * r) * beM 124 (12 * √124 + 5.1) 97)) ≤
      1 / 2 ^ 65 := by
  have hd : ∀ r ∈ Finset.range 11, (0 : ℝ) ≤ (dMax r : ℝ) := by
    intro r hr
    have : (0 : ℚ) ≤ dMax r := by
      have hr' := Finset.mem_range.1 hr
      interval_cases r <;> decide +kernel
    exact_mod_cast this
  calc ∑ r ∈ Finset.range 11, (dMax r : ℝ) * (2 * (alM 1 5.1 (97 - 2 * r) * beM 124 (12 * √124 + 5.1) 97))
      ≤ ∑ r ∈ Finset.range 11, (dMax r : ℝ) * (2 * ((alQ (97 - 2 * r) : ℝ) * (beQ 97 : ℝ))) := by
        refine Finset.sum_le_sum fun r hr => ?_
        apply mul_le_mul_of_nonneg_left _ (hd r hr)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (alM_le_alQ _ (by omega)) (beM_le_beQ 97 le_rfl)
          (beM_pos _ (by norm_num) 97).le ((tn_alM_nonneg _ zero_le_one _).trans (alM_le_alQ _ (by omega)))
    _ = ((∑ r ∈ Finset.range 11, dMax r * (2 * (alQ (97 - 2 * r) * beQ 97)) : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ ((1 / 2 ^ 65 : ℚ) : ℝ) := by exact_mod_cast tail_num_q
    _ = 1 / 2 ^ 65 := by norm_num

end Rime.Lemmas.Sampler.S
