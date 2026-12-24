import Rime.Proof.Lemmas.Sampler.SCertLightDefs
import Rime.Proof.Lemmas.Sampler.SCertSums
import Rime.Proof.Lemmas.Sampler.SHermBasic

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S.Cert
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem cdiv_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ cdiv a b := by
  unfold cdiv
  have key : a ≤ (a + b - 1) / b * b := by
    have h1 := Nat.lt_div_mul_add (a := a + b - 1) hb
    generalize (a + b - 1) / b * b = x at h1 ⊢
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast key

theorem cdiv_zero (b : ℕ) (hb : 0 < b) : cdiv 0 b = 0 := by
  unfold cdiv; rw [zero_add]; exact Nat.div_eq_of_lt (by omega)

theorem chiAux_eq (W k : ℕ) : ∀ (S : List ℕ) (n : ℕ),
    chiAux W k S n n ! (W ^ n) =
      ∑ i ∈ Finset.range S.length, cdiv (S.getD i 0 * (n + i)! * 2 ^ k) (W ^ (n + i))
  | [], n => by simp [chiAux]
  | s :: S, n => by
    rw [chiAux, show n ! * (n + 1) = (n + 1)! by rw [Nat.factorial_succ, mul_comm],
      show W ^ n * W = W ^ (n + 1) from (pow_succ W n).symm, chiAux_eq W k S (n + 1),
      List.length_cons, Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_cons_succ, show n + (i + 1) = n + 1 + i by omega]

def yN (X s2 : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => X
  | n + 2 => X * yN X s2 (n + 1) + (n + 1) * s2 * yN X s2 n

theorem dbAux_eq (X s2 k : ℕ) : ∀ (Mx : List ℕ) (n : ℕ),
    dbAux X s2 k Mx (yN X s2 n) (yN X s2 (n + 1)) n (s2 ^ n) =
      ∑ i ∈ Finset.range Mx.length, cdiv (Mx.getD i 0 * yN X s2 (n + i) * 2 ^ k) (s2 ^ (n + i))
  | [], n => by simp [dbAux]
  | x :: Mx, n => by
    have hy : X * yN X s2 (n + 1) + (n + 1) * s2 * yN X s2 n = yN X s2 (n + 2) := rfl
    rw [dbAux, hy, show s2 ^ n * s2 = s2 ^ (n + 1) from (pow_succ s2 n).symm, dbAux_eq X s2 k Mx (n + 1),
      List.length_cons, Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_cons_succ, show n + (i + 1) = n + 1 + i by omega]

theorem psiM_yN (X s2 : ℕ) (hs : (s2 : ℝ) ≠ 0) : ∀ n,
    psiM (s2 : ℝ) (X : ℝ) n = (yN X s2 n : ℝ) / (s2 : ℝ) ^ n
  | 0 => by simp [psiM, yN]
  | 1 => by simp [psiM, yN]
  | n + 2 => by
    rw [psiM_succ_succ, psiM_yN X s2 hs (n + 1), psiM_yN X s2 hs n]
    simp only [yN]
    push_cast
    field_simp
    ring

theorem psiM_win {W s μ : ℝ} (hs : 0 < s) (hsW : s ^ 2 ≤ W) (hμ : 0 ≤ μ) (n : ℕ) :
    psiM W (12 * √W + μ) n ≤ psiM (s ^ 2) (12 * s + μ) n := by
  have hW : 0 < W := lt_of_lt_of_le (by positivity) hsW
  set r := √W with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hW
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le hsW
  have e1 : psiM W (12 * r + μ) n = psiM 1 (12 + μ / r) n / r ^ n := by
    have h := psiM_scale (T := r) (w := 1) hr0.ne' one_ne_zero (12 + μ / r) n
    rwa [mul_one, hr, Real.sq_sqrt hW.le, ← hr, show r * (12 + μ / r) = 12 * r + μ by field_simp] at h
  have e2 : psiM (s ^ 2) (12 * s + μ) n = psiM 1 (12 + μ / s) n / s ^ n := by
    have h := psiM_scale (T := s) (w := 1) hs.ne' one_ne_zero (12 + μ / s) n
    rwa [mul_one, show s * (12 + μ / s) = 12 * s + μ by field_simp] at h
  rw [e1, e2]
  have hμrs : μ / r ≤ μ / s := div_le_div_of_nonneg_left hμ hs hsr
  have hm : psiM 1 (12 + μ / r) n ≤ psiM 1 (12 + μ / s) n :=
    psiM_mono one_pos (by positivity) (by linarith) n
  have hp : 0 ≤ psiM 1 (12 + μ / s) n := psiM_nonneg one_pos (by positivity) n
  calc psiM 1 (12 + μ / r) n / r ^ n ≤ psiM 1 (12 + μ / s) n / r ^ n := by gcongr
    _ ≤ psiM 1 (12 + μ / s) n / s ^ n := by
      apply div_le_div_of_nonneg_left hp (by positivity)
      exact pow_le_pow_left₀ hs.le hsr n

theorem sum_le_len (L : ℕ) (S : List ℕ) (g : ℕ → ℝ) (hg0 : ∀ n, S.length ≤ n → g n = 0) (hg : ∀ n, 0 ≤ g n) :
    ∑ n ∈ Finset.range L, g n ≤ ∑ n ∈ Finset.range S.length, g n := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun n => n < S.length)]
  have h2 : ∑ n ∈ (Finset.range L).filter (fun n => ¬ n < S.length), g n = 0 :=
    Finset.sum_eq_zero fun n hn => hg0 n (by simp at hn; omega)
  rw [h2, add_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn; simp at hn ⊢; omega
  · intro n _ _; exact hg n

theorem chiR_le (m : List ℕ) (S Mx : List ℕ) (hS : SumsOK m S Mx) (Va : ℕ) (hVa : 0 < Va) (V : ℝ)
    (hV : (Va : ℝ) ≤ V) : chiR m (4 * V) ≤ (chiU S Va : ℝ) / 2 ^ 264 := by
  have hVa' : (0 : ℝ) < Va := by exact_mod_cast hVa
  have hW : (0 : ℝ) < 4 * Va := by positivity
  have hWV : 4 * (Va : ℝ) ≤ 4 * V := by linarith
  have hc : chiU S Va = ∑ i ∈ Finset.range S.length, cdiv (S.getD i 0 * i ! * 2 ^ 200) ((4 * Va) ^ i) := by
    have h := chiAux_eq (4 * Va) 200 S 0
    simp only [Nat.factorial_zero, pow_zero, zero_add] at h
    exact h
  unfold chiR
  rw [hc, Nat.cast_sum, Finset.sum_div]
  have hpos : ∀ n : ℕ, 0 < (4 * Va) ^ n := fun n => pow_pos (by omega) n
  calc ∑ n ∈ Finset.range (NN + 1), (PowerSeries.coeff n (rhoS m) ^ 2 + ∑ l ∈ Finset.range m.length, lev2 m l n) *
        ((n ! : ℝ) / (4 * V) ^ n)
      ≤ ∑ n ∈ Finset.range (NN + 1), ((cdiv (S.getD n 0 * n ! * 2 ^ 200) ((4 * Va) ^ n) : ℕ) : ℝ) / 2 ^ 264 := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' : n ≤ NN := by simp at hn; omega
        have h1 := (hS n hn').1
        have hV0 : (0 : ℝ) < V := lt_of_lt_of_le hVa' hV
        have hf : (0 : ℝ) ≤ (n ! : ℝ) / (4 * V) ^ n := div_nonneg (by positivity) (pow_nonneg (by linarith) n)
        have hWn : (4 * (Va : ℝ)) ^ n ≤ (4 * V) ^ n := pow_le_pow_left₀ (by positivity) hWV n
        have hWn0 : (0 : ℝ) < (4 * (Va : ℝ)) ^ n := by positivity
        have hcd := cdiv_ge (S.getD n 0 * n ! * 2 ^ 200) ((4 * Va) ^ n) (hpos n)
        calc (PowerSeries.coeff n (rhoS m) ^ 2 + ∑ l ∈ Finset.range m.length, lev2 m l n) *
              ((n ! : ℝ) / (4 * V) ^ n)
            ≤ ((S.getD n 0 : ℝ) / 2 ^ 64) * ((n ! : ℝ) / (4 * V) ^ n) := by
              apply mul_le_mul_of_nonneg_right _ hf
              rw [le_div_iff₀ (by positivity)]; exact h1
          _ ≤ ((S.getD n 0 : ℝ) / 2 ^ 64) * ((n ! : ℝ) / (4 * (Va : ℝ)) ^ n) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact div_le_div_of_nonneg_left (by positivity) hWn0 hWn
          _ = ((S.getD n 0 * n ! * 2 ^ 200 : ℕ) : ℝ) / (((4 * Va) ^ n : ℕ) : ℝ) / 2 ^ 264 := by
              push_cast; field_simp; ring
          _ ≤ _ := div_le_div_of_nonneg_right hcd (by positivity)
    _ ≤ ∑ n ∈ Finset.range S.length, ((cdiv (S.getD n 0 * n ! * 2 ^ 200) ((4 * Va) ^ n) : ℕ) : ℝ) / 2 ^ 264 := by
        apply sum_le_len
        · intro n hn
          rw [List.getD_eq_default _ _ hn, zero_mul, zero_mul, cdiv_zero _ (hpos n)]; simp
        · intro n; positivity

theorem dbR_le (m : List ℕ) (S Mx : List ℕ) (hS : SumsOK m S Mx) (Va : ℕ) (hs0 : 0 < isq (4 * Va))
    (hs : isq (4 * Va) ^ 2 ≤ 4 * Va) (V : ℝ) (hV : (Va : ℝ) ≤ V) :
    dbR m (4 * V) (Xw m (4 * V)) ≤ (dbU m Mx Va : ℝ) / 2 ^ 164 := by
  set s := isq (4 * Va) with hsdef
  set X := 12 * s + mu m 0 m.length with hX
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hs2 : (s : ℝ) ^ 2 ≤ 4 * V := by
    have : ((s ^ 2 : ℕ) : ℝ) ≤ ((4 * Va : ℕ) : ℝ) := by exact_mod_cast hs
    push_cast at this; linarith
  have hd : dbU m Mx Va = ∑ i ∈ Finset.range Mx.length, cdiv (Mx.getD i 0 * yN X (s ^ 2) i * 2 ^ 100) ((s ^ 2) ^ i) := by
    have h := dbAux_eq X (s ^ 2) 100 Mx 0
    simp only [pow_zero, zero_add] at h
    exact h
  have hpos : ∀ n : ℕ, 0 < (s ^ 2) ^ n := fun n => pow_pos (pow_pos hs0 2) n
  unfold dbR
  rw [hd, Nat.cast_sum, Finset.sum_div]
  calc ∑ n ∈ Finset.range (NN + 1), (|PowerSeries.coeff n (rhoS m)| + ∑ l ∈ Finset.range m.length, levS m l n) *
        psiM (4 * V) (Xw m (4 * V)) n
      ≤ ∑ n ∈ Finset.range (NN + 1), ((cdiv (Mx.getD n 0 * yN X (s ^ 2) n * 2 ^ 100) ((s ^ 2) ^ n) : ℕ) : ℝ) / 2 ^ 164 := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' : n ≤ NN := by simp at hn; omega
        have h1 := (hS n hn').2
        have hW : (0 : ℝ) < 4 * V := by linarith [sq_nonneg (s : ℝ), pow_pos hs0' 2]
        have hψ0 : 0 ≤ psiM (4 * V) (Xw m (4 * V)) n := psiM_nonneg hW (by unfold Xw; positivity) n
        have hψ : psiM (4 * V) (Xw m (4 * V)) n ≤ (yN X (s ^ 2) n : ℝ) / ((s ^ 2 : ℕ) : ℝ) ^ n := by
          have h2 := psiM_win hs0' hs2 (Nat.cast_nonneg (mu m 0 m.length)) n
          have h3 := psiM_yN X (s ^ 2) (by positivity) n
          unfold Xw
          calc psiM (4 * V) (12 * √(4 * V) + (mu m 0 m.length : ℝ)) n
              ≤ psiM ((s : ℝ) ^ 2) (12 * (s : ℝ) + (mu m 0 m.length : ℝ)) n := h2
            _ = _ := by rw [← h3, hX]; push_cast; ring_nf
        have hcd := cdiv_ge (Mx.getD n 0 * yN X (s ^ 2) n * 2 ^ 100) ((s ^ 2) ^ n) (hpos n)
        have hden : (0 : ℝ) < ((s ^ 2 : ℕ) : ℝ) ^ n := by positivity
        calc (|PowerSeries.coeff n (rhoS m)| + ∑ l ∈ Finset.range m.length, levS m l n) * psiM (4 * V) (Xw m (4 * V)) n
            ≤ ((Mx.getD n 0 : ℝ) / 2 ^ 64) * psiM (4 * V) (Xw m (4 * V)) n := by
              apply mul_le_mul_of_nonneg_right _ hψ0
              rw [le_div_iff₀ (by positivity)]; exact h1
          _ ≤ ((Mx.getD n 0 : ℝ) / 2 ^ 64) * ((yN X (s ^ 2) n : ℝ) / ((s ^ 2 : ℕ) : ℝ) ^ n) := by
              apply mul_le_mul_of_nonneg_left hψ (by positivity)
          _ = ((Mx.getD n 0 * yN X (s ^ 2) n * 2 ^ 100 : ℕ) : ℝ) / (((s ^ 2) ^ n : ℕ) : ℝ) / 2 ^ 164 := by
              push_cast; field_simp; ring
          _ ≤ _ := div_le_div_of_nonneg_right hcd (by positivity)
    _ ≤ ∑ n ∈ Finset.range Mx.length, ((cdiv (Mx.getD n 0 * yN X (s ^ 2) n * 2 ^ 100) ((s ^ 2) ^ n) : ℕ) : ℝ) / 2 ^ 164 := by
        apply sum_le_len
        · intro n hn
          rw [List.getD_eq_default _ _ hn, zero_mul, zero_mul, cdiv_zero _ (hpos n)]; simp
        · intro n; positivity

end Rime.Lemmas.Sampler.S.Cert
