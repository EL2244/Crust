import Rime.Proof.Lemmas.Laws.GHermAlg
import Rime.Proof.Lemmas.Sampler.SHermMaj

open scoped BigOperators Nat
open PowerSeries Finset

namespace Rime.Lemmas.Sampler.S
open Mldsa.LawG

theorem coeff_eS' (a : ℝ) (n : ℕ) : coeff n (eS a) = a ^ n / (n ! : ℝ) := by
  unfold eS; rw [coeff_mk]

theorem coeff_gS (A : ℝ) (n : ℕ) :
    coeff n (gS A) = if n % 2 = 0 then (-A / 2) ^ (n / 2) / ((n / 2)! : ℝ) else 0 := by
  unfold gS; rw [coeff_mk]

theorem coeff_prS (m : List ℕ) (n : ℕ) :
    coeff n (prS m) = if n % 2 = 0 then (-1) ^ (n / 2) * dR m (n / 2) else 0 := by
  unfold prS; rw [coeff_mk]

theorem aC_zero (A l : ℝ) : aC A l 0 = 1 := by
  unfold aC; rw [coeff_mul]; simp [coeff_eS', coeff_gS]

theorem aC_one (A l : ℝ) : aC A l 1 = l := by
  unfold aC; rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, coeff_eS', coeff_gS]

theorem derivative_eS (l : ℝ) : d⁄dX (eS l) = C l * eS l := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_eS', coeff_eS', Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem derivative_gS (A : ℝ) : d⁄dX (gS A) = C (-A) * (X * gS A) := by
  ext n
  rw [coeff_derivative, coeff_C_mul]
  rcases n with _ | n
  · simp [coeff_gS]
  · rw [coeff_succ_X_mul, coeff_gS, coeff_gS]
    rcases Nat.even_or_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
    ·
      subst hi
      have h1 : (i + i + 1 + 1) % 2 = 0 := by omega
      have h2 : (i + i) % 2 = 0 := by omega
      have h3 : (i + i + 1 + 1) / 2 = i + 1 := by omega
      have h4 : (i + i) / 2 = i := by omega
      rw [if_pos h1, if_pos h2, h3, h4, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
      ring
    · subst hi
      have h1 : (2 * i + 1 + 1 + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * i + 1) % 2 ≠ 0 := by omega
      rw [if_neg h1, if_neg h2]
      simp

theorem aC_rec (A l : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * aC A l (n + 2) = l * aC A l (n + 1) - A * aC A l n := by
  have hD : d⁄dX (gS A * eS l) = (C l - C A * X) * (gS A * eS l) := by
    rw [Derivation.leibniz, derivative_eS, derivative_gS, smul_eq_mul, smul_eq_mul]
    simp only [map_neg]
    ring
  have h := congrArg (coeff (n + 1)) hD
  rw [coeff_derivative, sub_mul, map_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul] at h
  unfold aC
  push_cast at h ⊢
  linarith

theorem aC_eq_He {A : ℝ} (hA : 0 < A) (l : ℝ) : ∀ n : ℕ,
    aC A l n = √A ^ n * He n (l / √A) / (n ! : ℝ)
  | 0 => by simp [aC_zero, He_zero]
  | 1 => by
    have hs : √A ≠ 0 := (Real.sqrt_pos.2 hA).ne'
    rw [aC_one, He_one]; field_simp; simp
  | n + 2 => by
    have hr := aC_rec A l n
    rw [aC_eq_He hA l (n + 1), aC_eq_He hA l n] at hr
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have e : aC A l (n + 2) = (l * (√A ^ (n + 1) * He (n + 1) (l / √A) / ((n + 1)! : ℝ)) -
        A * (√A ^ n * He n (l / √A) / (n ! : ℝ))) / ((n : ℝ) + 2) :=
      (eq_div_iff hn2).mpr ((mul_comm _ _).trans hr)
    rw [e, He_succ_succ]
    set s := √A with hsdef
    have hs : s ≠ 0 := (Real.sqrt_pos.2 hA).ne'
    have hsq : A = s ^ 2 := (Real.sq_sqrt hA.le).symm
    rw [hsq, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    field_simp
    ring

theorem alM_zero (A l : ℝ) : alM A l 0 = 1 := rfl

theorem alM_succ (A l : ℝ) (n : ℕ) :
    alM A l (n + 1) = alM A l n * (|l| + √(A * ((n : ℝ) + 1))) / ((n : ℝ) + 1) := rfl

theorem alM_nonneg (A l : ℝ) : ∀ n, 0 ≤ alM A l n
  | 0 => by simp [alM_zero]
  | n + 1 => by
    rw [alM_succ]
    have := alM_nonneg A l n
    positivity

theorem abs_aC_le {A : ℝ} (hA : 0 ≤ A) (l : ℝ) : ∀ n, |aC A l n| ≤ alM A l n
  | 0 => by simp [aC_zero, alM_zero]
  | 1 => by
    rw [aC_one, alM_succ, alM_zero]
    have := Real.sqrt_nonneg (A * ((0 : ℕ) + 1 : ℝ))
    simp only [Nat.cast_zero, zero_add, one_mul, div_one]
    have h2 := Real.sqrt_nonneg (A * 1)
    linarith
  | n + 2 => by
    have h1 := abs_aC_le hA l (n + 1)
    have h0 := abs_aC_le hA l n
    have hr := aC_rec A l n
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hnn := alM_nonneg A l n
    have hab : ((n : ℝ) + 2) * |aC A l (n + 2)| ≤ |l| * alM A l (n + 1) + A * alM A l n := by
      have : ((n : ℝ) + 2) * |aC A l (n + 2)| = |l * aC A l (n + 1) - A * aC A l n| := by
        rw [← hr, abs_mul, abs_of_pos hn2]
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hA]
      gcongr
    have hkey : A * alM A l n ≤ alM A l (n + 1) * √(A * (((n + 1 : ℕ) : ℝ) + 1)) := by
      rw [alM_succ]
      have hs1 : √(A * ((n : ℝ) + 1)) * √(A * (((n + 1 : ℕ) : ℝ) + 1)) ≥ A * ((n : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by positivity)]
        have : A * ((n : ℝ) + 1) ≤ √(A * ((n : ℝ) + 1) * (A * (((n + 1 : ℕ) : ℝ) + 1))) := by
          apply Real.le_sqrt_of_sq_le
          push_cast
          have : 0 ≤ A * ((n : ℝ) + 1) := by positivity
          nlinarith
        linarith
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hn1]
      have h3 : 0 ≤ |l| * √(A * (((n + 1 : ℕ) : ℝ) + 1)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hs1.le hnn]
    rw [alM_succ]
    push_cast at hkey ⊢
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1 + 1)]
    have e : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    rw [e] at hkey ⊢
    nlinarith [alM_nonneg A l (n + 1)]

theorem alM_mono {A A' l l' : ℝ} (hA : 0 ≤ A) (hAA : A ≤ A') (hl : |l| ≤ |l'|) : ∀ n,
    alM A l n ≤ alM A' l' n
  | 0 => le_rfl
  | n + 1 => by
    rw [alM_succ, alM_succ]
    have ih := alM_mono hA hAA hl n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    apply div_le_div_of_nonneg_right _ hn1.le
    apply mul_le_mul ih _ (by positivity) (alM_nonneg _ _ _)
    gcongr

theorem alM_scale {T : ℝ} (hT : 0 < T) (A l : ℝ) : ∀ n, alM (T ^ 2 * A) (T * l) n = T ^ n * alM A l n
  | 0 => by simp [alM_zero]
  | n + 1 => by
    rw [alM_succ, alM_succ, alM_scale hT A l n]
    have e1 : |T * l| = T * |l| := by rw [abs_mul, abs_of_pos hT]
    have e2 : √(T ^ 2 * A * ((n : ℝ) + 1)) = T * √(A * ((n : ℝ) + 1)) := by
      rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hT.le]
    rw [e1, e2, pow_succ]
    ring

theorem foldl_append_length {α β : Type*} (f : List α → β → α) (L : List β) :
    ∀ d : List α, (L.foldl (fun d n => d ++ [f d n]) d).length = d.length + L.length := by
  induction L with
  | nil => intro d; simp
  | cons b L ih => intro d; rw [List.foldl_cons, ih]; simp; omega

theorem dQ_length (m : List ℕ) : (dQ m).length = 11 := by
  unfold dQ
  rw [foldl_append_length (fun (d : List ℚ) (n : ℕ) =>
    ((List.range' 2 (n - 1)).map fun (r : ℕ) => (r : ℚ) * (cQ m r * d.getD (n - r) 0)).sum / (n : ℚ))]
  simp

theorem dR_of_gt (m : List ℕ) {r : ℕ} (hr : 10 < r) : dR m r = 0 := by
  unfold dR
  rw [List.getD_eq_default _ _ (by rw [dQ_length]; omega)]
  simp

theorem coeff_PS_eS (m : List ℕ) (l : ℝ) (n : ℕ) :
    coeff n (PS m * eS l) = ∑ r ∈ range 11,
      if 2 * r ≤ n then (-1) ^ r * dR m r * aC (Asum m 1 : ℝ) l (n - 2 * r) else 0 := by
  have e : PS m * eS l = prS m * (gS (Asum m 1 : ℝ) * eS l) := by unfold PS; ring
  rw [e, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply Finset.sum_bij_ne_zero (fun r _ _ => 2 * r)
  · intro r hr hne
    have h2 : 2 * r ≤ n := by by_contra h; exact hne (if_neg h)
    simp; omega
  · intro a _ _ b _ _ h; omega
  · intro i hi hne
    have hev : i % 2 = 0 := by
      by_contra h
      apply hne; simp [coeff_prS, h]
    have hle : i / 2 ≤ 10 := by
      by_contra h
      apply hne; simp only [coeff_prS, if_pos hev]
      rw [dR_of_gt m (by omega)]; simp
    refine ⟨i / 2, by simp; omega, ?_, by omega⟩
    have hin : 2 * (i / 2) ≤ n := by simp at hi; omega
    rw [if_pos hin]
    intro h0
    apply hne
    simp only [coeff_prS, if_pos hev]
    have : i = 2 * (i / 2) := by omega
    rw [this] at h0 ⊢
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at h0 ⊢
    unfold aC at h0
    rw [mul_assoc] at h0 ⊢
    exact h0
  · intro r _ hne
    have h2 : 2 * r ≤ n := by by_contra h; exact hne (if_neg h)
    rw [if_pos h2, coeff_prS]
    have hev : (2 * r) % 2 = 0 := by omega
    rw [if_pos hev, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    unfold aC
    ring

end Rime.Lemmas.Sampler.S
