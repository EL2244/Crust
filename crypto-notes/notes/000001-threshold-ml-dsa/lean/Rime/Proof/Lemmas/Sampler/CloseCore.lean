import Rime.Proof.Lemmas.Sampler.Stmt

open scoped BigOperators ENNReal

namespace Rime.Lemmas.Sampler.Close

def psiN (n : ℕ) (r : ℝ) : ℝ := r ^ n - 1 - n * (r - 1)

theorem psiN_succ (n : ℕ) (r : ℝ) : psiN (n + 1) r = r * psiN n r + n * (r - 1) ^ 2 := by
  unfold psiN; push_cast; ring

theorem psiN_le_quad {r : ℝ} (hr : 0 ≤ r) : ∀ n : ℕ,
    psiN (n + 2) r ≤ ((n + 2) * (n + 1) / 2 : ℝ) * (r - 1) ^ 2 * (max 1 r) ^ n
  | 0 => by
    have : psiN 2 r = (r - 1) ^ 2 := by unfold psiN; push_cast; ring
    rw [this]; simp
  | n + 1 => by
    have ih := psiN_le_quad hr n
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, psiN_succ]
    set M := max 1 r with hMdef
    have hM1 : 1 ≤ M := le_max_left _ _
    have hrM : r ≤ M := le_max_right _ _
    have hM0 : 0 ≤ M := by linarith
    have hsq : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
    have hMn : 0 ≤ M ^ n := pow_nonneg hM0 n
    have h1 : r * M ^ n ≤ M ^ (n + 1) := by
      rw [pow_succ]; nlinarith
    have h2 : (1 : ℝ) ≤ M ^ (n + 1) := one_le_pow₀ hM1
    have hc : (0 : ℝ) ≤ (n + 2) * (n + 1) / 2 := by positivity
    calc r * psiN (n + 2) r + ((n + 2 : ℕ) : ℝ) * (r - 1) ^ 2
        ≤ r * (((n + 2) * (n + 1) / 2 : ℝ) * (r - 1) ^ 2 * M ^ n) + ((n + 2 : ℕ) : ℝ) * (r - 1) ^ 2 := by
          gcongr
      _ = ((n + 2) * (n + 1) / 2 : ℝ) * (r - 1) ^ 2 * (r * M ^ n) + ((n + 2 : ℕ) : ℝ) * (r - 1) ^ 2 := by
          ring
      _ ≤ ((n + 2) * (n + 1) / 2 : ℝ) * (r - 1) ^ 2 * M ^ (n + 1)
            + ((n + 2 : ℕ) : ℝ) * (r - 1) ^ 2 * M ^ (n + 1) := by
          have e1 : ((n + 2) * (n + 1) / 2 : ℝ) * (r - 1) ^ 2 * (r * M ^ n)
              ≤ ((n + 2) * (n + 1) / 2 : ℝ) * (r - 1) ^ 2 * M ^ (n + 1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have e2 : ((n + 2 : ℕ) : ℝ) * (r - 1) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) * (r - 1) ^ 2 * M ^ (n + 1) :=
            le_mul_of_one_le_right (by positivity) h2
          linarith
      _ = ((((n + 1 : ℕ) : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1) / 2) * (r - 1) ^ 2 * M ^ (n + 1) := by
          push_cast; ring

theorem psiN_le_lin (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : psiN n r ≤ n * (1 - r) := by
  unfold psiN
  have : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
  nlinarith

theorem sa_eq_sum (N : ℕ) (W : Finset ℤ) (P D : ℤ → ℝ) (hD : ∀ y, 0 < D y) (hP0 : ∀ y, 0 ≤ P y)
    (hPW : ∀ y ∉ W, P y = 0) :
    Sa ((N + 2 : ℕ) : ℝ) P D = ENNReal.ofReal (∑ y ∈ W, D y * (P y / D y) ^ (N + 2)) := by
  unfold Sa
  have hpow : ∀ y, ENNReal.ofReal (P y) ^ (((N + 2 : ℕ) : ℝ)) / ENNReal.ofReal (D y) ^ (((N + 2 : ℕ) : ℝ) - 1)
      = ENNReal.ofReal (D y * (P y / D y) ^ (N + 2)) := by
    intro y
    have h1 : (((N + 2 : ℕ) : ℝ) - 1) = ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, ENNReal.rpow_natCast, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (hP0 y),
      ← ENNReal.ofReal_pow (hD y).le, ← ENNReal.ofReal_div_of_pos (pow_pos (hD y) _)]
    congr 1
    have hd := (hD y).ne'
    rw [div_pow, show N + 2 = (N + 1) + 1 from rfl, pow_succ (D y)]
    field_simp
    ring
  simp_rw [hpow]
  rw [tsum_eq_sum (s := W), ENNReal.ofReal_sum_of_nonneg]
  · intro y _
    have := hD y; have := hP0 y; positivity
  · intro y hy
    rw [hPW y hy]; simp

theorem sum_decomp (a : ℕ) (W : Finset ℤ) (P D : ℤ → ℝ) (hD : ∀ y, 0 < D y)
    (hPs : ∑ y ∈ W, P y = 1) :
    ∑ y ∈ W, D y * (P y / D y) ^ a
      = 1 + ∑ y ∈ W, D y * psiN a (P y / D y) + ((a : ℝ) - 1) * (1 - ∑ y ∈ W, D y) := by
  have key : ∀ y ∈ W, D y * psiN a (P y / D y)
      = D y * (P y / D y) ^ a - D y - a * (P y - D y) := by
    intro y _
    unfold psiN
    have hd := (hD y).ne'
    field_simp
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hPs]
  ring

theorem sa_le (N : ℕ) (W : Finset ℤ) (P D : ℤ → ℝ) (hD : ∀ y, 0 < D y) (hP0 : ∀ y, 0 ≤ P y)
    (hPW : ∀ y ∉ W, P y = 0) (hPs : ∑ y ∈ W, P y = 1)
    (ψ : ℤ → ℝ) (hψ : ∀ y ∈ W, D y * psiN (N + 2) (P y / D y) ≤ ψ y)
    (τ : ℝ) (hτ : 1 - ∑ y ∈ W, D y ≤ τ) (ε : ℝ) (hε : ∑ y ∈ W, ψ y + (N + 1) * τ ≤ (N + 1) * ε) :
    Sa ((N + 2 : ℕ) : ℝ) P D ≤ ENNReal.ofReal (Real.exp ((((N + 2 : ℕ) : ℝ) - 1) * ε)) := by
  rw [sa_eq_sum N W P D hD hP0 hPW, sum_decomp (N + 2) W P D hD hPs]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ∑ y ∈ W, D y * psiN (N + 2) (P y / D y) ≤ ∑ y ∈ W, ψ y := Finset.sum_le_sum hψ
  have h2 : (((N + 2 : ℕ) : ℝ) - 1) = (N + 1 : ℝ) := by push_cast; ring
  rw [h2]
  have h3 : (N + 1 : ℝ) * (1 - ∑ y ∈ W, D y) ≤ (N + 1) * τ := by
    apply mul_le_mul_of_nonneg_left hτ; positivity
  have h4 := Real.add_one_le_exp ((N + 1 : ℝ) * ε)
  linarith

end Rime.Lemmas.Sampler.Close
