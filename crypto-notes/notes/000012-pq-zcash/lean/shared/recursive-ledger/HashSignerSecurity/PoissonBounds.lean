import HashSignerSecurity.CoverLemma
/-! Poisson-type bounds on binomial means, and tools for the digits. -/
open Finset BigOperators
namespace HashSigs.Cover
theorem tail_le (lam : ℝ) (h0 : 0 ≤ lam) (G : ℕ) (hG : 2 * lam ≤ G + 1) (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ g, w g ≤ lam ^ g / g.factorial) :
    ∑ g ∈ range (G + n), w g ≤ ∑ g ∈ range G, w g + 2 * lam ^ G / G.factorial
      - 2 * lam ^ (G + n) / (G + n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.sum_range_succ, Nat.factorial_succ, pow_succ]
    have h1 := hw (G + n)
    have hf : (0 : ℝ) < (G + n).factorial := by positivity
    have h2 : 2 * (lam ^ (G + n) * lam) / (((G + n + 1) * (G + n).factorial : ℕ) : ℝ) ≤
        lam ^ (G + n) / (G + n).factorial := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hf]
      have : 0 ≤ lam ^ (G + n) * (G + n).factorial := by positivity
      have hn : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have e : 2 * lam ^ (G + n) / (G + n).factorial = 2 * (lam ^ (G + n) / (G + n).factorial) := by ring
    linarith

theorem bin_le (Q G : ℕ) (p lam c : ℝ) (φ : ℕ → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : Q * p = lam)
    (hG : G ≤ Q) (hG2 : 2 * lam ≤ G + 1) (hc : Real.exp (G * p - lam) ≤ c)
    (h0 : ∀ g, 0 ≤ φ g) (h1 : ∀ g, φ g ≤ 1) :
    bin Q p φ ≤ c * ∑ g ∈ range G, lam ^ g / g.factorial * φ g + 2 * lam ^ G / G.factorial := by
  have hl0 : 0 ≤ lam := by rw [← hl]; positivity
  have hq : 0 ≤ 1 - p := by linarith
  have hw : ∀ g, (Q.choose g : ℝ) * p ^ g ≤ lam ^ g / g.factorial := by
    intro g
    rw [← hl, mul_pow, mul_div_right_comm]
    have := Nat.choose_le_pow_div (α := ℝ) g Q
    gcongr
  obtain ⟨n, hn⟩ : ∃ n, Q + 1 = G + n := ⟨Q + 1 - G, by omega⟩
  have := tail_le lam hl0 G hG2 (fun g => (Q.choose g : ℝ) * p ^ g * (1 - p) ^ (Q - g) * φ g) n (by
    intro g
    have a : (1 - p) ^ (Q - g) ≤ 1 := pow_le_one₀ hq (by linarith)
    have := h0 g
    calc _ ≤ lam ^ g / g.factorial * 1 * 1 := by gcongr; exacts [hw g, h1 g]
      _ = _ := by ring)
  have hh : ∑ g ∈ range G, (Q.choose g : ℝ) * p ^ g * (1 - p) ^ (Q - g) * φ g ≤
      c * ∑ g ∈ range G, lam ^ g / g.factorial * φ g := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hg := mem_range.1 hg
    have a : (1 - p) ^ (Q - g) ≤ c := by
      calc _ ≤ (1 - p) ^ (Q - G) := pow_le_pow_of_le_one hq (by linarith) (by omega)
        _ ≤ Real.exp (-p) ^ (Q - G) := by gcongr; linarith [Real.add_one_le_exp (-p)]
        _ = Real.exp (G * p - lam) := by
          rw [← Real.exp_nat_mul, Nat.cast_sub hG, ← hl]; congr 1; ring
        _ ≤ c := hc
    have := h0 g
    calc _ ≤ lam ^ g / g.factorial * c * φ g := by gcongr; exact hw g
      _ = _ := by ring
  have hz : 0 ≤ 2 * lam ^ (G + n) / (G + n).factorial := by positivity
  rw [bin, hn]; linarith

theorem le_bin (Q G : ℕ) (p lo c : ℝ) (φ : ℕ → ℝ) (hp : 0 ≤ p) (hp1 : p < 1) (hlo : 0 ≤ lo)
    (hl : lo ≤ (Q - G) * p) (hG : G ≤ Q) (hc0 : 0 ≤ c) (hc : c ≤ Real.exp (-(Q * (p / (1 - p)))))
    (h0 : ∀ g, 0 ≤ φ g) :
    c * ∑ g ∈ range G, lo ^ g / g.factorial * φ g ≤ bin Q p φ := by
  have hq : 0 < 1 - p := by linarith
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ_of_le hG))
    fun g _ _ => by have := h0 g; positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  have hg := mem_range.1 hg
  have a : c ≤ (1 - p) ^ (Q - g) := by
    calc c ≤ Real.exp (-(p / (1 - p))) ^ Q := by rw [← Real.exp_nat_mul]; simpa using hc
      _ ≤ (1 - p) ^ Q := by
        gcongr
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hq]
        refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
        field_simp; ring
      _ ≤ _ := pow_le_pow_of_le_one hq.le (by linarith) (by omega)
  have b : lo ^ g / g.factorial ≤ (Q.choose g : ℝ) * p ^ g := by
    have h1 := Nat.pow_le_choose (α := ℝ) g Q
    have h2 : lo ≤ ((Q + 1 - g : ℕ) : ℝ) * p := by
      refine hl.trans ?_
      rw [← Nat.cast_sub hG]; gcongr; omega
    calc _ ≤ (((Q + 1 - g : ℕ) : ℝ) * p) ^ g / g.factorial := by gcongr
      _ = ((Q + 1 - g : ℕ) : ℝ) ^ g / g.factorial * p ^ g := by ring
      _ ≤ _ := by gcongr
  have := h0 g
  calc _ = lo ^ g / g.factorial * c * φ g := by ring
    _ ≤ _ := by gcongr

theorem le_two_rpow (r : ℝ) (a b : ℕ) (hb : b ≠ 0) (h : r ^ b * 2 ^ a ≤ 1) :
    r ≤ (2 : ℝ) ^ (-((a : ℝ) / b)) := by
  refine le_of_pow_le_pow_left₀ hb (by positivity) ?_
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num), neg_mul,
    div_mul_cancel₀ _ (by exact_mod_cast hb), Real.rpow_neg (by norm_num), Real.rpow_natCast,
    ← one_div, le_div_iff₀ (by positivity)]
  exact h

theorem two_rpow_le (r : ℝ) (hr : 0 ≤ r) (a b : ℕ) (hb : b ≠ 0) (h : 1 ≤ r ^ b * 2 ^ a) :
    (2 : ℝ) ^ (-((a : ℝ) / b)) ≤ r := by
  refine le_of_pow_le_pow_left₀ hb hr ?_
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num), neg_mul,
    div_mul_cancel₀ _ (by exact_mod_cast hb), Real.rpow_neg (by norm_num), Real.rpow_natCast,
    ← one_div, div_le_iff₀ (by positivity)]
  exact h

theorem e1_mem (g : ℕ) : 0 ≤ e1 256 g ∧ e1 256 g ≤ 1 := by
  have a : ((1 : ℝ) - 1 / 256) ^ g ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have b : 0 ≤ ((1 : ℝ) - 1 / 256) ^ g := by positivity
  unfold e1; constructor <;> linarith

theorem e2_mem (g : ℕ) : 0 ≤ e2 256 g ∧ e2 256 g ≤ 1 := by
  have a : ((1 : ℝ) - 2 / 256) ^ g ≤ (1 - 1 / 256) ^ g := by gcongr <;> norm_num
  have b : 0 ≤ ((1 : ℝ) - 1 / 256) ^ g := by positivity
  refine ⟨?_, by unfold e2; linarith⟩
  have := add_pow_le (a := (1 : ℝ)) (b := 1 - 2 / 256) (by norm_num) (by norm_num) g
  have e : ((1 : ℝ) + (1 - 2 / 256)) = 2 * (1 - 1 / 256) := by norm_num
  rw [e, mul_pow, one_pow] at this
  unfold e2
  rcases g with _ | g
  · norm_num
  · rw [Nat.add_sub_cancel, pow_succ (2 : ℝ), mul_assoc] at this
    have := le_of_mul_le_mul_left this (by positivity)
    linarith

/-- Rational head sums. -/
def s1 (lam : ℚ) (k G : ℕ) : ℚ := ∑ g ∈ range G, lam ^ g / g.factorial * (1 - (1 - 1 / 256) ^ g) ^ k
def s2 (k G : ℕ) : ℚ := ∑ g ∈ range G, 1 ^ g / g.factorial * ((1 - (1 - 1 / 256) ^ g) / 256 +
  (1 - 1 / 256) * (1 - 2 * (1 - 1 / 256) ^ g + (1 - 2 / 256) ^ g)) ^ k

theorem exp_le (m : ℕ) (s : ℝ) (h0 : 0 ≤ s) (hs : s ≤ 1 / 10 ^ 9) :
    Real.exp (s - m) ≤ (1 + 2 / 10 ^ 9) * (36788 / 100000) ^ m := by
  have a : Real.exp s ≤ 1 + 2 / 10 ^ 9 := by
    have := Real.abs_exp_sub_one_le (x := s) (by rw [abs_of_nonneg h0]; linarith)
    rw [abs_of_nonneg h0] at this
    linarith [(abs_le.1 this).2]
  have b : Real.exp (-1) ≤ 36788 / 100000 := by linarith [Real.exp_neg_one_lt_d9]
  rw [sub_eq_add_neg, Real.exp_add, show -(m : ℝ) = m * (-1) by ring, Real.exp_nat_mul]
  gcongr

/-- Upper bound on X at Q = m 2^64 from one rational check. -/
theorem X1_le (m k G : ℕ) (hm : 1 ≤ m) (hG : G ≤ 1000) (hG2 : 2 * m ≤ G) (r : ℚ)
    (h : (1 + 2 / 10 ^ 9) * (36788 / 100000) ^ m * s1 m k G + 2 * m ^ G / G.factorial ≤ r) :
    X1 (m * 2 ^ 64) (1 / 2 ^ 64) 256 k ≤ r := by
  have hG' : (G : ℝ) ≤ 1000 := by exact_mod_cast hG
  have hG3 : 2 * (m : ℝ) ≤ G := by exact_mod_cast hG2
  refine (bin_le _ G _ m _ _ (by positivity) (by norm_num) (by push_cast; ring) (by omega)
    (by linarith) (exp_le m _ (by positivity) (by linarith))
    (fun g => pow_nonneg (e1_mem g).1 _) (fun g => pow_le_one₀ (e1_mem g).1 (e1_mem g).2)).trans ?_
  have := (Rat.cast_le (K := ℝ)).2 h
  simp only [s1] at this
  push_cast at this
  simpa only [e1] using this

theorem X2_le (k : ℕ) (r : ℚ)
    (h : (1 + 2 / 10 ^ 9) * (36788 / 100000) ^ 1 * s2 k 70 + 2 * 1 ^ 70 / (70 : ℕ).factorial ≤ r) :
    X2 (2 ^ 64) (1 / 2 ^ 64) 256 k ≤ r := by
  have m0 : ∀ g, 0 ≤ e1 256 g / 256 + (1 - 1 / 256) * e2 256 g := fun g => by
    linarith [(e1_mem g).1, (e2_mem g).1]
  refine (bin_le _ 70 _ (1 : ℕ) _ _ (by positivity) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (exp_le 1 _ (by positivity) (by norm_num))
    (fun g => pow_nonneg (m0 g) _)
    (fun g => pow_le_one₀ (m0 g) (by linarith [(e1_mem g).2, (e2_mem g).2]))).trans ?_
  have := (Rat.cast_le (K := ℝ)).2 h
  simp only [s2] at this
  push_cast at this
  simpa only [e1, e2, Nat.cast_one] using this
end HashSigs.Cover
