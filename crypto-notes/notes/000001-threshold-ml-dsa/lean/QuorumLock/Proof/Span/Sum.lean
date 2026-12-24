import QuorumLock.Proof.Span.CodimLow
/-! # The sum of the bounds at five multipliers -/
open Finset
namespace QuorumLock

def modulus : ℕ := 8380417
def checkOne (r c : ℕ) : Bool := r * (r + 2) ^ 200 * 67 ^ 6 * 2 ^ (249 * r) ≤ r.factorial * (modulus ^ 9) ^ c
def checkTwo (r : ℕ) : Bool := 2 * 2 ^ (249 * r) ≤ r.factorial * (modulus ^ 9) ^ (halfRank r * (6 + halfRank r - r))
theorem ok_small : checkTwo 2 ∧ checkTwo 3 ∧ checkTwo 4 ∧ checkTwo 5 ∧ checkTwo 6 := by decide +kernel
theorem ok_mid : checkOne 7 12 ∧ checkOne 8 13 ∧ checkOne 9 15 := by decide +kernel
theorem ok_large : ∀ r ∈ Finset.Icc 10 201, checkOne r (2 * r - 4) := by decide +kernel

theorem fc_ge : (1 : ℝ) ≤ ((modulus ^ 9 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by decide)

theorem half_pow (k : ℕ) : (2 : ℝ)⁻¹ ^ k = ((2 ^ k : ℕ) : ℝ)⁻¹ := by push_cast; rw [inv_pow]

theorem boundOne_le (r n f g c : ℕ) (hn : n ≤ 200) (hf : f ≤ 66) (hc : c ≤ codim 5 r n g (n - f - g)) (h : checkOne r c) :
    boundOne (modulus ^ 9) 5 r n f g (n - f - g) ≤ r.factorial * (2 : ℝ)⁻¹ ^ (249 * r) := by
  have h' : r * (r + 2) ^ 200 * 67 ^ 6 * 2 ^ (249 * r) ≤ r.factorial * (modulus ^ 9) ^ c := of_decide_eq_true h
  have F1 := fc_ge
  have hpos : (0 : ℝ) < ((modulus ^ 9 : ℕ) : ℝ) := by linarith
  unfold boundOne
  have e1 : ((modulus ^ 9 : ℕ) : ℝ) ^ (-(codim 5 r n g (n - f - g) : ℤ)) ≤ (((modulus ^ 9 : ℕ) : ℝ) ^ c)⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ F1 (by omega)
  have e2 : ((r : ℝ) + 2) ^ n ≤ ((r : ℝ) + 2) ^ 200 := pow_le_pow_right₀ (by linarith [(r.cast_nonneg : (0:ℝ) ≤ r)]) hn
  have e3 : ((f : ℝ) + 1) ^ (5 + 1) ≤ 67 ^ 6 := by
    have : (f : ℝ) + 1 ≤ 67 := by exact_mod_cast (show f + 1 ≤ 67 by omega)
    exact pow_le_pow_left₀ (by positivity) this 6
  have hq : (0 : ℝ) < ((modulus ^ 9 : ℕ) : ℝ) ^ c := pow_pos hpos c
  calc (r : ℝ) * ((r : ℝ) + 2) ^ n * ((f : ℝ) + 1) ^ (5 + 1) * ((modulus ^ 9 : ℕ) : ℝ) ^ (-(codim 5 r n g (n - f - g) : ℤ))
      ≤ (r : ℝ) * ((r : ℝ) + 2) ^ 200 * 67 ^ 6 * (((modulus ^ 9 : ℕ) : ℝ) ^ c)⁻¹ := by gcongr
    _ ≤ r.factorial * (2 : ℝ)⁻¹ ^ (249 * r) := by
        rw [half_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hq (by positivity)]
        exact_mod_cast h'

theorem boundTwo_le (r : ℕ) (hr6 : r ≤ 6) (h : checkTwo r) :
    boundTwo (modulus ^ 9) 5 r ≤ r.factorial * (2 : ℝ)⁻¹ ^ (249 * r) := by
  have h' : 2 * 2 ^ (249 * r) ≤ r.factorial * (modulus ^ 9) ^ (halfRank r * (6 + halfRank r - r)) := of_decide_eq_true h
  have hpos : (0 : ℝ) < ((modulus ^ 9 : ℕ) : ℝ) := by linarith [fc_ge]
  unfold boundTwo
  have ex : -((halfRank r : ℤ) * (((5 : ℕ) : ℤ) + 1 + halfRank r - r)) = -((halfRank r * (6 + halfRank r - r) : ℕ) : ℤ) := by
    push_cast [show r ≤ 6 + halfRank r by omega]; ring
  rw [ex, zpow_neg, zpow_natCast]
  have hq : (0 : ℝ) < ((modulus ^ 9 : ℕ) : ℝ) ^ (halfRank r * (6 + halfRank r - r)) := pow_pos hpos _
  rw [half_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hq (by positivity)]
  exact_mod_cast h'

theorem spanBound_nonneg (r n f g : ℕ) : 0 ≤ spanBound (modulus ^ 9) 5 r n f g (n - f - g) := by
  unfold spanBound boundOne boundTwo; split_ifs
  · exact le_rfl
  · exact le_min (by positivity) (by positivity)

theorem spanBound_le (r n f g : ℕ) (hr : 2 ≤ r) (hn : 3 * f + 1 ≤ n) (hg : g ≤ f) (hn' : n ≤ 200) :
    spanBound (modulus ^ 9) 5 r n f g (n - f - g) ≤ r.factorial * (2 : ℝ)⁻¹ ^ (249 * r) := by
  unfold spanBound
  split_ifs with hbig
  · positivity
  have hr' : r ≤ n - g + 1 := by omega
  obtain ⟨c7, c8, c9, cl⟩ := codim_low r n f g hn hg hn' hr'
  have hf : f ≤ 66 := by omega
  by_cases h6 : r ≤ 6
  · refine (min_le_right _ _).trans (boundTwo_le r h6 ?_)
    obtain ⟨a2, a3, a4, a5, a6⟩ := ok_small
    rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with rfl | rfl | rfl | rfl | rfl
    exacts [a2, a3, a4, a5, a6]
  refine (min_le_left _ _).trans ?_
  by_cases h9 : r ≤ 9
  · obtain ⟨b7, b8, b9⟩ := ok_mid
    interval_cases r
    · exact boundOne_le 7 n f g 12 hn' hf (c7 rfl) b7
    · exact boundOne_le 8 n f g 13 hn' hf (c8 rfl) b8
    · exact boundOne_le 9 n f g 15 hn' hf (c9 rfl) b9
  · exact boundOne_le r n f g (2 * r - 4) hn' hf cl (ok_large r (Finset.mem_Icc.2 ⟨by omega, by omega⟩))

theorem span_sum (Q n f g : ℕ) (hQ : Q ≤ 2 ^ 192) (hn : 3 * f + 1 ≤ n) (hg : g ≤ f) (hn' : n ≤ 200) :
    ∑ r ∈ Finset.Icc 2 Q, (Q.choose r : ℝ) * spanBound (modulus ^ 9) 5 r n f g (n - f - g) ≤
      (2 : ℝ)⁻¹ ^ 112 * ((Q : ℝ) / 2 ^ 192) ^ 2 := by
  set y : ℝ := (2 : ℝ)⁻¹
  have hy0 : 0 ≤ y := by norm_num [y]
  have hy1 : y < 1 := by norm_num [y]
  have h2y : (2 : ℝ) * y = 1 := by norm_num [y]
  have p2 : ∀ k : ℕ, (2 : ℝ) ^ k * y ^ k = 1 := fun k => by rw [← mul_pow, h2y, one_pow]
  have hyi : ∀ k : ℕ, ((2 : ℝ) ^ k)⁻¹ = y ^ k := fun k => by simp [y, inv_pow]
  have hy2 : 2 * y ^ 2 ≤ 1 := by simp only [y]; norm_num
  have hyh : y = 2⁻¹ := rfl
  clear_value y
  set x : ℝ := (Q : ℝ) * y ^ 249
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 2⁻¹ := by
    have : (Q : ℝ) ≤ 2 ^ 192 := by exact_mod_cast hQ
    calc x ≤ 2 ^ 192 * y ^ 249 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = y ^ 57 := by rw [show 249 = 192 + 57 by rfl, pow_add, ← mul_assoc, p2, one_mul]
      _ ≤ y ^ 1 := pow_le_pow_of_le_one hy0 hy1.le (by norm_num)
      _ = 2⁻¹ := by rw [pow_one, hyh]
  have term : ∀ r ∈ Finset.Icc 2 Q, (Q.choose r : ℝ) * spanBound (modulus ^ 9) 5 r n f g (n - f - g) ≤ x ^ r := by
    intro r hr
    have h1 : (Q.choose r : ℝ) ≤ (Q : ℝ) ^ r / r.factorial := Nat.choose_le_pow_div r Q
    have h2 := spanBound_le r n f g (Finset.mem_Icc.1 hr).1 hn hg hn'
    have hf : (0 : ℝ) < r.factorial := by positivity
    calc (Q.choose r : ℝ) * spanBound (modulus ^ 9) 5 r n f g (n - f - g)
        ≤ ((Q : ℝ) ^ r / r.factorial) * (r.factorial * y ^ (249 * r)) :=
          mul_le_mul h1 (by rw [hyh]; exact h2) (spanBound_nonneg _ _ _ _) (by positivity)
      _ = x ^ r := by rw [mul_pow, ← pow_mul, mul_comm 249 r]; field_simp
  refine (Finset.sum_le_sum term).trans ?_
  have ico : Finset.Icc 2 Q = Finset.Ico 2 (Q + 1) := rfl
  rw [ico]
  refine (geom_sum_Ico_le_of_lt_one hx0 (by linarith)).trans ?_
  have h1x : (2 : ℝ)⁻¹ ≤ 1 - x := by linarith
  calc x ^ 2 / (1 - x) ≤ x ^ 2 / 2⁻¹ := div_le_div_of_nonneg_left (by positivity) (by norm_num) h1x
    _ = 2 * x ^ 2 := by rw [div_inv_eq_mul, mul_comm]
    _ ≤ y ^ 112 * ((Q : ℝ) / 2 ^ 192) ^ 2 := by
        have e1 : x ^ 2 = (Q : ℝ) ^ 2 * (y ^ (112 + 192 * 2) * y ^ 2) := by
          rw [mul_pow, ← pow_mul, show 249 * 2 = (112 + 192 * 2) + 2 from rfl, pow_add]
        have e2 : y ^ 112 * ((Q : ℝ) / 2 ^ 192) ^ 2 = (Q : ℝ) ^ 2 * y ^ (112 + 192 * 2) := by
          rw [div_eq_mul_inv, hyi, mul_pow, ← pow_mul, mul_left_comm, ← pow_add]
        rw [e1, e2]
        have hq : 0 ≤ (Q : ℝ) ^ 2 * y ^ (112 + 192 * 2) := mul_nonneg (sq_nonneg _) (pow_nonneg hy0 _)
        have e3 : 2 * ((Q : ℝ) ^ 2 * (y ^ (112 + 192 * 2) * y ^ 2)) = ((Q : ℝ) ^ 2 * y ^ (112 + 192 * 2)) * (2 * y ^ 2) := by
          rw [mul_comm 2, mul_assoc, mul_assoc, mul_comm (y ^ 2) 2]
          exact (mul_assoc _ _ _).symm
        rw [e3]; exact mul_le_of_le_one_right hq hy2

end QuorumLock
