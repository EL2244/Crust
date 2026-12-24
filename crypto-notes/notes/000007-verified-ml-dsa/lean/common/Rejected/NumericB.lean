import Rejected.NumericA
import Rejected.Ntt
open Finset Real
namespace Rejected
namespace Numeric

/-- An upper bound on 2^(N+16) times the term r, from bounds A / 2^1024 on S_a and B / 2^1024 on S_b. -/
def term (k l N r A B : ℕ) : ℕ :=
  Nat.descFactorial 256 r / Nat.factorial r * (A ^ k - (2 ^ 1024) ^ k) * B ^ l * 2 ^ (N + 16)
    / ((2 ^ 1024) ^ k * ((2 ^ 1024) * 8380417 ^ r) ^ l) + 1

theorem term_le (k l N r A B : ℕ) :
    (Nat.choose 256 r : ℝ) * ((((A : ℝ) / 2 ^ 1024) ^ k - 1) * ((B : ℝ) / 2 ^ 1024 / (q : ℝ) ^ r) ^ l)
      ≤ (term k l N r A B : ℝ) / 2 ^ (N + 16) := by
  have hq : ((q : ℕ) : ℝ) = 8380417 := by rw [q_val]; norm_num
  have hM : (0 : ℝ) < 2 ^ (N + 16) := by positivity
  rw [le_div_iff₀ hM, hq]
  unfold term
  refine le_trans ?_ (ceil_div _ _ (by positivity))
  rw [← Nat.choose_eq_descFactorial_div_factorial]
  have hs : (A : ℝ) ^ k - ((2 : ℝ) ^ 1024) ^ k ≤ ((A ^ k - (2 ^ 1024) ^ k : ℕ) : ℝ) := by
    have h : A ^ k ≤ (A ^ k - (2 ^ 1024) ^ k) + (2 ^ 1024) ^ k := by
      generalize A ^ k = x; generalize (2 ^ 1024) ^ k = y; omega
    have h' : ((A ^ k : ℕ) : ℝ) ≤ (((A ^ k - (2 ^ 1024) ^ k) + (2 ^ 1024) ^ k : ℕ) : ℝ) := Nat.cast_le.2 h
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h'
    exact sub_le_iff_le_add.2 h'
  generalize A ^ k - (2 ^ 1024) ^ k = d at hs ⊢
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hK : (0 : ℝ) < 2 ^ 1024 := by positivity
  have hQ : (0 : ℝ) < 8380417 ^ r := by positivity
  generalize (2 : ℝ) ^ 1024 = K at hs hK ⊢
  generalize (8380417 : ℝ) ^ r = Q at hQ ⊢
  generalize (2 : ℝ) ^ (N + 16) = M at hM ⊢
  have e1 : ((A : ℝ) / K) ^ k - 1 = ((A : ℝ) ^ k - K ^ k) / K ^ k := by
    rw [div_pow, sub_div, div_self (pow_pos hK k).ne']
  rw [e1, div_div, div_pow]
  have h1 : ((A : ℝ) ^ k - K ^ k) / K ^ k ≤ (d : ℝ) / K ^ k := div_le_div_of_nonneg_right hs (pow_pos hK k).le
  have hKQ : 0 < (K * Q) ^ l := pow_pos (mul_pos hK hQ) l
  have h2 : (0 : ℝ) ≤ (B : ℝ) ^ l / (K * Q) ^ l := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hKQ.le
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2)
    (Nat.cast_nonneg (α := ℝ) (Nat.choose 256 r))) hM.le
  refine le_trans h3 (le_of_eq ?_)
  have hKk := pow_pos hK k
  generalize K ^ k = Kk at hKk ⊢
  generalize (K * Q) ^ l = Ql at hKQ ⊢
  field_simp

end Numeric
end Rejected
