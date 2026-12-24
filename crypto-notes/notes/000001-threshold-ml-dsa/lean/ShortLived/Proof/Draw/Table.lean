import ShortLived.Draw
import Mathlib
/-! # The thresholds of the specification are those of its formula

With `ρ = exp(-25/8192)`, `r(k)` is `ρ` to the power `k²`. Taylor's bound puts `2^192 ρ` between `a0` and `a0 + 3`. Exact
powers of these bound each `r(k)` and `Z`, and the kernel checks that the bounds fix each floor `m_k`. -/
noncomputable section
namespace ShortLived.Draw
open Common Finset

/-- `r(k) = exp(-25 k²/8192)`: the unnormalised mass of a deviation of 12.8. -/
def r (k : ℕ) : ℝ := Real.exp (-(25 * k ^ 2 / 8192))
def Z : ℝ := 1 + 2 * ∑ k ∈ Icc 1 143, r k
/-- `m_k = floor(2^128 r(k)/Z)` and `c_k = m_k + .. + m_143`. -/
def m (k : ℕ) : ℕ := ⌊2 ^ 128 * r k / Z⌋₊
def c (k : ℕ) : ℕ := ∑ j ∈ Icc k 143, m j

def a0 : ℕ := 6257974741446948491833050659338118471717508157729072575664
def lo (k : ℕ) : ℕ := (a0 ^ (k * k) * 2 ^ 192) >>> (192 * (k * k))
def hi (k : ℕ) : ℕ := ((a0 + 3) ^ (k * k) * 2 ^ 192) >>> (192 * (k * k)) + 1
def zlo : ℕ := 201399816865991355832148149474156045695158889125809647860274
def zhi : ℕ := 201399816865991355832148149474156045695158889125809647876378
def mT (k : ℕ) : ℕ := thresholds.getD (k - 1) 0 - thresholds.getD k 0
def fits (k : ℕ) : Bool :=
  thresholds.getD k 0 ≤ thresholds.getD (k - 1) 0 && mT k * zhi ≤ 2 ^ 128 * lo k && 2 ^ 128 * hi k < (mT k + 1) * zlo

theorem zlo_eq : 2 ^ 192 + 2 * ((List.range 143).map fun i => lo (i + 1)).sum = zlo := by decide +kernel
theorem zhi_eq : 2 ^ 192 + 2 * ((List.range 143).map fun i => hi (i + 1)).sum = zhi := by decide +kernel
theorem all_fit : (List.range 143).all (fun i => fits (i + 1)) = true := by decide +kernel
theorem last_zero : thresholds.getD 143 0 = 0 := by decide +kernel

theorem rho_mem :
    (a0 : ℝ) / 2 ^ 192 ≤ Real.exp (-(25 / 8192)) ∧ Real.exp (-(25 / 8192)) ≤ ((a0 + 3 : ℕ) : ℝ) / 2 ^ 192 := by
  have h := Real.exp_bound (x := -(25 / 8192)) (by rw [abs_neg, abs_of_pos] <;> norm_num) (n := 20) (by norm_num)
  rw [abs_neg, abs_of_pos (a := (25 / 8192 : ℝ)) (by norm_num), abs_le] at h
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · refine le_trans ?_ (le_sub_iff_add_le.1 h1)
    norm_num [a0]
  · refine le_trans (sub_le_iff_le_add.1 h2) ?_
    norm_num [a0]

theorem two_pow_pos (n : ℕ) : (0 : ℝ) < 2 ^ n := by positivity

theorem r_eq (k : ℕ) : r k = Real.exp (-(25 / 8192)) ^ (k * k) := by
  rw [r, ← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem lo_le (k : ℕ) : (lo k : ℝ) ≤ 2 ^ 192 * r k := by
  rw [lo, Nat.shiftRight_eq_div_pow, r_eq]
  refine Nat.cast_div_le.trans ?_
  have h := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg a0) (two_pow_pos 192).le) rho_mem.1 (k * k)
  rw [div_pow, ← pow_mul] at h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (two_pow_pos 192).le

theorem le_hi (k : ℕ) : 2 ^ 192 * r k ≤ (hi k : ℝ) := by
  rw [hi, Nat.shiftRight_eq_div_pow, r_eq]
  have h := pow_le_pow_left₀ (Real.exp_pos _).le rho_mem.2 (k * k)
  rw [div_pow, ← pow_mul] at h
  generalize a0 + 3 = a at h ⊢
  have hd : 0 < 2 ^ (192 * (k * k)) := by positivity
  have h2 := Nat.lt_div_mul_add (a := a ^ (k * k) * 2 ^ 192) hd
  have h3 : ((a ^ (k * k) * 2 ^ 192 : ℕ) : ℝ) ≤
      ((a ^ (k * k) * 2 ^ 192 / 2 ^ (192 * (k * k)) + 1 : ℕ) : ℝ) * 2 ^ (192 * (k * k)) := by
    exact_mod_cast (by rw [add_mul, one_mul]; exact h2.le :
      a ^ (k * k) * 2 ^ 192 ≤ (a ^ (k * k) * 2 ^ 192 / 2 ^ (192 * (k * k)) + 1) * 2 ^ (192 * (k * k)))
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h3

theorem sum_shift (f : ℕ → ℕ) :
    ((((List.range 143).map fun i => f (i + 1)).sum : ℕ) : ℝ) = ∑ k ∈ Icc 1 143, (f k : ℝ) := by
  rw [← Nat.cast_sum, show Icc 1 143 = Ico 1 144 from rfl, sum_Ico_eq_sum_range]
  simp only [add_comm 1]
  rfl

theorem z_mem : (zlo : ℝ) ≤ 2 ^ 192 * Z ∧ 2 ^ 192 * Z ≤ (zhi : ℝ) := by
  have e : 2 ^ 192 * Z = 2 ^ 192 + 2 * ∑ k ∈ Icc 1 143, 2 ^ 192 * r k := by
    rw [Z, ← mul_sum]; ring
  rw [e, ← zlo_eq, ← zhi_eq, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, sum_shift, sum_shift]
  have h1 := sum_le_sum fun k (_ : k ∈ Icc 1 143) => lo_le k
  have h2 := sum_le_sum fun k (_ : k ∈ Icc 1 143) => le_hi k
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  constructor <;> linarith

/-- Bounds on S r and S Z fix the floor of T r/Z. -/
theorem floor_eq {S T r Z l u z z' : ℝ} {m : ℕ} (hs : 0 < S) (ht : 0 < T) (hz : 0 < z) (hr : 0 ≤ r) (z1 : z ≤ S * Z)
    (z2 : S * Z ≤ z') (l1 : l ≤ S * r) (l2 : S * r ≤ u) (h1 : m * z' ≤ T * l) (h2 : T * u < (m + 1) * z) :
    ⌊T * r / Z⌋₊ = m := by
  have hZ : 0 < Z := (mul_pos_iff_of_pos_left hs).1 (hz.trans_le z1)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hZ, div_lt_iff₀ hZ]
  constructor
  · refine le_of_mul_le_mul_left ?_ hs
    nlinarith [mul_le_mul_of_nonneg_left z2 hm, mul_le_mul_of_nonneg_left l1 ht.le]
  · refine lt_of_mul_lt_mul_left ?_ hs.le
    nlinarith [mul_le_mul_of_nonneg_left z1 (add_nonneg hm zero_le_one), mul_le_mul_of_nonneg_left l2 ht.le]

theorem m_eq (k : ℕ) (h : fits k = true) : m k = mT k := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  exact floor_eq (two_pow_pos 192) (two_pow_pos 128) (by norm_num [zlo]) (Real.exp_pos _).le z_mem.1 z_mem.2 (lo_le k)
    (le_hi k) (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- The literal thresholds are the formula's. -/
def TableOk : Prop := ∀ k ∈ Icc 1 143, thresholds.getD (k - 1) 0 = c k
theorem tableOk : TableOk := by
  have key : ∀ d k, k + d = 144 → 1 ≤ k → thresholds.getD (k - 1) 0 = c k := by
    intro d
    induction d with
    | zero =>
      intro k hk _
      obtain rfl : k = 144 := hk
      rw [c, Icc_eq_empty (by norm_num), sum_empty]; exact last_zero
    | succ d ih =>
      intro k hk h1
      have hf : fits k = true := by
        have := List.all_eq_true.1 all_fit (k - 1) (List.mem_range.2 (by omega))
        rwa [Nat.sub_add_cancel h1] at this
      have e : Icc k 143 = insert k (Icc (k + 1) 143) := by ext j; simp only [mem_insert, mem_Icc]; omega
      have h2 := ih (k + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel, c] at h2
      rw [c, e, sum_insert (by simp), ← h2, m_eq k hf, mT]
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
      omega
  intro k hk
  rw [mem_Icc] at hk
  exact key (144 - k) k (by omega) hk.1

/-- The first and the last threshold. -/
theorem ends : c 1 = 164838330982350628912836092497894918362 ∧ c 143 = 8379548734 :=
  ⟨(tableOk 1 (by simp)).symm.trans (by decide +kernel), (tableOk 143 (by simp)).symm.trans (by decide +kernel)⟩

/-- The count of thresholds above a number is the count of the formula's. -/
theorem size_eq (u : ℕ) : size u = #{k ∈ Icc 1 143 | u < c k} := by
  have h := tableOk
  rw [size, show ((List.range 143).filter fun i => decide (u < thresholds.getD i 0)).length =
    #{i ∈ range 143 | u < thresholds.getD i 0} from rfl]
  refine Finset.card_bij (fun i _ => i + 1) (fun i hi => ?_) (fun _ _ _ _ h => by omega) (fun k hk => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [← h (i + 1) (by simp; omega)]; simpa using hi.2
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk ⊢
    refine ⟨k - 1, ⟨by omega, ?_⟩, by omega⟩
    rw [h k (by simp; omega)]; exact hk.2
end ShortLived.Draw
