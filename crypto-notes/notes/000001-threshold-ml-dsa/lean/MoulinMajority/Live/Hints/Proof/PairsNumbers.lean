import MoulinMajority.Live.Hints.Proof.PairsDigit
import MoulinMajority.Live.Hints.Proof.PairsNumbersChk
/-! # The correlation of two places, in numbers -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical Shared.Games Corr
open scoped BigOperators
set_option exponentiation.threshold 2000
attribute [local irreducible] Corr.powers Corr.heights Corr.field Corr.sumTo

theorem Corr.sum_val (f : ℕ → ℝ) : ∑ r : ZMod 1024, f r.val = ∑ k ∈ range 1024, f k :=
  sum_nbij' (fun r => r.val) (fun k => (k : ZMod 1024)) (fun r _ => mem_range.2 (ZMod.val_lt r)) (fun _ _ => mem_univ _)
    (fun r _ => ZMod.natCast_zmod_val r) (fun _ hk => ZMod.val_natCast_of_lt (mem_range.1 hk)) fun _ _ => rfl
theorem Corr.dn_eq (r : ZMod 1024) : dn r = depth r.val ^ 2 / 16 ∧ depth r.val < 123 := by
  have := ZMod.val_lt r
  refine ⟨?_, by unfold depth; omega⟩
  have e : (|(r.val : ℤ) - 512| - 390).toNat = depth r.val := by
    unfold depth
    rcases abs_cases ((r.val : ℤ) - 512) with h | h <;> omega
  rw [dn, ψ, e]
theorem Corr.power_near {a : ℕ} (h : a < 123) : ((field powers a - 1 : ℕ) : ℝ) / 2 ^ 32 ≤ ratio ^ (a ^ 2 / 16) ∧
    ratio ^ (a ^ 2 / 16) ≤ (field powers a : ℝ) / 2 ^ 32 := by
  have := allTo_sound powers_ok a h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  generalize a ^ 2 / 16 = j at this ⊢
  have h1 : ((2 ^ 32 * 1349 ^ j : ℕ) : ℝ) ≤ (field powers a * 1350 ^ j : ℕ) := Nat.cast_le.2 this.1
  have h2 : (((field powers a - 1) * 1350 ^ j : ℕ) : ℝ) ≤ (2 ^ 32 * 1349 ^ j : ℕ) := Nat.cast_le.2 this.2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at h1 h2
  rw [ratio, div_pow, div_le_div_iff₀ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  exact ⟨by linarith, by linarith⟩
theorem Corr.v_near (r : ZMod 1024) : ((vAt r.val - 1 : ℕ) : ℝ) / 2 ^ 32 ≤ ratio ^ dn r ∧ ratio ^ dn r ≤ (vAt r.val : ℝ) / 2 ^ 32 := by
  rw [(dn_eq r).1]; exact power_near (dn_eq r).2
/-- The bound on the correlation. -/
def Corr.height (D : ZMod 1024) : ℝ := hAt D.val / 2 ^ 40
theorem Corr.height_top (D : ZMod 1024) : height D ≤ 1016176850856 / 2 ^ 40 := by
  have := allTo_sound top_ok D.val (ZMod.val_lt D)
  rw [Nat.ble_eq] at this
  exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
theorem Corr.height_nonneg (D : ZMod 1024) : 0 ≤ height D := by unfold height; positivity
theorem Corr.height_pow (D : ZMod 1024) (p : ℕ) : height D ^ p ≤ 1 :=
  pow_le_one₀ (height_nonneg D) ((height_top D).trans (by norm_num))
theorem Corr.ratio_pos : 0 < ratio := by norm_num [ratio]
theorem Corr.upper (D : ZMod 1024) : (8184 * ∑ r, ratio ^ dn r * ratio ^ dn (r + D) + 1) / q ≤ height D := by
  have := heights_ok (ZMod.val_lt D)
  have h : ((((8184 * ∑ r ∈ range 1024, vAt r * vAt ((r + D.val) % 1024) + 2 ^ 64) * 2 ^ 40 : ℕ)) : ℝ) ≤ (hAt D.val * (8380417 * 2 ^ 64) : ℕ) :=
    Nat.cast_le.2 this
  have s : ∑ r, ratio ^ dn r * ratio ^ dn (r + D) ≤ ((∑ r ∈ range 1024, vAt r * vAt ((r + D.val) % 1024) : ℕ) : ℝ) / 2 ^ 64 := by
    rw [Nat.cast_sum, ← sum_val fun k => ((vAt k * vAt ((k + D.val) % 1024) : ℕ) : ℝ), sum_div]
    refine sum_le_sum fun r _ => (mul_le_mul (v_near r).2 (v_near (r + D)).2 (pow_pos ratio_pos _).le (by positivity)).trans_eq ?_
    rw [ZMod.val_add, Nat.cast_mul]; ring
  generalize (∑ r ∈ range 1024, vAt r * vAt ((r + D.val) % 1024)) = S at h s
  rw [height, show (q : ℝ) = 8380417 by norm_num [q], div_le_div_iff₀ (by norm_num) (by norm_num)]
  push_cast at h
  norm_num at h s ⊢
  linarith
theorem Corr.lower (D : ZMod 1024) : 0.51 * height D ≤ 8184 / q * ratio ^ 930 * ∑ r, ratio ^ dn r := by
  have h : ((51 * 1016176850856 * 8380417 * 2 ^ 64 : ℕ) : ℝ) ≤ (100 * 2 ^ 40 * 8184 * (field powers 122 - 1) * sumTo (fun r => vAt r - 1) 1024 : ℕ) :=
    Nat.cast_le.2 low_ok
  have a := (power_near (a := 122) (by norm_num)).1
  rw [show 122 ^ 2 / 16 = 930 by norm_num] at a
  have s : ((sumTo (fun r => vAt r - 1) 1024 : ℕ) : ℝ) / 2 ^ 32 ≤ ∑ r, ratio ^ dn r := by
    rw [sumTo_eq, Nat.cast_sum, ← sum_val fun k => ((vAt k - 1 : ℕ) : ℝ), sum_div]
    exact sum_le_sum fun r _ => (v_near r).1
  have m := mul_le_mul a s (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (pow_pos ratio_pos _).le
  have t := height_top D
  generalize field powers 122 - 1 = x at h m
  generalize sumTo (fun r => vAt r - 1) 1024 = y at h m
  rw [mul_assoc, show (q : ℝ) = 8380417 by norm_num [q]]
  generalize ratio ^ 930 * ∑ r, ratio ^ dn r = w at m ⊢
  rw [Nat.cast_mul _ y, Nat.cast_mul _ x, mul_assoc _ (x : ℝ)] at h
  rw [div_mul_div_comm] at m
  generalize (x : ℝ) * y = u at h m
  norm_num at h m t ⊢
  linarith
theorem Corr.finish {S p a b : ℕ} {T : ℝ} (hT : T = (S : ℝ) / (2 ^ 40) ^ p) (hb : 0 < b)
    (h : (8184 * S + (2 ^ 40) ^ p) * b ≤ a * 8380417 * (2 ^ 40) ^ p) : (8184 * T + 1) / q ≤ (a : ℝ) / b := by
  have h' : (((8184 * S + (2 ^ 40) ^ p) * b : ℕ) : ℝ) ≤ (a * 8380417 * (2 ^ 40) ^ p : ℕ) := Nat.cast_le.2 h
  have b0 : (0 : ℝ) < b := Nat.cast_pos.2 hb
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h'
  have P : (0 : ℝ) < (2 ^ 40) ^ p := by positivity
  rw [hT, show (q : ℝ) = 8380417 by norm_num [q], div_le_div_iff₀ (by norm_num) b0]
  generalize ((2 : ℝ) ^ 40) ^ p = X at h' P ⊢
  refine le_of_mul_le_mul_right ?_ P
  have : (8184 * (S / X) + 1) * b * X = (8184 * S + X) * b := by field_simp
  linarith
theorem Corr.whole (c : ZMod 1024) : 𝔼 x : Fq, height (dig x + c) ^ (2 * 20) ≤ 0.15972 ^ 2 := by
  refine (digitLaw (fun r => height (r + c) ^ (2 * 20)) 1 fun r => height_pow _ _).trans ?_
  refine (finish (S := sumTo (fun D => hAt D ^ 40) 1024) (p := 40) (a := 15972 ^ 2) (b := 10 ^ 10) ?_ (by norm_num) ?_).trans_eq (by norm_num)
  · have sh : ∑ r, height (r + c) ^ (2 * 20) = ∑ r, height r ^ (2 * 20) := Equiv.sum_comp (Equiv.addRight c) fun r => height r ^ (2 * 20)
    rw [sh, sumTo_eq, Nat.cast_sum, ← sum_val fun k => ((hAt k ^ 40 : ℕ) : ℝ), sum_div]
    exact sum_congr rfl fun r _ => by rw [height, div_pow, Nat.cast_pow]
  · rw [← pow_mul, show 40 * 40 = 1600 by norm_num]; exact all_ok
theorem Corr.half (c : ZMod 1024) : 𝔼 x : Fq, height (2 * dig x + c) ^ 20 ≤ 0.15972 := by
  refine (digitLaw (fun r => height (2 * r + c) ^ 20) 1 fun r => height_pow _ _).trans ?_
  have split : c = 2 * ((c.val / 2 : ℕ) : ZMod 1024) + ((c.val % 2 : ℕ) : ZMod 1024) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.div_add_mod c.val 2]
    push_cast; rfl
  have e : ∑ r : ZMod 1024, height (2 * r + c) ^ 20 = ((sumTo (fun r => hAt ((2 * r + c.val % 2) % 1024) ^ 20) 1024 : ℕ) : ℝ) / (2 ^ 40) ^ 20 := by
    rw [sumTo_eq, Nat.cast_sum, ← sum_val fun k => ((hAt ((2 * k + c.val % 2) % 1024) ^ 20 : ℕ) : ℝ), sum_div,
      ← Equiv.sum_comp (Equiv.addRight ((c.val / 2 : ℕ) : ZMod 1024))
        fun r : ZMod 1024 => ((hAt ((2 * r.val + c.val % 2) % 1024) ^ 20 : ℕ) : ℝ) / (2 ^ 40) ^ 20]
    refine sum_congr rfl fun r _ => ?_
    have v : (2 * r + c).val = (2 * (r + ((c.val / 2 : ℕ) : ZMod 1024)).val + c.val % 2) % 1024 := by
      rw [← ZMod.val_natCast (n := 1024)]
      refine congrArg ZMod.val ?_
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, mul_add, add_assoc, ← split]
    rw [height, div_pow, Nat.cast_pow, v, Equiv.coe_addRight]
  refine (finish (p := 20) (a := 15972) (b := 10 ^ 5) e (by norm_num) ?_).trans_eq (by norm_num)
  rw [← pow_mul, show 40 * 20 = 800 by norm_num]
  rcases Nat.mod_two_eq_zero_or_one c.val with h | h <;> rw [h]
  exacts [even_ok, odd_ok]
theorem correlation : Correlation 0.15972 := ⟨Corr.height, Corr.upper, Corr.lower, Corr.whole, Corr.half⟩
end MoulinMajority.Live.Hints
