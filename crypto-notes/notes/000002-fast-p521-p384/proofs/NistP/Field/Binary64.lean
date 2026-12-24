import NistP.Field.Fma
import NistP.Arith.DoubleTheory

/-!
# The rounding of the model against binary64

`NistP.Field.Fma` rounds to 53 bits without a limit on the exponent. The double-precision floating-point numbers of the processor model
(`Isa.F64`: binary64, to nearest even, with subnormal numbers and infinities) round in the same way wherever the
exact result is zero or lies between `2^-1022` and `2^1023` in size.
-/
namespace NistP.Limbs
open Isa NistP.Arith

/-- The value of a finite double. -/
def dblVal (w : W) : ℚ := F64.val w * 2 ^ (-1074 : ℤ)

theorem roundEven_tie {y : ℚ} (h : |(roundEven y : ℚ) - y| = 1 / 2) : roundEven y % 2 = 0 := by
  have h1 : ((y.floor : ℤ) : ℚ) ≤ y := Int.floor_le y
  have h2 : y < (y.floor : ℤ) + 1 := Int.lt_floor_add_one y
  unfold roundEven at *
  simp only at *
  split_ifs at * with a b c
  · rw [abs_of_nonpos (by linarith)] at h; linarith
  · push_cast at h; rw [abs_of_nonneg (by linarith)] at h; linarith
  · exact c
  · omega

theorem roundEven_eq_rneI (v : ℤ) (s : ℕ) : roundEven (v / 2 ^ s) = rneI v s := by
  have hu : (0 : ℚ) < 2 ^ s := by positivity
  obtain ⟨a, b⟩ := rneI_err v s
  have t := rneI_tie v s
  have e := roundEven_err (v / 2 ^ s)
  have t' := roundEven_tie (y := v / 2 ^ s)
  generalize roundEven (v / 2 ^ s) = k at *
  generalize rneI v s = r at *
  have key : |(k : ℚ) - v / 2 ^ s| = |((2 * (v - 2 ^ s * k) : ℤ) : ℚ)| / 2 ^ s / 2 := by
    rw [show (k : ℚ) - v / 2 ^ s = -(((2 * (v - 2 ^ s * k) : ℤ) : ℚ) / 2 ^ s / 2) by push_cast; field_simp; ring,
      abs_neg, abs_div, abs_div, abs_of_pos hu, abs_two]
  rw [key] at e t'
  have e' : |2 * (v - 2 ^ s * k)| ≤ 2 ^ s := by
    have : |((2 * (v - 2 ^ s * k) : ℤ) : ℚ)| ≤ 2 ^ s := by
      rw [div_le_div_iff_of_pos_right (by norm_num), div_le_one hu] at e; exact e
    exact_mod_cast this
  have t'' : |2 * (v - 2 ^ s * k)| = 2 ^ s → k % 2 = 0 := fun h => t' (by
    have : |((2 * (v - 2 ^ s * k) : ℤ) : ℚ)| = 2 ^ s := by exact_mod_cast h
    rw [this, div_self hu.ne'])
  obtain ⟨c, d⟩ := abs_le.1 e'
  have p : (0 : ℤ) < 2 ^ s := by positivity
  generalize (2 : ℤ) ^ s = u at *
  rcases lt_trichotomy k r with h | h | h
  · have : u * (k + 1) ≤ u * r := mul_le_mul_of_nonneg_left h p.le
    have h1 : k + 1 = r := by
      by_contra n
      have : u * (k + 2) ≤ u * r := mul_le_mul_of_nonneg_left (by omega) p.le
      linarith
    have := t'' (by rw [abs_of_nonneg (by linarith)]; linarith)
    have := t (.inr (by linarith))
    omega
  · exact h
  · have : u * (r + 1) ≤ u * k := mul_le_mul_of_nonneg_left h p.le
    have h1 : r + 1 = k := by
      by_contra n
      have : u * (r + 2) ≤ u * k := mul_le_mul_of_nonneg_left (by omega) p.le
      linarith
    have := t'' (by rw [abs_of_nonpos (by linarith)]; linarith)
    have := t (.inl (by linarith))
    omega

theorem rne_int {v : ℤ} {s : ℕ} (h1 : 2 ^ (52 + s) ≤ v.natAbs) (h2 : v.natAbs < 2 ^ (53 + s)) :
    rne v = rneI v s * 2 ^ s := by
  have h0 : (v : ℚ) ≠ 0 := by
    have : 0 < 2 ^ (52 + s) := by positivity
    exact_mod_cast (by omega : v ≠ 0)
  have ab : |(v : ℚ)| = v.natAbs := by rw [Nat.cast_natAbs]; push_cast; rfl
  obtain ⟨a, b⟩ := ilog2_spec h0
  rw [ab] at a b
  have h1' : (2 : ℚ) ^ ((52 + s : ℕ) : ℤ) ≤ v.natAbs := by rw [zpow_natCast]; exact_mod_cast h1
  have h2' : (v.natAbs : ℚ) < 2 ^ ((53 + s : ℕ) : ℤ) := by rw [zpow_natCast]; exact_mod_cast h2
  have c := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).1 (a.trans_lt h2')
  have d := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).1 (h1'.trans_lt b)
  unfold rne
  rw [ite_eq_right h0, show ilog2 v - 52 = (s : ℕ) by omega]
  simp only [zpow_natCast, roundEven_eq_rneI]

theorem round_eq_rne (z : Bool) {v : ℤ} {t : ℕ}
    (h : v = 0 ∨ 2 ^ (52 + t) ≤ v.natAbs ∧ v.natAbs < 2 ^ (2097 + t)) :
    F64.plain (F64.round z v t) = true ∧ dblVal (F64.round z v t) = rne (v * 2 ^ (-(1074 + t) : ℤ)) := by
  rcases h with rfl | ⟨h1, h2⟩
  · have := round_exact z (X := 0) (k := 52) (t := t) (by norm_num) (by norm_num)
    rw [zero_mul] at this
    exact ⟨this.plain le_rfl, by simp [dblVal, this.2, rne]⟩
  have n0 : v.natAbs ≠ 0 := by
    have : 0 < 2 ^ (52 + t) := by positivity
    omega
  have l1 : 52 + t ≤ v.natAbs.log2 := (Nat.le_log2 n0).2 h1
  have l2 : v.natAbs.log2 < 2097 + t := (Nat.log2_lt n0).2 h2
  obtain ⟨s, hs⟩ : ∃ s, v.natAbs.log2 = 52 + s := ⟨v.natAbs.log2 - 52, by omega⟩
  have lo : 2 ^ (52 + s) ≤ v.natAbs := hs ▸ Nat.log2_self_le n0
  have hi : v.natAbs < 2 ^ (53 + s) := by
    have := @Nat.lt_log2_self v.natAbs
    rwa [hs, show 52 + s + 1 = 53 + s by omega] at this
  obtain ⟨s', s1, s2, s3, f, e⟩ := round_spec z v (t := t) hi (by omega) (by omega)
  obtain rfl : s' = s := by
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lo.trans_lt s3)
    omega
  constructor
  · have q : 2 ^ 52 ≤ F64.rne v.natAbs s' := le_rne (by rw [← pow_add]; exact lo)
    have m : F64.mag (F64.round z v t) = F64.rne v.natAbs s' * 2 ^ (s' - t) := by
      have := congrArg Int.natAbs e
      unfold F64.val rneI at this
      rw [Int.natAbs_mul, Int.natAbs_pow] at this
      split_ifs at this <;> simpa using this
    unfold F64.plain
    by_cases e0 : F64.expo (F64.round z v t) = 0
    · unfold F64.mag at m
      rw [ite_eq_left e0] at m
      have : F64.frac (F64.round z v t) < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
      have := Nat.le_mul_of_pos_right (F64.rne v.natAbs s') (Nat.two_pow_pos (s' - t))
      omega
    · simp [f, e0]
  · rw [rne_scale, rne_int lo hi, dblVal, e]
    push_cast
    rw [mul_assoc, mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 2
    omega

/-- Zero, or in the range of normal numbers. -/
def InRange (x : ℚ) : Prop := x = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |x| ∧ |x| < 2 ^ (1023 : ℤ)

theorem round_eq_rne' (z : Bool) {v : ℤ} (h : InRange (v * 2 ^ (-2148 : ℤ))) :
    F64.plain (F64.round z v 1074) = true ∧ dblVal (F64.round z v 1074) = rne (v * 2 ^ (-2148 : ℤ)) := by
  have hu := two_zpow_pos (-2148)
  refine round_eq_rne z (t := 1074) (h.imp (fun h => ?_) fun ⟨h1, h2⟩ => ?_)
  · exact_mod_cast (mul_eq_zero.1 h).resolve_right hu.ne'
  · have ab : |(v : ℚ)| = v.natAbs := by rw [Nat.cast_natAbs]; push_cast; rfl
    have e : ∀ n : ℕ, (2 : ℚ) ^ ((n : ℤ) + -2148) = 2 ^ n * 2 ^ (-2148 : ℤ) := fun n => by
      rw [zpow_add₀ (by norm_num), zpow_natCast]
    rw [abs_mul, abs_of_pos hu, ab] at h1 h2
    rw [show (-1022 : ℤ) = (52 + 1074 : ℕ) + -2148 by norm_num, e] at h1
    rw [show (1023 : ℤ) = (2097 + 1074 : ℕ) + -2148 by norm_num, e] at h2
    generalize 52 + 1074 = m at h1 ⊢
    generalize 2097 + 1074 = n at h2 ⊢
    exact ⟨by exact_mod_cast le_of_mul_le_mul_right h1 hu, by exact_mod_cast lt_of_mul_lt_mul_right h2 hu.le⟩

/-- STATUS: a fused multiply-add of the processor model on finite doubles, whose exact result is zero or between
`2^-1022` and `2^1023` in size, gives zero or a normal number, and its value is that result rounded by `rne`. -/
theorem fma_eq_rne (np nc : Bool) {a b c : W} (ha : F64.expo a ≠ 2047) (hb : F64.expo b ≠ 2047)
    (hc : F64.expo c ≠ 2047) :
    let x := (if np then -1 else 1) * (dblVal a * dblVal b) + (if nc then -1 else 1) * dblVal c
    InRange x → F64.plain (F64.fma np nc a b c) = true ∧ dblVal (F64.fma np nc a b c) = rne x := by
  intro x
  obtain ⟨z, e⟩ := fma_finite (np := np) (nc := nc) ha hb hc
  have hx : x = fmaVal np nc a b c * 2 ^ (-2148 : ℤ) := by
    have e1 : (2 : ℚ) ^ (-2148 : ℤ) = 2 ^ (-1074 : ℤ) * 2 ^ (-1074 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; rfl
    have e2 : (2 : ℚ) ^ 1074 * 2 ^ (-1074 : ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; rfl
    simp only [x, dblVal, fmaVal, e1]
    push_cast
    generalize (2 : ℚ) ^ (-1074 : ℤ) = u at *
    generalize (2 : ℚ) ^ 1074 = U at *
    cases np <;> cases nc <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      first
        | linear_combination (-(F64.val c : ℚ)) * u * e2
        | linear_combination (F64.val c : ℚ) * u * e2
  rw [e, hx]
  exact round_eq_rne' z

/-- The double that the processor model returns for the exact result `x 2^s`. (The exact result of a fused operation is
a multiple of `2^-2148`.) -/
def toDouble (s : ℤ) (x : ℚ) : W := F64.round false ⌊x * 2 ^ s * 2 ^ (2148 : ℤ)⌋ 1074

/-- Its value, read back at the scale of `x`. -/
def binary64 (s : ℤ) (x : ℚ) : ℚ := dblVal (toDouble s x) * 2 ^ (-s)

/-- STATUS: at every scale `2^s` with `-1022 ≤ f + s` and `53 + g + s < 1023`, binary64 to nearest even rounds a multiple of `2^f`
of at most `2^(53+g)` in size as `rne` does, and the result is zero or a normal number. -/
theorem binary64_eq {f g s : ℤ} (h1 : -1022 ≤ f + s) (h2 : 53 + g + s < 1023) {x : ℚ} (hg : Grid f x)
    (hx : |x| ≤ 2 ^ 53 * 2 ^ g) : F64.plain (toDouble s x) = true ∧ binary64 s x = rne x := by
  obtain ⟨k, hk⟩ := hg
  obtain ⟨n, hn⟩ := Int.le.dest (show 0 ≤ f + s + 2148 by omega)
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have e : x * 2 ^ s * 2 ^ (2148 : ℤ) = ((k * 2 ^ n : ℤ) : ℚ) := by
    rw [hk, mul_assoc, mul_assoc, ← zpow_add₀ two, ← zpow_add₀ two, ← add_assoc, ← hn]; simp
  have e' : ((k * 2 ^ n : ℤ) : ℚ) * 2 ^ (-2148 : ℤ) = x * 2 ^ s := by
    rw [← e, mul_assoc, ← zpow_add₀ two]; simp
  have r : InRange (x * 2 ^ s) := by
    by_cases k0 : k = 0
    · left; simp [hk, k0]
    right
    rw [abs_mul, abs_of_pos (two_zpow_pos s)]
    constructor
    · have k1 : (1 : ℚ) ≤ |(k : ℚ)| := by exact_mod_cast Int.one_le_abs k0
      rw [hk, abs_mul, abs_of_pos (two_zpow_pos f), mul_assoc, ← zpow_add₀ two]
      exact (zpow_le_zpow_right₀ (by norm_num) h1).trans (le_mul_of_one_le_left (two_zpow_pos _).le k1)
    · refine (mul_le_mul_of_nonneg_right hx (two_zpow_pos s).le).trans_lt ?_
      rw [← zpow_ofNat, ← zpow_add₀ two, ← zpow_add₀ two]
      exact zpow_lt_zpow_right₀ (by norm_num) h2
  rw [binary64, toDouble, e, Int.floor_intCast, (round_eq_rne' false (e' ▸ r)).2, e', rne_scale, mul_assoc,
    ← zpow_add₀ two]
  exact ⟨(round_eq_rne' false (e' ▸ r)).1, by simp⟩

/-- STATUS: the reduction instruction of the processor model: for a double that is a multiple of `2^(k - 1074)`, `k ≥ 52`, with
`2^-m` at most `2^53` times that step, the result is zero or normal, and its value is the double less the nearest multiple of
`2^-m` (the even one of two). -/
theorem reduce_eq {m k j : ℕ} {a : W} {X : ℤ} (ha : IsF k a X) (hj : k + j + m = 1074) (hj' : j ≤ 53) (hk : 52 ≤ k) :
    F64.plain (F64.reduce m a) = true ∧
      dblVal (F64.reduce m a) = dblVal a - roundEven (dblVal a * 2 ^ m) * 2 ^ (-m : ℤ) := by
  have h := reduce_exact ha hj hj'
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have e : dblVal a * 2 ^ m = X / 2 ^ j := by
    rw [dblVal, ha.2, eq_div_iff (by positivity)]
    push_cast
    rw [mul_assoc, mul_assoc, mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two,
      ← zpow_add₀ two, ← zpow_add₀ two, show (k : ℤ) + (-1074 + (m + j)) = 0 by omega, zpow_zero, mul_one]
  refine ⟨h.plain hk, ?_⟩
  rw [e, roundEven_eq_rneI, dblVal, dblVal, h.2, ha.2, show (-m : ℤ) = j + k + -1074 by omega, zpow_add₀ two,
    zpow_add₀ two, zpow_natCast, zpow_natCast]
  push_cast
  ring

/-- STATUS: on positive normal numbers the reading of words in `NistP.Field.Fma` is that of the processor model. -/
theorem decodeNormal_eq (w : W) (h : F64.neg w = false) (h0 : F64.expo w ≠ 0) : decodeNormal w.toNat = dblVal w := by
  have hw : w.toNat < 2 ^ 63 := by
    by_contra n
    rw [(neg_iff w).2 (by omega)] at h; exact Bool.noConfusion h
  have e : F64.expo w = w.toNat / 2 ^ 52 := by rw [expo_eq]; omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [decodeNormal, dblVal, F64.val, h, F64.mag, ite_eq_right h0, ← e, hn, Nat.shiftLeft_eq, F64.frac]
  simp only [Bool.false_eq_true, ite_false, Nat.succ_sub_one]
  generalize 2 ^ 52 + w.toNat % 2 ^ 52 = m
  rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← zpow_natCast,
    ← zpow_add₀ (by norm_num)]
  congr 2
  omega

/-- Outside the range the two differ: a subnormal result loses bits, and a large one overflows. -/
example : binary64 (-1074) (3 / 2) ≠ rne (3 / 2) ∧ binary64 1024 3 ≠ rne 3 ∧
    binary64 (-96) (2 ^ 53 + 1) = 2 ^ 53 := by decide +kernel

end NistP.Limbs
