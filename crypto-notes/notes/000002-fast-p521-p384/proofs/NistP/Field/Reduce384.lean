import NistP.Field.Fold
import NistP.Spec.Params

/-!
# Reduction modulo `p = 2^384 - delta`, `delta = 2^128 + 2^96 - 2^32 + 1`

Plain residues: what stands above `2^384` is multiplied by `delta`, by shifts and additions
(J. Solinas, Generalized Mersenne numbers, 1999; the ten terms are those of SP 800-186, G.1.3; two folds on
64-bit words with one shift are in Nettle, `ecc-secp384r1.c`).
-/
set_option exponentiation.threshold 1200

namespace NistP.Limbs

local notation "p384" => params384.p

theorem params384_p_delta : p384 = 2 ^ 384 - delta384 := by decide +kernel
theorem p384_add_delta : p384 + delta384 = 2 ^ 384 := by decide +kernel
theorem delta384_lt : delta384 < 2 ^ 129 := by decide +kernel

/-! ## Six words of 64 bits: values -/

theorem fold384hi_modEq (x : ℕ) : fold384hi x ≡ x [MOD p384] := fold_modEq (by decide +kernel) x
theorem fold384lo_modEq (x : ℕ) : fold384lo x ≡ x [MOD p384] := fold_modEq (by decide +kernel) x

/-- STATUS: P-384: a twelve-word number folded at word 6 twice (nine words, then six and a carry)
is below 2p. -/
theorem fold384lo_twice {x : ℕ} (h : x < 2 ^ 768) :
    fold384lo x < 2 ^ 384 + 2 ^ 513 ∧ fold384lo (fold384lo x) < 2 ^ 384 + 2 ^ 258 ∧
      fold384lo (fold384lo x) < 2 * p384 := by
  have h1 := fold_le 384 delta384 h.le
  have h2 := fold_le 384 delta384 h1
  exact ⟨h1.trans_lt (by decide +kernel), h2.trans_lt (by decide +kernel),
    h2.trans_lt (by decide +kernel)⟩

theorem le_fold {k c x d : ℕ} (hd : d ≤ x) (hc : d ≤ c) : d ≤ fold k c x := by
  rcases lt_or_ge x (2 ^ k) with h | h
  · rwa [fold_of_lt h]
  · have : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
    have := Nat.mul_le_mul_left c this
    unfold fold; omega

/-- STATUS: P-384: three words at a time. For x below 2^800 the folds of words 9 and up and then
of words 6 and up, with k 2^384 (k a word) added between them, leave a number congruent to
x + k 2^384 and below 2^384 + 2^322. -/
theorem fold384_spec {x k : ℕ} (hx : x < 2 ^ 800) (hk : k < 2 ^ 64) :
    fold384 x k ≡ x + 2 ^ 384 * k [MOD p384] ∧ fold384 x k < 2 ^ 384 + 2 ^ 322 ∧
      (delta384 ≤ x + 2 ^ 384 * k → delta384 ≤ fold384 x k) := by
  refine ⟨(fold384lo_modEq _).trans ((fold384hi_modEq x).add_right _), ?_, fun h => ?_⟩
  · have h1 : fold384hi x + 2 ^ 384 * k
        ≤ foldBound 576 (2 ^ 192 * delta384) (2 ^ 800) + 2 ^ 384 * 2 ^ 64 :=
      Nat.add_le_add (fold_le _ _ hx.le) (Nat.mul_le_mul_left _ hk.le)
    exact (fold_le _ _ h1).trans_lt (by decide +kernel)
  · refine le_fold ?_ le_rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact (le_fold (k := 576) (c := 2 ^ 192 * delta384) (x := x) (by simpa using h)
        (by decide +kernel)).trans (Nat.le_add_right _ _)
    · have := delta384_lt; omega

/-- The correction: from `s = v + delta`, `0 ≤ v < 2 p`, to `v mod p`. -/
theorem finish384_spec {s : ℕ} (h0 : delta384 ≤ s) (h1 : s < 2 ^ 384 + p384) :
    finish384 s = (s - delta384) % p384 := by
  have := p384_add_delta
  unfold finish384
  split <;> exact eq_mod_of_lt_two_mul (by omega) (by omega)

theorem finishNeg384_spec {s : ℕ} (h0 : delta384 ≤ s) (h1 : s < 2 ^ 384 + p384) :
    finishNeg384 s = p384 - (s - delta384) % p384 := by
  rw [← finish384_spec h0 h1]
  have := p384_add_delta
  have : 0 < delta384 := by decide
  unfold finishNeg384 finish384
  rw [← params384_p_delta]
  split <;> omega

/-- STATUS: P-384: if 2^384 has been added to the sum beforehand (it may then be as low as -p),
the carry of the second fold decides the one correction, and the result is canonical. -/
theorem finish_fold384 {x k : ℕ} (hx : x < 2 ^ 800) (hk : k < 2 ^ 64)
    (h : delta384 ≤ x + 2 ^ 384 * k) :
    finish384 (fold384 x k) = (x + 2 ^ 384 * k - delta384) % p384 := by
  obtain ⟨h1, h2, h3⟩ := fold384_spec hx hk
  rw [finish384_spec (h3 h) (h2.trans (by decide +kernel))]
  apply Nat.ModEq.add_right_cancel' delta384
  rwa [Nat.sub_add_cancel (h3 h), Nat.sub_add_cancel h]

/-- STATUS: P-384: two folds and one correction take every x below 2^800 to x mod p (on values;
on words, with a mask: reduce384W_plain). -/
theorem reduce384_spec {x : ℕ} (hx : x < 2 ^ 800) : reduce384 x = x % p384 := by
  have := p384_add_delta
  rw [reduce384, finish_fold384 hx (by norm_num) (by omega),
    show x + 2 ^ 384 * 1 - delta384 = x + p384 by omega, Nat.add_mod_right]

/-- STATUS: P-384: a factor kept in two forms. With g = 2^192 f modulo p, both below 2^384, the
product by a = a0 + 2^192 a1 is a0 f + a1 g, which one fold brings below 2p. -/
theorem twin384 {f g a0 a1 : ℕ} (hg : g ≡ 2 ^ 192 * f [MOD p384]) (hf : f < 2 ^ 384)
    (hg' : g < 2 ^ 384) (h0 : a0 < 2 ^ 192) (h1 : a1 < 2 ^ 192) :
    fold384lo (a0 * f + a1 * g) ≡ (a0 + 2 ^ 192 * a1) * f [MOD p384] ∧
      fold384lo (a0 * f + a1 * g) < 2 * p384 := by
  constructor
  · refine (fold384lo_modEq _).trans ?_
    rw [show (a0 + 2 ^ 192 * a1) * f = a0 * f + a1 * (2 ^ 192 * f) by ring]
    exact (hg.mul_left a1).add_left _
  · have h : a0 * f + a1 * g ≤ 2 ^ 192 * 2 ^ 384 + 2 ^ 192 * 2 ^ 384 :=
      Nat.add_le_add (Nat.mul_le_mul h0.le hf.le) (Nat.mul_le_mul h1.le hg'.le)
    exact (fold_le _ _ h).trans_lt (by decide +kernel)

/-- STATUS: P-384: table entries kept as y + H with 2H = 2^384 - p - 1 are negated by
complementing their six words. -/
theorem complement384 {y H : ℕ} (hH : 2 * H + 1 = delta384) (hy : y ≤ p384) :
    y + H < 2 ^ 384 ∧ (2 ^ 384 - 1) ^^^ (y + H) = (p384 - y) + H := by
  have := p384_add_delta
  have h : y + H < 2 ^ 384 := by omega
  refine ⟨h, ?_⟩
  have e : (2 ^ 384 - 1) ^^^ (y + H) = 2 ^ 384 - (y + H + 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ h]
    by_cases hi : i < 384
    · simp [hi]
    · have : (y + H).testBit i = false :=
        Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hi, this]
  omega

example : 2 * 0x800000007fffffffffffffff80000000 + 1 = delta384 := by decide +kernel

/-! ## Twelve words of 32 bits -/

/-- The formula of FIPS 186-4, D.2.4, now SP 800-186, G.1.3: `T + 2 S1 + S2 + S3 + S4 + S5 + S6 - D1 - D2 - D3`. -/
def fips384 (y a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 : ℤ) : ℤ :=
    horner y [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
      + 2 * horner y [0, 0, 0, 0, a21, a22, a23]
      + horner y [a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23]
      + horner y [a21, a22, a23, a12, a13, a14, a15, a16, a17, a18, a19, a20]
      + horner y [0, a23, 0, a20, a12, a13, a14, a15, a16, a17, a18, a19]
      + horner y [0, 0, 0, 0, a20, a21, a22, a23]
      + horner y [a20, 0, 0, a21, a22, a23]
      - horner y [a23, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22]
      - horner y [0, a20, a21, a22, a23]
      - horner y [0, 0, 0, a23, a23]

/-- STATUS: P-384 in 32-bit words: the ten-term formula of FIPS 186-4 is congruent to the 24-word
number modulo y^12 - y^4 - y^3 + y - 1 (for y = 2^32 that is p, by p384_radix32). -/
theorem fips384_modEq (y a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 : ℤ) :
    fips384 y a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
      ≡ horner y [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
        a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23]
      [ZMOD y ^ 12 - y ^ 4 - y ^ 3 + y - 1] := by
  refine Int.modEq_iff_dvd.2 ⟨a12 * (1 * y ^ 0)
    + a13 * (1 * y ^ 1)
    + a14 * (1 * y ^ 2)
    + a15 * (1 * y ^ 3)
    + a16 * (1 * y ^ 4)
    + a17 * (1 * y ^ 5)
    + a18 * (1 * y ^ 6)
    + a19 * (1 * y ^ 7)
    + a20 * (1 * y ^ 0 + 1 * y ^ 8)
    + a21 * (1 * y ^ 0 + 1 * y ^ 1 + 1 * y ^ 9)
    + a22 * (1 * y ^ 1 + 1 * y ^ 2 + 1 * y ^ 10)
    + a23 * (-1 * y ^ 0 + 1 * y ^ 2 + 1 * y ^ 3 + 1 * y ^ 11), ?_⟩
  simp only [fips384, horner]; ring

theorem p384_radix32 : (p384 : ℤ) = (2 ^ 32) ^ 12 - (2 ^ 32) ^ 4 - (2 ^ 32) ^ 3 + 2 ^ 32 - 1 := by
  decide +kernel

/-- STATUS: P-384: for words of 32 bits the ten-term reduction formula of FIPS 186-4 lies between
-p and 4p. -/
theorem fips384_bound {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 : ℤ}
    (h : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
        a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23],
      0 ≤ a ∧ a < 2 ^ 32) :
    -(p384 : ℤ) < fips384 (2 ^ 32) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 ∧
      fips384 (2 ^ 32) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 < 4 * p384 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp only [fips384, horner, params384, Nat.cast_ofNat]
  obtain ⟨⟨l0, u0⟩, ⟨l1, u1⟩, ⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l4, u4⟩, ⟨l5, u5⟩, ⟨l6, u6⟩, ⟨l7, u7⟩,
    ⟨l8, u8⟩, ⟨l9, u9⟩, ⟨l10, u10⟩, ⟨l11, u11⟩, ⟨l12, u12⟩, ⟨l13, u13⟩, ⟨l14, u14⟩, ⟨l15, u15⟩,
    ⟨l16, u16⟩, ⟨l17, u17⟩, ⟨l18, u18⟩, ⟨l19, u19⟩, ⟨l20, u20⟩, ⟨l21, u21⟩, ⟨l22, u22⟩, ⟨l23, u23⟩⟩ := h
  constructor <;> linarith

end NistP.Limbs
