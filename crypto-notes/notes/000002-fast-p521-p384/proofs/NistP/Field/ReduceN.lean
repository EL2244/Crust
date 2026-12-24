import NistP.Field.Fold
import NistP.Spec.Params

/-!
# Reduction modulo the group orders

`n = 2^521 - c` with `c < 2^259`, and `n = 2^384 - c` with `c < 2^190`: the upper half of `n` is
all ones, so a fold shortens a long number by half the length of `n`. Barrett's method (Crypto '86;
the bound on the estimate is in the Handbook of Applied Cryptography, 14.43) is given for comparison.
-/
set_option exponentiation.threshold 1200

namespace NistP.Limbs

local notation "n521" => params521.n
local notation "n384" => params384.n

theorem params521_n : n521 = 2 ^ 521 - deltaN521 := by decide +kernel
theorem params384_n : n384 = 2 ^ 384 - deltaN384 := by decide +kernel
theorem deltaN521_lt : 2 ^ 258 < deltaN521 ∧ deltaN521 < 2 ^ 259 := by decide +kernel
theorem deltaN384_lt : 2 ^ 189 < deltaN384 ∧ deltaN384 < 2 ^ 190 := by decide +kernel

theorem fold_n521_modEq (x : ℕ) : fold 521 deltaN521 x ≡ x [MOD n521] :=
  fold_modEq (by decide +kernel) x

theorem fold_n384_modEq (x : ℕ) : fold 384 deltaN384 x ≡ x [MOD n384] :=
  fold_modEq (by decide +kernel) x

/-- STATUS: P-521 order: one fold and one correction (canonAdd) reduce every number below 2^783, in
particular every 66-byte number. -/
theorem reduceN521one_spec {x : ℕ} (h : x < 2 ^ 783) : reduceN521one x = x % n521 := by
  have hb : foldBound 521 deltaN521 (2 ^ 783) < 2 * (2 ^ 521 - deltaN521) := by decide +kernel
  rw [reduceN521one, canonAdd_spec ((fold_le _ _ h.le).trans_lt hb), ← params521_n]
  exact fold_n521_modEq x

/-- STATUS: P-521 order: two folds and one correction reduce every number below 2^1045, in
particular every 98-byte number and every product of two scalars plus a scalar. -/
theorem reduceN521two_spec {x : ℕ} (h : x < 2 ^ 1045) : reduceN521two x = x % n521 := by
  have hb : foldBound 521 deltaN521 (2 ^ 1045) < 2 ^ 783 := by decide +kernel
  rw [reduceN521two, reduceN521one_spec ((fold_le _ _ h.le).trans_lt hb)]
  exact fold_n521_modEq x

/-- STATUS: P-521 order: three folds and one correction reduce every number of 18 words,
in particular every 132-byte number. -/
theorem reduceN521three_spec {x : ℕ} (h : x < 2 ^ 1152) : reduceN521three x = x % n521 := by
  have hb : foldBound 521 deltaN521 (2 ^ 1152) < 2 ^ 1045 := by decide +kernel
  rw [reduceN521three, reduceN521two_spec ((fold_le _ _ h.le).trans_lt hb)]
  exact fold_n521_modEq x

/-- The sizes between the folds of a 132-byte number: 13 words, 9 words, and below `2 n`. -/
theorem reduceN521_sizes {x : ℕ} (h : x < 2 ^ 1056) :
    fold 521 deltaN521 x < 2 ^ 794 ∧ fold 521 deltaN521 (fold 521 deltaN521 x) < 2 ^ 532 ∧
      fold 521 deltaN521 (fold 521 deltaN521 (fold 521 deltaN521 x)) < 2 ^ 521 + 2 ^ 270 := by
  have h1 := fold_le 521 deltaN521 h.le
  have h2 := fold_le 521 deltaN521 h1
  have h3 := fold_le 521 deltaN521 h2
  exact ⟨h1.trans_lt (by decide +kernel), h2.trans_lt (by decide +kernel),
    h3.trans_lt (by decide +kernel)⟩

/-- Two folds are not enough for 132 bytes. -/
example : reduceN521two (2 ^ 1056 - 1) ≠ (2 ^ 1056 - 1) % n521 := by decide +kernel

/-- STATUS: P-384 order: a number below 2^385 - c (six words and a carry) is reduced by a masked
addition of c = 2^384 - n and one conditional subtraction. -/
theorem finishN384_spec {x : ℕ} (h : x + deltaN384 < 2 ^ 385) : finishN384 x = x % n384 := by
  have h1 : fold 384 deltaN384 x < 2 ^ 384 :=
    fold_lt_two_pow (A := 2 ^ 384 - deltaN384)
      (by have := deltaN384_lt.2; omega) (by have := deltaN384_lt.2; omega)
  have h2 := fold_n384_modEq x
  rw [← h2, params384_n]
  simp only [finishN384]
  rw [mul_comm, ← fold, Nat.mod_eq_of_lt h1]
  have := deltaN384_lt.2
  generalize fold 384 deltaN384 x = y at *
  split <;> exact eq_mod_of_lt_two_mul (by omega) (by omega)

/-- STATUS: P-384 order: two folds and the final step reduce every number of twelve words (also
of ten words, 80 bytes), and even every number below 2^772. -/
theorem reduceN384_spec {x : ℕ} (h : x < 2 ^ 772) : reduceN384 x = x % n384 := by
  have hb : foldBound 384 deltaN384 (foldBound 384 deltaN384 (2 ^ 772)) + deltaN384 < 2 ^ 385 := by
    decide +kernel
  have h1 := fold_le 384 deltaN384 (fold_le 384 deltaN384 h.le)
  rw [reduceN384, finishN384_spec (by omega)]
  exact (fold_n384_modEq _).trans (fold_n384_modEq x)

/-- The sizes between the folds: nine words, then six and a carry; for ten words seven. -/
theorem reduceN384_sizes {x : ℕ} :
    (x < 2 ^ 768 → fold 384 deltaN384 x < 2 ^ 574 ∧
      fold 384 deltaN384 (fold 384 deltaN384 x) < 2 ^ 384 + 2 ^ 380) ∧
    (x < 2 ^ 640 → fold 384 deltaN384 x < 2 ^ 446 ∧
      fold 384 deltaN384 (fold 384 deltaN384 x) < 2 ^ 384 + 2 ^ 252) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
  · have h1 := fold_le 384 deltaN384 h.le
    have h2 := fold_le 384 deltaN384 h1
    exact ⟨h1.trans_lt (by decide +kernel), h2.trans_lt (by decide +kernel)⟩

/-- STATUS: Any six words are below 2n (P-384), so one conditional subtraction reduces them. -/
theorem two_pow_384_lt : 2 ^ 384 < 2 * n384 ∧ 2 ^ 384 < 2 * params384.p := by decide +kernel

/-- STATUS: Numbers of folds that suffice to come below 2n. P-521: one for 66 bytes, two for a b + c
of scalars, three for 132 bytes. P-384: none for 48 bytes, two for 96 bytes and for a b + c. -/
theorem folds_lt_two_n {x : ℕ} :
    (x < 2 ^ 528 → fold 521 deltaN521 x < 2 * n521) ∧
    (x ≤ n521 * (n521 - 1) → fold 521 deltaN521 (fold 521 deltaN521 x) < 2 * n521) ∧
    (x < 2 ^ 1056 → fold 521 deltaN521 (fold 521 deltaN521 (fold 521 deltaN521 x)) < 2 * n521) ∧
    (x < 2 ^ 384 → x < 2 * n384) ∧
    (x < 2 ^ 768 → fold 384 deltaN384 (fold 384 deltaN384 x) < 2 * n384) :=
  ⟨fun h => (fold_le _ _ h.le).trans_lt (by decide +kernel),
   fun h => (fold_le _ _ (fold_le _ _ h)).trans_lt (by decide +kernel),
   fun h => (fold_le _ _ (fold_le _ _ (fold_le _ _ h.le))).trans_lt (by decide +kernel),
   fun h => h.trans two_pow_384_lt.1,
   fun h => (fold_le _ _ (fold_le _ _ h.le)).trans_lt (by decide +kernel)⟩

/-- STATUS: Field elements are below 2n on both curves, so x mod n (as for the r of ECDSA) is one
conditional subtraction. -/
theorem p_lt_two_n : params521.p < 2 * n521 ∧ params384.p < 2 * n384 := by decide +kernel

/-! ## Barrett reduction -/

/-- STATUS: Barrett: with mu = ⌊2^(a+b) / m⌋, 2^a ≤ m and x < 2^(a+b), the estimate
⌊⌊x / 2^a⌋ mu / 2^b⌋ is at most the quotient ⌊x / m⌋ and at most 2 below it. -/
theorem barrettQ_spec {a b m x : ℕ} (hm : 2 ^ a ≤ m) (hx : x < 2 ^ (a + b)) :
    barrettQ a b m x ≤ x / m ∧ x / m ≤ barrettQ a b m x + 2 := by
  have hA : 0 < 2 ^ a := by positivity
  have hB : 0 < 2 ^ b := by positivity
  have hm0 : 0 < m := by omega
  unfold barrettQ
  rw [pow_add] at *
  generalize 2 ^ a = A at *
  generalize 2 ^ b = B at *
  have h1 := Nat.div_mul_le_self x A
  have h2 := Nat.lt_mul_div_succ x hA
  have h3 := Nat.div_mul_le_self (A * B) m
  have h4 := Nat.lt_mul_div_succ (A * B) hm0
  have h5 : x / A < B := (Nat.div_lt_iff_lt_mul hA).2 (by rwa [mul_comm])
  generalize x / A = y at *
  generalize A * B / m = mu at *
  have h6 := Nat.div_mul_le_self (y * mu) B
  have h7 := Nat.lt_mul_div_succ (y * mu) hB
  generalize y * mu / B = q at *
  constructor
  · rw [Nat.le_div_iff_mul_le hm0]
    apply Nat.le_of_mul_le_mul_right _ hB
    calc q * m * B = q * B * m := by ring
      _ ≤ y * mu * m := Nat.mul_le_mul_right _ h6
      _ = y * (mu * m) := by ring
      _ ≤ y * (A * B) := Nat.mul_le_mul_left _ h3
      _ = y * A * B := by ring
      _ ≤ x * B := Nat.mul_le_mul_right _ h1
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hm0]
    have h8 : y * A ≤ (q + 2) * m := by
      apply Nat.le_of_mul_le_mul_right _ hB
      calc y * A * B = y * (A * B) := by ring
        _ ≤ y * (m * (mu + 1)) := Nat.mul_le_mul_left _ h4.le
        _ = (y * mu + y) * m := by ring
        _ ≤ (B * (q + 1) + B) * m := Nat.mul_le_mul_right _ (by omega)
        _ = (q + 2) * m * B := by ring
    calc x < A * (y + 1) := h2
      _ = y * A + A := by ring
      _ ≤ (q + 2) * m + m := by omega
      _ = (q + 2).succ * m := by rw [Nat.succ_eq_add_one]; ring

/-- STATUS: Barrett's remainder x - q m is congruent to x and below 3m. -/
theorem barrett_rem {a b m x : ℕ} (hm : 2 ^ a ≤ m) (hx : x < 2 ^ (a + b)) :
    x - barrettQ a b m x * m ≡ x [MOD m] ∧ x - barrettQ a b m x * m < 3 * m := by
  obtain ⟨h1, h2⟩ := barrettQ_spec hm hx
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have h3 : barrettQ a b m x * m ≤ x := (Nat.le_div_iff_mul_le hm0).1 h1
  have h4 := Nat.lt_mul_div_succ x hm0
  have h5 : m * (x / m + 1) ≤ m * (barrettQ a b m x + 3) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨(Nat.modEq_iff_dvd' (Nat.sub_le _ _)).2 ?_, ?_⟩
  · rw [Nat.sub_sub_self h3]; exact Dvd.intro_left _ rfl
  · rw [mul_add m (barrettQ a b m x), mul_comm m (barrettQ a b m x)] at h5; omega

/-- Word-aligned instances: `a = 64 (k - 1)`, `b = 64 (k + 1)` for `k = 9` and `k = 6` words. -/
theorem barrett_n521 {x : ℕ} (hx : x < 2 ^ 1152) : x - barrettQ 512 640 n521 x * n521 < 3 * n521 :=
  (barrett_rem (a := 512) (b := 640) (by decide +kernel) hx).2

theorem barrett_n384 {x : ℕ} (hx : x < 2 ^ 768) : x - barrettQ 320 448 n384 x * n384 < 3 * n384 :=
  (barrett_rem (a := 320) (b := 448) (by decide +kernel) hx).2

/-- The estimate can be two below the quotient. -/
example : barrettQ 3 4 10 110 + 2 = 110 / 10 := by decide

end NistP.Limbs
