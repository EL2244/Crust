import NistP.Field.Reduce384
import NistP.Field.Reduce521
import NistP.Field.Montgomery
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Other ways to cut the reduction, and small facts

P-384: folds at other word boundaries, sums of products of unreduced factors, Montgomery steps of two
words, reduction from both ends. Mersenne moduli: the quotient by `p`, Euler's criterion, a quick
test for zero, division by 3.
-/
set_option exponentiation.threshold 1200

namespace NistP.Limbs

local notation "p384" => params384.p
local notation "p521" => params521.p

/-! ## P-384 -/

/-- STATUS: P-384: four words first. A twelve-word number folded at word 8 is below 3 2^512, and
folded again at word 6 it is below 2^384 + 2^258 and congruent to the number. -/
theorem fold384_four_two {x : ℕ} (h : x < 2 ^ 768) :
    fold 512 (2 ^ 128 * delta384) x < 3 * 2 ^ 512 ∧
    fold384lo (fold 512 (2 ^ 128 * delta384) x) < 2 ^ 384 + 2 ^ 258 ∧
    fold384lo (fold 512 (2 ^ 128 * delta384) x) ≡ x [MOD p384] := by
  have h1 := fold_le 512 (2 ^ 128 * delta384) h.le
  exact ⟨h1.trans_lt (by decide +kernel), (fold_le _ _ h1).trans_lt (by decide +kernel),
    (fold384lo_modEq _).trans (fold_modEq (by decide +kernel) x)⟩

/-- STATUS: P-384, any six words as an element: a b + c d < 2^769, a b - c d + 2 p 2^384 lies in
(0, 2^770), and every number below 2^776 folded twice at word 6 is below 2^384 + 2^268; a third
fold, of the carry alone, gives six words. -/
theorem any_six_words {a b c d x : ℕ} (ha : a < 2 ^ 384) (hb : b < 2 ^ 384) (hc : c < 2 ^ 384)
    (hd : d < 2 ^ 384) (hx : x < 2 ^ 776) :
    a * b + c * d < 2 ^ 769 ∧ c * d < a * b + 2 * p384 * 2 ^ 384 ∧
    a * b + 2 * p384 * 2 ^ 384 - c * d < 2 ^ 770 ∧
    fold384lo (fold384lo x) < 2 ^ 384 + 2 ^ 268 ∧ fold384lo (fold384lo (fold384lo x)) < 2 ^ 384 := by
  have h1 := Nat.mul_lt_mul'' ha hb
  have h2 := Nat.mul_lt_mul'' hc hd
  have h3 : fold384lo (fold384lo x) < 2 ^ 384 + 2 ^ 268 :=
    (fold_le _ _ (fold_le _ _ hx.le)).trans_lt (by decide +kernel)
  have h4 : 2 ^ 384 * 2 ^ 384 < 2 * p384 * 2 ^ 384 ∧ 2 * p384 * 2 ^ 384 < 2 ^ 769 := by
    decide +kernel
  have h5 : ∀ K, 2 ^ 384 * 2 ^ 384 < K → K < 2 ^ 769 →
      c * d < a * b + K ∧ a * b + K - c * d < 2 ^ 770 := by intro K _ _; omega
  exact ⟨by omega, (h5 _ h4.1 h4.2).1, (h5 _ h4.1 h4.2).2, h3,
    fold_lt_two_pow h3 (by decide +kernel)⟩

/-- STATUS: P-384: if one of the four factors is below p, a b + c d is below 2^384 (2^385 - delta),
so one addition of delta to the upper half absorbs the carry over twelve words. -/
theorem sum_of_products_carry {a b c d : ℕ} (ha : a < 2 ^ 384) (hb : b < 2 ^ 384) (hc : c < 2 ^ 384)
    (hd : d < p384) : a * b + c * d < 2 ^ 384 * (2 ^ 385 - delta384) ∧
      fold 768 (2 ^ 384 * delta384) (a * b + c * d) < 2 ^ 768 ∧
      fold 768 (2 ^ 384 * delta384) (a * b + c * d) ≡ a * b + c * d [MOD p384] := by
  have h1 := Nat.mul_lt_mul'' ha hb
  have h2 := Nat.mul_lt_mul'' hc hd
  have e : 2 ^ 384 * (2 ^ 385 - delta384) = 2 ^ 384 * 2 ^ 384 + 2 ^ 384 * p384 := by decide +kernel
  exact ⟨by omega, fold_lt_two_pow (A := 2 ^ 384 * p384) (by omega) (by decide +kernel),
    fold_modEq (by decide +kernel) _⟩

/-- The identities behind Montgomery steps of two words: `p = x^12 - x^4 - x^3 + x - 1` and
`delta = 1 - x + x^3 + x^4` for `x = 2^32`. -/
theorem two_word_identities {R : Type*} [CommRing R] (x : R) :
    (x ^ 12 - x ^ 4 - x ^ 3 + x - 1) * (x ^ 2 + x + 1)
      = x ^ 14 + x ^ 13 + x ^ 12 - x ^ 6 - 2 * x ^ 5 - 2 * x ^ 4 - 1 ∧
    (1 + x + x ^ 2) * (1 - x + x ^ 3 + x ^ 4) = 1 + 2 * x ^ 4 * (1 + x) + x ^ 6 ∧
    (x - 1) * (x ^ 2 - 1) + x ^ 2 + (x ^ 2) ^ 2 = 1 - x + x ^ 3 + x ^ 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- STATUS: P-384: -1/p is 2^64 + 2^32 + 1 modulo 2^129, so two words are cleared by one step. -/
theorem mont_constant_two_words : ((2 ^ 64 + 2 ^ 32 + 1) * p384 + 1) % 2 ^ 129 = 0 ∧
    ((2 ^ 64 + 2 ^ 32 + 1) * p384 + 1) % 2 ^ 128 = 0 := by decide +kernel

/-- STATUS: P-384, reduction from both ends: two words cleared from below by a Montgomery step and
four folded from above give r with r 2^128 = t modulo p and r < 3 2^384 + 2^352. -/
theorem two_ended384 {t : ℕ} (h : t < 2 ^ 768) :
    let r := redcStep (2 ^ 128) p384 (2 ^ 64 + 2 ^ 32 + 1) (t % 2 ^ 512) + delta384 * (t / 2 ^ 512)
    r * 2 ^ 128 ≡ t [MOD p384] ∧ r < 3 * 2 ^ 384 + 2 ^ 352 := by
  intro r
  obtain ⟨h1, h2⟩ := redcStep_spec (by positivity) mont_constant_two_words.2 (t % 2 ^ 512)
  constructor
  · refine Nat.ModEq.trans ?_ (fold_modEq (k := 512) (c := 2 ^ 128 * delta384) (by decide +kernel) t)
    simp only [r, fold]
    rw [add_mul, show delta384 * (t / 2 ^ 512) * 2 ^ 128 = 2 ^ 128 * delta384 * (t / 2 ^ 512) by ring]
    exact h1.add_right _
  · have h3 : delta384 * (t / 2 ^ 512) ≤ delta384 * 2 ^ 256 := Nat.mul_le_mul_left _ (by omega)
    have h4 : delta384 * 2 ^ 256 ≤ 2 ^ 384 + 2 ^ 352 := by decide +kernel
    have := p384_add_delta
    simp only [r]
    omega

/-! ## Mersenne moduli -/

/-- STATUS: For x < 2p, p = 2^N - 1, the quotient by p is (x + 1) >> N, and adding 1 and looking at
bit N gives x mod p. -/
theorem mers_quotient {N x : ℕ} (h : x < 2 * (2 ^ N - 1)) :
    (x + 1) / 2 ^ N = x / (2 ^ N - 1) ∧
      canonAdd N 1 x = x % (2 ^ N - 1) := by
  refine ⟨?_, canonAdd_spec h⟩
  rcases lt_or_ge (x + 1) (2 ^ N) with h1 | h1
  · rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt (by omega)]
  · rw [show (x + 1) / 2 ^ N = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
    exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm

/-- Euler's criterion modulo a Mersenne prime p = 2^(n+1) - 1: a is a square exactly if n squarings
give a again. (The form for any p ≡ 3 modulo 4 is `euler_criterion` in `Chain`.) -/
theorem mers_isSquare_iff {p n : ℕ} [Fact p.Prime] (hp : p + 1 = 2 ^ (n + 1)) (a : ZMod p) :
    IsSquare a ↔ a ^ 2 ^ n = a := by
  have h0 : 0 < 2 ^ n := by positivity
  by_cases ha : a = 0
  · subst ha; simp
  · have e : 2 ^ n = p / 2 + 1 := by rw [pow_succ] at hp; omega
    rw [ZMod.euler_criterion p ha, e, pow_succ]
    exact ⟨fun h => by rw [h, one_mul], fun h => mul_right_cancel₀ ha (by rw [h, one_mul])⟩

/-- STATUS: P-521, nine limbs in radix 2^58, the lowest four below 2^59 - 1 (as after a carry): if
the value is 0 or p, limb 3 is 0 or 2^58 - 1. The bound on the limbs is sharp (`zero_flag58_sharp`). -/
theorem zero_flag58 {l0 l1 l2 l3 l4 l5 l6 l7 l8 : ℕ} (h : ∀ x ∈ [l0, l1, l2, l3], x < 2 ^ 59 - 1)
    (hv : hornerN (2 ^ 58) [l0, l1, l2, l3, l4, l5, l6, l7, l8] < 2 * p521)
    (hz : p521 ∣ hornerN (2 ^ 58) [l0, l1, l2, l3, l4, l5, l6, l7, l8]) :
    l3 = 0 ∨ l3 = 2 ^ 58 - 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨c, hc⟩ := hz
  rw [hc, mul_comm 2] at hv
  have hc2 := Nat.lt_of_mul_lt_mul_left hv
  rw [hornerN, hornerN, hornerN, hornerN, params521_p] at hc
  generalize hornerN _ _ = r at hc
  have step : ∀ {a r s : ℕ}, a < 2 ^ 59 - 1 → a + 2 ^ 58 * r = 2 ^ 58 * s - 1 → 0 < s →
      a = 2 ^ 58 - 1 ∧ r = s - 1 := by intro a r s; omega
  interval_cases c
  · omega
  · have h0 := step (s := 2 ^ 463) h.1 (hc.trans (by norm_num)) (by norm_num)
    have h1 := step (s := 2 ^ 405) h.2.1 (h0.2.trans (by norm_num)) (by norm_num)
    have h2 := step (s := 2 ^ 347) h.2.2.1 (h1.2.trans (by norm_num)) (by norm_num)
    exact Or.inr (step (s := 2 ^ 289) h.2.2.2 (h2.2.trans (by norm_num)) (by norm_num)).1

/-- With a limb of 2^59 - 1 the value p can have another limb 3. -/
example : hornerN (2 ^ 58) [2 ^ 59 - 1, 2 ^ 59 - 2, 2 ^ 59 - 2, 2 ^ 58 - 2, 2 ^ 58 - 1, 2 ^ 58 - 1,
    2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 57 - 1] = p521 := by decide +kernel

/-- STATUS: The quotient by 3 of a 64-bit word is the product with (2^65 + 1) / 3, shifted by 65. -/
theorem div_three_word {v : ℕ} (h : v < 2 ^ 64) : v * ((2 ^ 65 + 1) / 3) / 2 ^ 65 = v / 3 := by
  omega

/-- STATUS: P-521, division by 3 in nine limbs of 58 bits: three chains of three long-division
steps; a last remainder r at limb 6, 3 or 0 adds r (2^58 - 1) / 3 to every limb and once more to
the limbs below it. Three times the result is the input modulo p, for any quotients and remainders
that satisfy the steps' equations (sizes: div_three58_bound). -/
theorem div_three58 (v q r : ℕ → ℤ)
    (h : ∀ i < 9, v i + (if i % 3 = 2 then 0 else r (i + 1) * 2 ^ 58) = 3 * q i + r i) :
    3 * valAt 9 (fun i => 58 * i) (fun i => q i + (2 ^ 58 - 1) / 3 *
        (r 6 + r 3 + r 0 + (if i < 6 then r 6 else 0) + if i < 3 then r 3 else 0))
      ≡ valAt 9 (fun i => 58 * i) v [ZMOD p521] := by
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num); have h7 := h 7 (by norm_num); have h8 := h 8 (by norm_num)
  have hp : (p521 : ℤ) = 2 ^ 521 - 1 := by decide +kernel
  refine Int.modEq_iff_dvd.2 ⟨-2 * (r 6 + r 3 + r 0), ?_⟩
  simp only [valAt, sumTo, hp]
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  linear_combination h0 + 2 ^ 58 * h1 + 2 ^ 116 * h2 + 2 ^ 174 * h3 + 2 ^ 232 * h4 + 2 ^ 290 * h5
    + 2 ^ 348 * h6 + 2 ^ 406 * h7 + 2 ^ 464 * h8

/-- STATUS: P-521, division by 3: for limbs below 2^58 and remainders 0, 1 or 2 the result's limbs
are not negative and below 13 2^58 / 3 (a little over 2^60), so a carry has to follow. -/
theorem div_three58_bound {v q r : ℕ → ℤ}
    (h : ∀ i < 9, v i + (if i % 3 = 2 then 0 else r (i + 1) * 2 ^ 58) = 3 * q i + r i)
    (hv : ∀ i < 9, 0 ≤ v i ∧ v i < 2 ^ 58) (hr : ∀ i < 9, 0 ≤ r i ∧ r i ≤ 2) {i : ℕ} (hi : i < 9) :
    let y := q i + (2 ^ 58 - 1) / 3 *
      (r 6 + r 3 + r 0 + (if i < 6 then r 6 else 0) + if i < 3 then r 3 else 0)
    0 ≤ y ∧ 3 * y < 13 * 2 ^ 58 := by
  have h1 := h i hi
  have h2 := hv i hi
  have h3 := hr i hi
  have r0 := hr 0 (by norm_num); have r3 := hr 3 (by norm_num); have r6 := hr 6 (by norm_num)
  have hq : 0 ≤ q i ∧ q i < 2 ^ 58 := by
    split_ifs at h1 with c
    · omega
    · have := hr (i + 1) (by omega); omega
  rw [show ((2 : ℤ) ^ 58 - 1) / 3 = 96076792050570581 by norm_num]
  dsimp only
  split_ifs <;> omega

end NistP.Limbs
