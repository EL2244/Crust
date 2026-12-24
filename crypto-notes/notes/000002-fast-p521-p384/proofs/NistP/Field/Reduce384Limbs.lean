import NistP.Field.Reduce384
import NistP.Field.Ifma

/-!
# P-384 in eight limbs of 48 bits

With `x = 2^48` and `y = 2^32`, `p = x^8 - 1 - x^2 - y (x^2 - 1)`: column `8 + k` with the value `h`
stands for `h` in columns `k` and `k + 2`, `-y h` in column `k` and `y h` in column `k + 2`.
-/
set_option exponentiation.threshold 1200

namespace NistP.Limbs
open Finset

local notation "p384" => (params384.p : ℤ)

/-- STATUS: p = x^8 - 1 - x^2 - y (x^2 - 1) for x = 2^48, y = 2^32. -/
theorem p384_radix48 : p384 = (2 ^ 48) ^ 8 - 1 - (2 ^ 48) ^ 2 - 2 ^ 32 * ((2 ^ 48) ^ 2 - 1) := by
  decide +kernel

/-- In radix `2^52`, eight limbs end at `2^416`, whose residue has no term at a limb's edge. -/
theorem p384_radix52 : (2 ^ 52) ^ 8 % p384 = 2 ^ 160 + 2 ^ 128 - 2 ^ 64 + 2 ^ 32 := by
  decide +kernel

theorem split_spec (d : ℤ) : 2 ^ 32 * d = splitLo d + 2 ^ 48 * splitHi d := by
  unfold splitLo splitHi; omega

/-- STATUS: Fold and carry in one step: with v = ⌊c / 2^32⌋ + d, the number c + 2^32 d is the limb
(c mod 2^32) + 2^32 (v mod 2^16), which is in [0, 2^48), plus 2^48 ⌊v / 2^16⌋. -/
theorem short_spec (c d : ℤ) : c + 2 ^ 32 * d = shortLimb c d + 2 ^ 48 * shortCarry c d ∧
    0 ≤ shortLimb c d ∧ shortLimb c d < 2 ^ 48 := by
  unfold shortLimb shortCarry; omega

/-- Folding with the multiplier, for an unsigned `D`: the low multiply-add by `2^32` gives the part
of `2^32 D` below `2^52`; the rest is `D >> 20` at weight `2^52`, the weight of the column's high
halves. -/
theorem split_by_lo52 (D : ℕ) : 2 ^ 32 * D = lo52 D (2 ^ 32) + 2 ^ 48 * (16 * (D / 2 ^ 20)) := by
  have := shift_by_lo52 D (s := 32) (by norm_num)
  omega

/-- STATUS: The fold of sixteen columns to eight limbs, for any way of cutting: if (1 + y) times
columns 14 and 15 is cut as a0 + x a1 and b0 + x b1, each folded column as r + x u, and u 7 is added
to column 8 before the fold, then limbs r k + u (k - 1) have the columns' value modulo x^8 - 1 - x^2
- y (x^2 - 1). -/
theorem fold48_ring {R : Type*} [CommRing R] (x y : R) (s r u : ℕ → R) {a0 a1 b0 b1 q0 q1 q2 : R}
    (ha : (1 + y) * s 14 = a0 + x * a1) (hb : (1 + y) * s 15 = b0 + x * b1)
    (hq0 : q0 = s 8 + a0 + u 7) (hq1 : q1 = s 9 + a1 + b0) (hq2 : q2 = s 10 + b1)
    (h0 : s 0 + q0 - y * q0 = r 0 + x * u 0)
    (h1 : s 1 + q1 - y * q1 = r 1 + x * u 1)
    (h2 : s 2 + q2 + q0 + y * (q0 - q2) = r 2 + x * u 2)
    (h3 : s 3 + s 11 + q1 + y * (q1 - s 11) = r 3 + x * u 3)
    (h4 : s 4 + s 12 + q2 + y * (q2 - s 12) = r 4 + x * u 4)
    (h5 : s 5 + s 13 + s 11 + y * (s 11 - s 13) = r 5 + x * u 5)
    (h6 : s 6 + s 14 + s 12 + y * (s 12 - s 14) = r 6 + x * u 6)
    (h7 : s 7 + s 15 + s 13 + y * (s 13 - s 15) = r 7 + x * u 7) :
    ∑ k ∈ range 16, s k * x ^ k
      = ∑ k ∈ range 8, (r k + if k = 0 then 0 else u (k - 1)) * x ^ k
        + (x ^ 8 - 1 - x ^ 2 - y * (x ^ 2 - 1))
          * (q0 * x ^ 0 + q1 * x ^ 1 + q2 * x ^ 2 + s 11 * x ^ 3 + s 12 * x ^ 4
            + s 13 * x ^ 5 + s 14 * x ^ 6 + s 15 * x ^ 7) := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  linear_combination x ^ 0 * h0 + x ^ 1 * h1 + x ^ 2 * h2 + x ^ 3 * h3 + x ^ 4 * h4
    + x ^ 5 * h5 + x ^ 6 * h6 + x ^ 7 * h7
    + x ^ 8 * ha + x ^ 9 * hb - x ^ 8 * hq0 - x ^ 9 * hq1 - x ^ 10 * hq2

/-- STATUS: P-384: fold and carry in one step takes sixteen columns of any size to eight limbs with
the same value modulo p. -/
theorem foldCarry48_modEq (s : ℕ → ℤ) :
    valAt 8 (fun i => 48 * i) (foldCarry48 s) ≡ valAt 16 (fun i => 48 * i) s [ZMOD p384] := by
  have h := fun k => (short_spec (foldC48 s k) (foldD48 s k)).1
  have := fold48_ring (2 ^ 48) (2 ^ 32) s (fun k => shortLimb (foldC48 s k) (foldD48 s k))
    (fun k => shortCarry (foldC48 s k) (foldD48 s k))
    (a0 := s 14 + splitLo (s 14)) (a1 := splitHi (s 14))
    (b0 := s 15 + splitLo (s 15)) (b1 := splitHi (s 15))
    (q0 := upper48 s 0) (q1 := upper48 s 1) (q2 := upper48 s 2)
    (by linear_combination split_spec (s 14)) (by linear_combination split_spec (s 15))
    (by simp [upper48, foldC48, foldD48]; ring) (by simp [upper48]; ring) rfl
    (by rw [← h 0]; simp [foldC48, foldD48]; ring)
    (by rw [← h 1]; simp [foldC48, foldD48]; ring)
    (by rw [← h 2]; simp [foldC48, foldD48])
    (by rw [← h 3]; simp [foldC48, foldD48, upper48])
    (by rw [← h 4]; simp [foldC48, foldD48, upper48])
    (by rw [← h 5]; simp [foldC48, foldD48, upper48])
    (by rw [← h 6]; simp [foldC48, foldD48, upper48])
    (by rw [← h 7]; simp [foldC48, foldD48, upper48])
  simp only [valAt_eq, pow_mul, foldCarry48]
  rw [this, ← p384_radix48]
  exact Int.modEq_iff_dvd.2 ⟨_, add_sub_cancel_left _ _⟩

theorem shortCarry_range {c d : ℤ} (hc : 0 ≤ c ∧ c < 2 ^ 59) (hd : -2 ^ 56 ≤ d ∧ d ≤ 2 ^ 56) :
    -2 ^ 40 ≤ shortCarry c d ∧ shortCarry c d < 2 ^ 40 + 2 ^ 11 := by
  unfold shortCarry; omega

/-- STATUS: P-384, bounds of the one-step fold and carry: lower columns in [2^41, 2^58], upper
columns not negative, columns 11 to 15 and the sums 8 + 14 and 9 + 15 and column 10 at most 2^56 -
2^49. Then each folded column c + 2^32 d has c in [0, 2^59) and |d| ≤ 2^56, and the limbs are in
[-2^40, 2^48 + 2^40 + 2^11). -/
theorem foldCarry48_bound {s : ℕ → ℤ} (hlo : ∀ k < 8, 2 ^ 41 ≤ s k ∧ s k ≤ 2 ^ 58)
    (hhi : ∀ k, 8 ≤ k → k < 16 → 0 ≤ s k ∧ s k ≤ 2 ^ 56 - 2 ^ 49)
    (h8 : s 8 + s 14 ≤ 2 ^ 56 - 2 ^ 49) (h9 : s 9 + s 15 ≤ 2 ^ 56 - 2 ^ 49) :
    (∀ k < 8, (0 ≤ foldC48 s k ∧ foldC48 s k < 2 ^ 59) ∧
      -2 ^ 56 ≤ foldD48 s k ∧ foldD48 s k ≤ 2 ^ 56) ∧
    ∀ k < 8, -2 ^ 40 ≤ foldCarry48 s k ∧ foldCarry48 s k < 2 ^ 48 + 2 ^ 40 + 2 ^ 11 := by
  have hu : ∀ k < 8, -2 ^ 40 ≤ upper48 s k ∧ upper48 s k ≤ 2 ^ 56 - 2 ^ 41 := by
    have h7 := hlo 7 (by norm_num)
    have t8 := hhi 8 (by norm_num) (by norm_num)
    have t9 := hhi 9 (by norm_num) (by norm_num)
    have t10 := hhi 10 (by norm_num) (by norm_num)
    have t11 := hhi 11 (by norm_num) (by norm_num)
    have t12 := hhi 12 (by norm_num) (by norm_num)
    have t13 := hhi 13 (by norm_num) (by norm_num)
    have t14 := hhi 14 (by norm_num) (by norm_num)
    have t15 := hhi 15 (by norm_num) (by norm_num)
    have hw := shortCarry_range (c := s 7 + s 15 + s 13) (d := s 13 - s 15) (by omega) (by omega)
    intro k hk
    interval_cases k <;> simp only [upper48, splitLo, splitHi, Nat.reduceAdd] <;> omega
  have hcd : ∀ k < 8, (0 ≤ foldC48 s k ∧ foldC48 s k < 2 ^ 59) ∧
      -2 ^ 56 ≤ foldD48 s k ∧ foldD48 s k ≤ 2 ^ 56 := by
    intro k hk
    have := hlo k hk; have := hu k hk; have := hu (k - 2) (by omega)
    unfold foldC48 foldD48
    split <;> omega
  refine ⟨hcd, fun k hk => ?_⟩
  have := (short_spec (foldC48 s k) (foldD48 s k)).2
  have h := hcd (k - 1) (by omega)
  have := shortCarry_range h.1 h.2
  unfold foldCarry48
  split <;> omega

theorem close48_modEq (s : ℕ → ℤ) :
    valAt 8 (fun i => 48 * i) (close48 s) ≡ valAt 16 (fun i => 48 * i) s [ZMOD p384] := by
  have h := (foldCarry48_modEq fun j => s j + start48 j).add_right
    (valAt 8 (fun i => 48 * i) fun _ => 2 ^ 40)
  rw [← valAt_add, valAt_add 16, add_assoc,
    show valAt 16 (fun i => 48 * i) start48 + valAt 8 (fun i => 48 * i) (fun _ => 2 ^ 40)
      = p384 * 4 by decide +kernel] at h
  exact h.trans (by simp [Int.ModEq])

/-- The number of limb products in column `k`. -/
def schoolCount (L k : ℕ) : ℤ := sumTo L fun i => if i ≤ k ∧ k - i < L then 1 else 0

theorem schoolCol_range {w L : ℕ} {a b : ℕ → ℕ} {H : ℕ}
    (h : ∀ i < L, ∀ j < L, hi52 (a i) (b j) ≤ H) (k : ℕ) :
    0 ≤ schoolCol w L a b k ∧ schoolCol w L a b k ≤ schoolCount L k * (2 ^ 52 - 1)
      + if k = 0 then 0 else schoolCount L (k - 1) * H * 2 ^ (52 - w) := by
  have lo : 0 ≤ schoolLo L a b k ∧ schoolLo L a b k ≤ schoolCount L k * (2 ^ 52 - 1) := by
    simp only [schoolLo, schoolCount, sumTo_eq, sum_mul]
    refine ⟨sum_nonneg fun i _ => by split_ifs <;> positivity, sum_le_sum fun i _ => ?_⟩
    have := lo52_lt (a i) (b (k - i))
    split_ifs <;> omega
  have hi : ∀ k, 0 ≤ schoolHi L a b k ∧ schoolHi L a b k ≤ schoolCount L k * H := by
    intro k
    simp only [schoolHi, schoolCount, sumTo_eq, sum_mul]
    refine ⟨sum_nonneg fun i _ => by split_ifs <;> positivity, sum_le_sum fun i hi => ?_⟩
    split_ifs with c
    · have := h i (mem_range.1 hi) _ c.2; omega
    · simp
  unfold schoolCol
  split_ifs
  · omega
  · have h1 := hi (k - 1)
    have h2 := mul_le_mul_of_nonneg_right h1.2 (show (0 : ℤ) ≤ 2 ^ (52 - w) by positivity)
    have h3 := mul_nonneg h1.1 (show (0 : ℤ) ≤ 2 ^ (52 - w) by positivity)
    omega

/-- The bound of a carried limb. -/
def unit48 : ℕ := 2 ^ 48 + 2 ^ 41 + 2 ^ 11

/-- STATUS: P-384, eight limbs of 48 bits, 52-bit multiply-adds, bounds that are closed under
multiplication, for one choice of bias and unit: with U = 2^48 + 2^41 + 2^11, factors with limbs up
to m U and n U, m n ≤ 12, give columns below 2^56, sums in the one-step fold that fit 64-bit lanes,
and limbs in [0, U) whose value is the product modulo p. -/
theorem ifma_mul48 {a b : ℕ → ℕ} {m n : ℕ} (hm : m ≤ 12) (hn : n ≤ 12) (hmn : m * n ≤ 12)
    (ha : ∀ i < 8, a i ≤ m * unit48) (hb : ∀ i < 8, b i ≤ n * unit48) :
    (∀ k < 16, 0 ≤ schoolCol 48 8 a b k ∧ schoolCol 48 8 a b k < 2 ^ 56) ∧
    (∀ k < 8, let s := fun j => schoolCol 48 8 a b j + start48 j
      (0 ≤ foldC48 s k ∧ foldC48 s k < 2 ^ 59) ∧ -2 ^ 56 ≤ foldD48 s k ∧ foldD48 s k ≤ 2 ^ 56) ∧
    (∀ k < 8, 0 ≤ close48 (schoolCol 48 8 a b) k ∧ close48 (schoolCol 48 8 a b) k < unit48) ∧
    valAt 8 (fun i => 48 * i) (close48 (schoolCol 48 8 a b))
      ≡ valAt 8 (fun i => 48 * i) (up a) * valAt 8 (fun i => 48 * i) (up b) [ZMOD p384] := by
  have ha' : ∀ i < 8, a i < 2 ^ 52 := fun i hi =>
    ((ha i hi).trans (Nat.mul_le_mul_right _ hm)).trans_lt (by decide)
  have hb' : ∀ i < 8, b i < 2 ^ 52 := fun i hi =>
    ((hb i hi).trans (Nat.mul_le_mul_right _ hn)).trans_lt (by decide)
  have hH : ∀ i < 8, ∀ j < 8, hi52 (a i) (b j) ≤ 25 * 2 ^ 43 := by
    intro i hi j hj
    rw [hi52, Nat.mod_eq_of_lt (ha' i hi), Nat.mod_eq_of_lt (hb' j hj)]
    have : a i * b j ≤ 12 * (unit48 * unit48) :=
      calc a i * b j ≤ m * unit48 * (n * unit48) := Nat.mul_le_mul (ha i hi) (hb j hj)
        _ = m * n * (unit48 * unit48) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hmn
    exact (Nat.div_le_div_right this).trans (by decide)
  have hc := schoolCol_range (w := 48) hH
  have hv := valAt_schoolCol (w := 48) (L := 8) (by norm_num) (by norm_num) ha' hb'
  generalize schoolCol 48 8 a b = s at *
  have hs : ∀ k < 16, 0 ≤ s k ∧ s k ≤ 2 ^ 56 - 2 ^ 49 := fun k hk =>
    ⟨(hc k).1, (hc k).2.trans (by revert k; decide +kernel)⟩
  have hst : ∀ k < 8, 2 ^ 41 ≤ start48 k ∧ start48 k ≤ 2 ^ 51 := by decide +kernel
  have hf := foldCarry48_bound (s := fun j => s j + start48 j)
    (fun k hk => by
      have := hs k (by omega)
      have := hst k hk
      omega)
    (fun k h1 h2 => by
      have := hs k h2
      have : start48 k = 0 := ite_eq_right (by omega)
      omega)
    ((add_le_add (add_le_add (hc 8).2 le_rfl) (add_le_add (hc 14).2 le_rfl)).trans
      (by decide +kernel))
    ((add_le_add (add_le_add (hc 9).2 le_rfl) (add_le_add (hc 15).2 le_rfl)).trans
      (by decide +kernel))
  refine ⟨fun k hk => by have := hs k hk; omega, hf.1, fun k hk => ?_, hv ▸ close48_modEq s⟩
  have := hf.2 k hk
  unfold close48 unit48
  omega

example : toList 8 (close48 (schoolCol 48 8 (fun _ => 3 * unit48) (fun _ => 4 * unit48)))
    |>.all (fun r => 0 ≤ r ∧ r < unit48) := by decide +kernel

/-- STATUS: Premultiplying: if a' = B a modulo m then a (b0 + B b1) = a b0 + a' b1 modulo m.
(Remark: with B = x^4 both products are of eight limbs by four, so they have twelve columns.) -/
theorem premultiplied {m B a a' b0 b1 : ℤ} (h : a' ≡ B * a [ZMOD m]) :
    a * b0 + a' * b1 ≡ a * (b0 + B * b1) [ZMOD m] := by
  rw [show a * (b0 + B * b1) = a * b0 + B * a * b1 by ring]
  exact (h.mul_right b1).add_left _

/-- STATUS: Karatsuba with wrapped quarters (an identity, no bounds): from the halves of the three
block products, H = (M1 + R0) - (R1 + P1) is the third quarter of the product, Z = H + P0 and W =
(M0 + M1) - Z are the sums of the first and third, and of the second and fourth quarter. -/
theorem karatsuba_cyclic {R : Type*} [CommRing R] {t aL aH bL bH P0 P1 R0 R1 M0 M1 : R}
    (hP : aL * bL = P0 + t * P1) (hR : aH * bH = R0 + t * R1)
    (hM : (aL + aH) * (bL + bH) = M0 + t * M1) :
    let H := (M1 + R0) - (R1 + P1)
    let Z := H + P0
    let W := (M0 + M1) - Z
    (aL + t * aH) * (bL + t * bH) = (Z + t * W) + (t ^ 2 - 1) * (H + t * R1) := by
  intro H Z W
  simp only [H, Z, W]
  linear_combination (1 - t) * hP + (t ^ 2 - t) * hR + t * hM

/-- STATUS: P-384, Karatsuba merged with the fold (t = x^4; an identity, no bounds): modulo
x^8 - 1 - x^2 - y (x^2 - 1) the product is Z + t W plus (x^2 + y (x^2 - 1)) times the upper half
H + t R1, so the term 1 of the fold costs nothing. -/
theorem karatsuba_fold {R : Type*} [CommRing R] {x y aL aH bL bH P0 P1 R0 R1 M0 M1 : R}
    (hp : x ^ 8 - 1 - x ^ 2 - y * (x ^ 2 - 1) = 0)
    (hP : aL * bL = P0 + x ^ 4 * P1) (hR : aH * bH = R0 + x ^ 4 * R1)
    (hM : (aL + aH) * (bL + bH) = M0 + x ^ 4 * M1) :
    let H := (M1 + R0) - (R1 + P1)
    let Z := H + P0
    let W := (M0 + M1) - Z
    (aL + x ^ 4 * aH) * (bL + x ^ 4 * bH)
      = (Z + x ^ 4 * W) + (x ^ 2 + y * (x ^ 2 - 1)) * (H + x ^ 4 * R1) := by
  intro H Z W
  have := karatsuba_cyclic hP hR hM
  simp only [H, Z, W] at *
  linear_combination this + (M1 + R0 - (R1 + P1) + x ^ 4 * R1) * hp

/-- High halves subtracted before they are merged do not go negative. -/
theorem hi52_karatsuba {a a' b b' : ℕ} (ha : a + a' < 2 ^ 52) (hb : b + b' < 2 ^ 52) :
    hi52 a b + hi52 a' b' + (a * b' + a' * b) / 2 ^ 52 ≤ hi52 (a + a') (b + b') ∧
    hi52 (a + a') (b + b') ≤ hi52 a b + hi52 a' b' + (a * b' + a' * b) / 2 ^ 52 + 2 := by
  simp only [hi52]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show a < 2 ^ 52 by omega),
    Nat.mod_eq_of_lt (show a' < 2 ^ 52 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 52 by omega),
    Nat.mod_eq_of_lt (show b' < 2 ^ 52 by omega),
    show (a + a') * (b + b') = a * b + a' * b' + (a * b' + a' * b) by ring]
  omega

end NistP.Limbs
