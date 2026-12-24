import Gyre.Circuit.Proof.Rounding
/-! # On true bits the rounding gives the digit `E` -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset

/-- Bit `i` of `V`. -/
def bitAt (V i : ℕ) : Fq := (V / 2 ^ i % 2 : ℕ)
def ind (p : Prop) : ℕ := if p then 1 else 0

theorem number_congr {b b' : ℕ → Fq} {i i' len : ℕ} (h : ∀ j < len, b (i + j) = b' (i' + j)) :
    number b i len = number b' i' len := sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]
theorem number_bits {b : ℕ → Fq} {i len V s : ℕ} (h : ∀ j < len, b (i + j) = bitAt V (s + j)) :
    number b i len = (V / 2 ^ s % 2 ^ len : ℕ) := by
  induction len with
  | zero => simp [number, Nat.mod_one]
  | succ n ih =>
    have ih := ih fun j hj => h j (by omega)
    unfold number at ih ⊢
    rw [sum_range_succ, ih, h n (by omega), bitAt, Nat.mod_pow_succ, pow_add, ← Nat.div_div_eq_div_mul]
    push_cast; simp
theorem twoBits_bits (f : ℕ → Prop) {x y : ℕ} (hx : x < 2) (hy : y < 2) :
    twoBits f (x : Fq) (y : Fq) (x * y) = (ind (f (2 * x + y)) : ℕ) := by
  unfold twoBits ind
  interval_cases x <;> interval_cases y <;> simp [Fin.sum_univ_four]

theorem cmp_split {P A B a b : ℕ} (ha : a < P) (hb : b < P) : a + P * A ≤ b + P * B ↔ A < B ∨ A = B ∧ a ≤ b := by
  constructor
  · intro h
    rcases lt_trichotomy A B with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1; exact Or.inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul (le_refl P) h1
      rw [Nat.mul_succ] at this; omega
  · rintro (h | ⟨rfl, h⟩)
    · have := Nat.mul_le_mul (le_refl P) h
      rw [Nat.mul_succ] at this; omega
    · omega
theorem cmp_step (t T n : ℕ) : ind (t % 2 ^ (n + 2) ≤ T % 2 ^ (n + 2)) =
    ind (t / 2 ^ n % 4 < T / 2 ^ n % 4) + ind (t / 2 ^ n % 4 = T / 2 ^ n % 4) * ind (t % 2 ^ n ≤ T % 2 ^ n) := by
  have hP : 0 < 2 ^ n := by positivity
  have key := cmp_split (A := t / 2 ^ n % 4) (B := T / 2 ^ n % 4) (Nat.mod_lt t hP) (Nat.mod_lt T hP)
  rw [pow_add, Nat.mod_mul, Nat.mod_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  simp only [ind, key]
  split_ifs <;> omega
theorem bit_high (R j : ℕ) :
    2 * (R / 2 ^ (2 * j + 10) % 2) + R / 2 ^ (2 * j + 9) % 2 = R / 2 ^ 8 / 2 ^ (2 * j + 1) % 4 := by
  rw [show 2 * j + 10 = 8 + (2 * j + 1) + 1 by omega, show 2 * j + 9 = 8 + (2 * j + 1) by omega, pow_succ, pow_add,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

section
variable {d : Fq} {u b : ℕ → Fq} {U R : ℕ} (hu : ∀ i < 4, u i = bitAt U i) (hb : ∀ i < 23, b i = bitAt R i)
include hb
theorem cmp_bits (f : ℕ → ℕ → Prop) {j : ℕ} (hj : j < 7) : cmp d u b f j =
    (ind (f (cell d / 2 ^ (2 * j + 1) % 4) (R / 2 ^ 8 / 2 ^ (2 * j + 1) % 4)) : ℕ) := by
  have m (a : ℕ) : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [cmp, pair, if_neg (by omega), show 2 * (3 + j) + 4 = 2 * j + 10 by omega, show 2 * (3 + j) + 3 = 2 * j + 9 by omega,
    hb _ (by omega), hb _ (by omega), bitAt, bitAt, twoBits_bits _ (m _) (m _), bit_high]
/-- One link of the comparison. -/
theorem link {j : ℕ} (hj : j < 7) {w : Fq} (hw : w = (ind (cell d % 2 ^ (2 * j + 1) ≤ R / 2 ^ 8 % 2 ^ (2 * j + 1)) : ℕ)) :
    above d u b j + equal d u b j * w = (ind (cell d % 2 ^ (2 * (j + 1) + 1) ≤ R / 2 ^ 8 % 2 ^ (2 * (j + 1) + 1)) : ℕ) := by
  rw [above, equal, cmp_bits hb _ hj, cmp_bits hb _ hj, hw, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, cmp_step]
  push_cast; rfl
theorem wrap_bits (hR : R < q) : wrap d u b = (ind (2 ^ 8 * cell d ≤ R) : ℕ) := by
  have h0 : (if cell d % 2 = 0 then 1 else b 8 : Fq) =
      (ind (cell d % 2 ^ (2 * 0 + 1) ≤ R / 2 ^ 8 % 2 ^ (2 * 0 + 1)) : ℕ) := by
    have : ind (cell d % 2 ^ (2 * 0 + 1) ≤ R / 2 ^ 8 % 2 ^ (2 * 0 + 1)) = if cell d % 2 = 0 then 1 else R / 2 ^ 8 % 2 := by
      simp only [ind]
      split_ifs <;> omega
    rw [hb 8 (by omega), bitAt, this]
    split_ifs <;> simp
  have h := link (u := u) hb (j := 6) (by omega) (link (u := u) hb (j := 5) (by omega) (link (u := u) hb (j := 4) (by omega)
    (link (u := u) hb (j := 3) (by omega) (link (u := u) hb (j := 2) (by omega) (link (u := u) hb (j := 1) (by omega)
      (link (u := u) hb (j := 0) (by omega) h0))))))
  have hc : cell d < 2 ^ 15 := by unfold cell q; omega
  rw [Nat.mod_eq_of_lt (show cell d < 2 ^ (2 * (6 + 1) + 1) from hc),
    Nat.mod_eq_of_lt (show R / 2 ^ 8 < 2 ^ (2 * (6 + 1) + 1) by unfold q at hR; norm_num; omega),
    show cell d ≤ R / 2 ^ 8 ↔ 2 ^ 8 * cell d ≤ R by omega] at h
  rw [← h]
  simp only [wrap, w22, w20, w18, w16, w10]
  ring
end

/-- The sign of `s - u` on four bits, in the order in which the circuit makes it. -/
def sgn (u s : ℕ) : ℤ :=
  let x (i : ℕ) : ℤ := (u / 2 ^ i % 2 : ℕ)
  let y (i : ℕ) : ℤ := (s / 2 ^ i % 2 : ℕ)
  let e (i : ℕ) : ℤ := 1 - x i - y i + 2 * (x i * y i)
  y 3 - x 3 + e 3 * (y 2 - x 2 + e 2 * (y 1 - x 1 + e 1 * (y 0 - x 0)))
theorem table : ∀ u : ℕ, u < 16 → ∀ s : ℕ, s < 16 → ∀ w : ℕ, w < 2 → (u : ℤ) - s + w + 8 * (sgn u s * sgn u s + sgn u s) +
    16 * ((1 - sgn u s * sgn u s) * (1 - (w : ℤ))) = ((u + w + 31 - s) % 16 + 1 : ℕ) := by
  decide +kernel
theorem sgn_mod (u r : ℕ) : sgn u (r % 16) = sgn u r := by
  simp only [sgn]
  rw [show r % 16 / 2 ^ 3 % 2 = r / 2 ^ 3 % 2 by omega, show r % 16 / 2 ^ 2 % 2 = r / 2 ^ 2 % 2 by omega,
    show r % 16 / 2 ^ 1 % 2 = r / 2 ^ 1 % 2 by omega, show r % 16 / 2 ^ 0 % 2 = r / 2 ^ 0 % 2 by omega]

/-- The lift of `D + R` is `D + R`, less `q` if `R` wraps. -/
theorem lift_add (d R : Fq) : Online.lift d (d + R) = d.val + R.val - q * ind (2 ^ 8 * cell d ≤ R.val) := by
  have hR : R.val < 8380417 := ZMod.val_lt R
  have hd : d.val < 8380417 := ZMod.val_lt d
  have ht : 2 ^ 8 * cell d + d.val ≤ 8380417 := by unfold cell q; omega
  have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  obtain ⟨a, ha, hl⟩ : ∃ a < q, a + 2 ^ 8 * cell d + q * ind (2 ^ 8 * cell d ≤ R.val) = R.val + q :=
    ⟨R.val + q - 2 ^ 8 * cell d - q * ind (2 ^ 8 * cell d ≤ R.val), by unfold ind q; split_ifs <;> omega,
      by unfold ind q; split_ifs <;> omega⟩
  have ho : Online.offset d = d.val + 2 ^ 8 * (cell d : ℕ) - q := rfl
  have h : d + R - (Online.offset d : ℤ) = (a : Fq) := by
    have := congrArg (Nat.cast : ℕ → Fq) hl
    simp only [Nat.cast_add, Nat.cast_mul, hq, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat] at this
    simp only [ho, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq, ZMod.natCast_zmod_val,
      Int.cast_pow, Int.cast_ofNat]
    linear_combination -this
  rw [Online.lift, h, ZMod.val_cast_of_lt ha, ho]
  generalize ind (2 ^ 8 * cell d ≤ R.val) = w at hl ⊢
  zify at hl
  linear_combination hl

theorem digit_bits {d R : Fq} {U : ZMod 16} {u b : ℕ → Fq} (hu : ∀ i < 4, u i = bitAt U.val i)
    (hb : ∀ i < 23, b i = bitAt R.val i) :
    digit d u b = (((U - (Online.lift d (d + R) : ℤ) + (d.val : ℕ) - 1 : ZMod 16).val + 1 : ℕ) : Fq) := by
  have hU : U.val < 16 := ZMod.val_lt U
  set w := ind (2 ^ 8 * cell d ≤ R.val) with hw
  have hw2 : w < 2 := by rw [hw, ind]; split_ifs <;> omega
  have hs : sign u b = sgn U.val R.val := by
    have e : sign u b = b 3 - u 3 + (1 - u 3 - b 3 + 2 • (u 3 * b 3)) * (b 2 - u 2 + (1 - u 2 - b 2 + 2 • (u 2 * b 2)) *
        (b 1 - u 1 + (1 - u 1 - b 1 + 2 • (u 1 * b 1)) * (b 0 - u 0))) := rfl
    rw [e, hu 0 (by omega), hu 1 (by omega), hu 2 (by omega), hu 3 (by omega), hb 0 (by omega), hb 1 (by omega),
      hb 2 (by omega), hb 3 (by omega)]
    simp only [bitAt, sgn, nsmul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_natCast,
      Int.cast_ofNat, Nat.cast_ofNat]
  have e : (U - (Online.lift d (d + R) : ℤ) + (d.val : ℕ) - 1 : ZMod 16) = ((U.val + w + 31 - R.val % 16 : ℕ) : ZMod 16) := by
    have hq : (8380417 : ZMod 16) = 1 := by decide
    have h32 : (32 : ZMod 16) = 0 := by decide
    rw [lift_add, Nat.cast_sub (by omega)]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_mod, Nat.cast_ofNat, ← hw]
    linear_combination -h32 + (w : ZMod 16) * hq
  have t := congrArg (Int.cast : ℤ → Fq) (table U.val hU (R.val % 16) (Nat.mod_lt _ (by norm_num)) w hw2)
  rw [sgn_mod] at t
  rw [e, ZMod.val_natCast, digit, wrap_bits hb (ZMod.val_lt R), hs, ← hw,
    number_bits (V := U.val) (s := 0) (fun j hj => by simpa using hu j hj),
    number_bits (V := R.val) (s := 0) (fun j hj => by simpa using hb j (by omega)),
    show U.val / 2 ^ 0 % 2 ^ 4 = U.val by omega, show R.val / 2 ^ 0 % 2 ^ 4 = R.val % 16 by omega]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at t
  rw [← t, nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
end Gyre.Circuit
